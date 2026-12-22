//! FRET's form of a requirement, with durations in ticks.

use alloc::string::String;
use alloc::vec::Vec;
use core::num::NonZeroU64;

use entail_dsl::{Duration, Requirement, Response, TimingKind, Trigger};

/// Something that is true at one tick of a trace.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Fact {
    /// The event occurs at this tick.
    Event(String),
    /// The system does the action at this tick, to the object if the
    /// action takes one.
    Action {
        system: String,
        action: String,
        object: Option<String>,
    },
    /// The subject is in this state at this tick.
    State { subject: String, value: String },
}

/// One state of a `while` clause.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mode {
    /// A [`Fact::State`].
    pub fact: Fact,
    /// How many ticks before the current one the state must also have
    /// held: FRET's `persisted(held, fact)`, so `held + 1` ticks in all.
    /// Zero for a plain `while`. As FRET's generated `H[0, held]` does, it
    /// looks back only to tick 0, so a state on since tick 0 counts as
    /// held, though FRET's manual says `persisted` cannot hold that early.
    pub held: u64,
}

/// When the response happens, relative to each trigger, with durations in
/// ticks. The meanings are FRET's, except [`Timing::Every`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Timing {
    /// At the trigger's tick.
    Immediately,
    /// At least once from the last trigger to the end of the scope
    /// interval. An interval that runs to the end of the trace may close
    /// later, so there it is never due: a bounded trace cannot show that
    /// the response never comes.
    Eventually,
    /// At every tick from the first trigger to the end of the interval.
    Always,
    /// At no tick from the first trigger to the end of the interval.
    Never,
    /// At least once in ticks `t..=t + d`, if `t + d` is in the interval.
    Within(u64),
    /// At every tick of `t..=t + d` that is in the interval.
    For(u64),
    /// At no tick of `t..t + d` in the interval, and with no demand after:
    /// the paper's `for d - 1` on the negated response. entail's own
    /// meaning; FRET's `after` also demands the response. The response may
    /// first come `d` ticks after the trigger, whatever the tick's length.
    After(u64),
    /// As [`Timing::After`] with the first duration, and at least once in
    /// ticks `t + lo..=t + hi` if `t + hi` is in the interval: that and
    /// the paper's `within hi`. entail's own, which FRET lacks.
    Between(u64, u64),
    /// At least once in each run of `d` ticks from the first trigger that
    /// ends in the interval. entail's own, which FRET lacks.
    Every(u64),
    /// At least once from the trigger to just before the first occurrence
    /// of the event after it, if the event occurs after it in the interval.
    Before(String),
    /// At every tick from the trigger to just before the first occurrence
    /// of the event after it, or to the end of the interval.
    Until(String),
}

/// A requirement in FRET's form.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Formal {
    /// The features of its `where` clause. It applies only to a product
    /// that has all of them.
    pub features: Vec<String>,
    /// Its scope: the ticks where every mode holds, split into maximal
    /// intervals. With no modes, the whole trace is one interval.
    pub scope: Vec<Mode>,
    /// The event that triggers the response. With none, the start of each
    /// scope interval does.
    pub trigger: Option<String>,
    pub timing: Timing,
    pub response: Fact,
}

impl Formal {
    /// How many ticks a check of it runs over: twice its longest duration,
    /// a `while` state's `held` included, plus two, so that two whole
    /// obligations fit one after the other. Two with no duration.
    pub fn ticks(&self) -> u64 {
        let held = self.scope.iter().map(|mode| mode.held);
        let timed = match self.timing {
            Timing::Within(d) | Timing::For(d) | Timing::After(d) | Timing::Every(d) => d,
            Timing::Between(_, hi) => hi,
            _ => 0,
        };
        let longest = held.fold(timed, u64::max);
        longest.saturating_mul(2).saturating_add(2)
    }
}

/// `requirement` in FRET's form, with each duration as a count of `tick`s.
/// Returns `None` when a duration is not a whole number of `tick`s, which
/// cannot happen with the tick [`tick`](crate::tick) derives, or when
/// `entail check` would flag it: an action that nothing says when to do.
pub fn formalize(requirement: &Requirement, tick: NonZeroU64) -> Option<Formal> {
    let ticks = |duration: &Duration| {
        let whole = duration.nanos.is_multiple_of(tick.get());
        whole.then(|| duration.nanos / tick.get())
    };
    let mut scope = Vec::new();
    for state in &requirement.states {
        let held = match &state.held {
            Some(duration) => ticks(duration)?,
            None => 0,
        };
        let fact = Fact::State {
            subject: state.subject.text.clone(),
            value: state.value.text.clone(),
        };
        scope.push(Mode { fact, held });
    }
    let trigger = requirement.trigger.as_ref().map(|trigger| match trigger {
        Trigger::When(event) | Trigger::If(event) => event.text.clone(),
    });
    let system = requirement.system.text.clone();
    let (response, holds) = match &requirement.response {
        Response::Action { action, object } => {
            let action = action.text.clone();
            let object = object.as_ref().map(|o| o.text.clone());
            let fact = Fact::Action {
                system,
                action,
                object,
            };
            (fact, false)
        }
        Response::State(value) => {
            let value = value.text.clone();
            (
                Fact::State {
                    subject: system,
                    value,
                },
                true,
            )
        }
    };
    // The parser rejects a timing after `shall not`, so `never` is all it
    // can mean.
    let timing = match (&requirement.timing, requirement.negated) {
        (_, true) => Timing::Never,
        (None, false) if holds => Timing::Always,
        (None, false) => {
            trigger.as_ref()?;
            Timing::Eventually
        }
        (Some(timing), false) => match &timing.kind {
            TimingKind::Immediately => Timing::Immediately,
            TimingKind::Eventually => Timing::Eventually,
            TimingKind::Always => Timing::Always,
            TimingKind::Within(d) => Timing::Within(ticks(d)?),
            TimingKind::For(d) => Timing::For(ticks(d)?),
            TimingKind::After(d) => Timing::After(ticks(d)?),
            TimingKind::Between(lo, hi) => Timing::Between(ticks(lo)?, ticks(hi)?),
            TimingKind::Every(d) => Timing::Every(ticks(d)?),
            TimingKind::Before(event) => Timing::Before(event.text.clone()),
            TimingKind::Until(event) => Timing::Until(event.text.clone()),
        },
    };
    Some(Formal {
        features: requirement
            .features
            .iter()
            .map(|f| f.text.clone())
            .collect(),
        scope,
        trigger,
        timing,
        response,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::ToString;

    /// The requirement in `src`, which must parse.
    fn req(src: &str) -> Requirement {
        let (spec, diagnostics) = entail_dsl::parse(src);
        assert_eq!(diagnostics, [], "{src}");
        spec.requirements.into_iter().next().unwrap()
    }

    /// `src`'s requirement in FRET's form, with a tick of 100 ms.
    fn formal(src: &str) -> Option<Formal> {
        formalize(&req(src), NonZeroU64::new(100_000_000).unwrap())
    }

    fn s(text: &str) -> String {
        text.to_string()
    }

    fn state(subject: &str, value: &str) -> Fact {
        Fact::State {
            subject: s(subject),
            value: s(value),
        }
    }

    #[test]
    fn maps_every_part_to_fret_with_durations_in_ticks() {
        let f = formal(
            "req A { where Display and Remote while T is On for 2 s and D is Shut \
             when E the T shall log Reading within 300 ms }",
        )
        .unwrap();
        assert_eq!(
            f,
            Formal {
                features: [s("Display"), s("Remote")].into(),
                scope: [
                    Mode {
                        fact: state("T", "On"),
                        held: 20,
                    },
                    Mode {
                        fact: state("D", "Shut"),
                        held: 0,
                    },
                ]
                .into(),
                trigger: Some(s("E")),
                timing: Timing::Within(3),
                response: Fact::Action {
                    system: s("T"),
                    action: s("log"),
                    object: Some(s("Reading")),
                },
            }
        );
        let f = formal("req A { if E then the T shall be Off until Reset }").unwrap();
        assert_eq!(f.trigger, Some(s("E")));
        assert_eq!(f.response, state("T", "Off"));
        assert_eq!(f.timing, Timing::Until(s("Reset")));
        assert_eq!((f.features, f.scope), (Vec::new(), Vec::new()));
    }

    #[test]
    fn maps_each_timing() {
        for (timing, expected) in [
            ("immediately", Timing::Immediately),
            ("eventually", Timing::Eventually),
            ("always", Timing::Always),
            ("within 1 s", Timing::Within(10)),
            ("for 2 s", Timing::For(20)),
            ("after 1 min", Timing::After(600)),
            ("between 1 s and 2 s", Timing::Between(10, 20)),
            ("before Reset", Timing::Before(s("Reset"))),
            ("until Reset", Timing::Until(s("Reset"))),
        ] {
            let src = alloc::format!("req A {{ when E the T shall be On {timing} }}");
            assert_eq!(formal(&src).unwrap().timing, expected, "{timing}");
        }
        let f = formal("req A { the T shall x every 500 ms }").unwrap();
        assert_eq!(f.timing, Timing::Every(5));
        assert_eq!(f.trigger, None);
    }

    #[test]
    fn fills_in_the_default_timings() {
        let timing = |src: &str| formal(src).map(|f| f.timing);
        assert_eq!(
            timing("req A { when E the T shall x }"),
            Some(Timing::Eventually)
        );
        assert_eq!(timing("req A { the T shall be On }"), Some(Timing::Always));
        assert_eq!(
            timing("req A { when E the T shall be On }"),
            Some(Timing::Always)
        );
        assert_eq!(timing("req A { the T shall not x }"), Some(Timing::Never));
        assert_eq!(
            timing("req A { when E the T shall not be On }"),
            Some(Timing::Never)
        );
        // `entail check` flags an action that nothing says when to do.
        assert_eq!(timing("req A { the T shall x }"), None);
    }

    #[test]
    fn needs_twice_its_longest_duration_plus_two_ticks() {
        let ticks = |src: &str| formal(src).unwrap().ticks();
        assert_eq!(ticks("req A { when E the T shall x within 300 ms }"), 8);
        assert_eq!(ticks("req A { when E the T shall be On for 1 s }"), 22);
        assert_eq!(ticks("req A { when E the T shall x after 2 s }"), 42);
        assert_eq!(ticks("req A { the T shall x every 500 ms }"), 12);
        // `between` needs its later bound.
        assert_eq!(
            ticks("req A { when E the T shall x between 3 s and 4 s }"),
            82
        );
        // The longest wins, whether the scope's or the timing's.
        let src = "req A { while T is On for 2 s and D is Shut for 700 ms \
                   the T shall x every 1 s }";
        assert_eq!(ticks(src), 42);
        let src = "req A { while T is On for 200 ms the T shall x every 1 s }";
        assert_eq!(ticks(src), 22);
        assert_eq!(ticks("req A { when E the T shall x immediately }"), 2);
        assert_eq!(ticks("req A { when E the T shall be On until F }"), 2);
        let mut far = formal("req A { when E the T shall x within 1 s }").unwrap();
        far.timing = Timing::Within(u64::MAX / 2 + 1);
        assert_eq!(far.ticks(), u64::MAX);
        far.timing = Timing::Within(u64::MAX / 2 - 1);
        assert_eq!(far.ticks(), u64::MAX - 1);
    }

    #[test]
    fn a_duration_off_the_tick_has_no_formal_form() {
        assert!(formal("req A { the T shall x within 150 ms }").is_none());
        assert!(formal("req A { when E the T shall x between 1 s and 1050 ms }").is_none());
        assert!(formal("req A { when E the T shall x between 150 ms and 1 s }").is_none());
        assert!(formal("req A { while T is On for 250 ms the T shall x every 1 s }").is_none());
        let tick = NonZeroU64::new(50_000_000).unwrap();
        let f = formalize(&req("req A { the T shall x within 150 ms }"), tick).unwrap();
        assert_eq!(f.timing, Timing::Within(3));
    }
}
