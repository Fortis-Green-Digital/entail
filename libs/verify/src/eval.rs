//! Evaluates a [`Formal`] requirement on a finite trace, as FRET's
//! denotational semantics does.

use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ops::RangeInclusive;

use crate::formal::{Fact, Formal, Timing};
use crate::groups::Group;

/// A finite run of a product: what is true at each tick.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Trace {
    /// The product's features, which hold for the whole run.
    pub features: BTreeSet<String>,
    /// The facts true at each tick, from tick 0.
    pub ticks: Vec<BTreeSet<Fact>>,
}

/// Whether a trace satisfies a requirement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    Holds,
    /// The response failed for the trigger at tick `trigger`, as tick `at`
    /// shows: the first tick it was wrong at, or for a deadline the tick
    /// that settles it. That is the last tick it could have come at for
    /// `within`, `between`, `eventually`, and `every`, and the stop it had
    /// to come before for `before`. A response that comes too early for
    /// `after` or `between` fails at that tick.
    Fails {
        trigger: usize,
        at: usize,
    },
    /// The requirement's trigger or stop event occurs at ticks `tick - 1`
    /// and `tick`. The verifier assumes no event does, so that FRET, which
    /// sees one trigger in two adjacent occurrences, sees every occurrence,
    /// and it does not judge such a trace.
    Burst {
        event: String,
        tick: usize,
    },
    /// At tick `tick`, `subject` is in no value of its group `group`, or
    /// in more than one. No run is, so it does not judge such a trace.
    NotOneValue {
        subject: String,
        group: String,
        tick: usize,
    },
}

/// Whether `trace` satisfies `formal`, given the state `groups` that hold
/// exactly one value at every tick of a run.
pub fn evaluate(formal: &Formal, groups: &[Group], trace: &Trace) -> Verdict {
    let stop = match &formal.timing {
        Timing::Before(event) | Timing::Until(event) => Some(event),
        _ => None,
    };
    for event in formal.trigger.iter().chain(stop) {
        let fact = Fact::Event(event.clone());
        let at = |t: usize| trace.ticks[t].contains(&fact);
        if let Some(tick) = (1..trace.ticks.len()).find(|&t| at(t) && at(t - 1)) {
            let event = event.clone();
            return Verdict::Burst { event, tick };
        }
    }
    for group in groups {
        let held = |facts: &BTreeSet<Fact>| {
            let values = group.values.iter().map(|value| Fact::State {
                subject: group.subject.clone(),
                value: value.clone(),
            });
            values.filter(|fact| facts.contains(fact)).count()
        };
        if let Some(tick) = trace.ticks.iter().position(|facts| held(facts) != 1) {
            return Verdict::NotOneValue {
                subject: group.subject.clone(),
                group: group.name.clone(),
                tick,
            };
        }
    }
    if !formal.features.iter().all(|f| trace.features.contains(f)) {
        return Verdict::Holds;
    }
    for interval in scope(formal, trace) {
        let check = Interval {
            formal,
            trace,
            lb: *interval.start(),
            ub: *interval.end(),
        };
        if let Some((trigger, at)) = check.failure() {
            return Verdict::Fails { trigger, at };
        }
    }
    Verdict::Holds
}

/// The scope's intervals: maximal runs of ticks where every mode holds,
/// or the whole trace with no modes. Definition 4.5's `in(mode)`.
fn scope(formal: &Formal, trace: &Trace) -> Vec<RangeInclusive<usize>> {
    let n = trace.ticks.len();
    let mut open = vec![true; n];
    for mode in &formal.scope {
        // How many ticks in a row, up to and including this one, the
        // mode's state has held.
        let mut run: u64 = 0;
        for (t, facts) in trace.ticks.iter().enumerate() {
            run = if facts.contains(&mode.fact) {
                run + 1
            } else {
                0
            };
            // `persisted(held, p)` follows the formula FRET generates,
            // `H[0, held] p`, which looks back only to tick 0, so it holds
            // early in the trace once `p` has held from the start. The paper's
            // modes have no `persisted`, and FRET's manual says it cannot
            // hold that early; this follows the formula.
            let since_start = run == t as u64 + 1;
            open[t] &= run > mode.held || since_start;
        }
    }
    let mut intervals = Vec::new();
    let mut start = None;
    for (t, &is_open) in open.iter().enumerate() {
        match (is_open, start) {
            (true, None) => start = Some(t),
            (false, Some(lb)) => {
                intervals.push(lb..=t - 1);
                start = None;
            }
            _ => {}
        }
    }
    if let Some(lb) = start {
        intervals.push(lb..=n - 1);
    }
    intervals
}

/// `t + d`, if it is no later than `ub`.
fn ahead(t: usize, d: u64, ub: usize) -> Option<usize> {
    let d = usize::try_from(d).ok()?;
    t.checked_add(d).filter(|&end| end <= ub)
}

/// One scope interval, `lb..=ub`, of a requirement on a trace.
struct Interval<'a> {
    formal: &'a Formal,
    trace: &'a Trace,
    lb: usize,
    ub: usize,
}

impl Interval<'_> {
    /// Whether the response holds at tick `t`.
    fn res(&self, t: usize) -> bool {
        self.trace.ticks[t].contains(&self.formal.response)
    }

    /// The ticks in the interval where `event` becomes true, or where it
    /// is true at the interval's start: Definition 4.6's triggers and 4.7's
    /// stops. With no event, the interval's start.
    fn edges(&self, event: Option<&String>) -> Vec<usize> {
        let Some(event) = event else {
            return Vec::from([self.lb]);
        };
        let fact = Fact::Event(event.clone());
        let at = |t: usize| self.trace.ticks[t].contains(&fact);
        (self.lb..=self.ub)
            .filter(|&t| at(t) && (t == self.lb || !at(t - 1)))
            .collect()
    }

    /// The first tick a stop occurs strictly after `t`, or `ub + 1`:
    /// Definition 4.7's `firststop`.
    fn first_stop(&self, stops: &[usize], t: usize) -> usize {
        let after = stops.iter().find(|&&s| s > t);
        after.copied().unwrap_or(self.ub + 1)
    }

    /// The first tick of `t..t + d` in the interval with the response: one
    /// that comes too early for `after d`.
    fn early(&self, t: usize, d: u64) -> Option<usize> {
        let mut ticks = (t..=self.ub).take_while(|&j| ((j - t) as u64) < d);
        ticks.find(|&j| self.res(j))
    }

    /// The first trigger the response fails for, and the tick that shows
    /// it, if any: Figure 4 of the paper, for the interval.
    fn failure(&self) -> Option<(usize, usize)> {
        let triggers = self.edges(self.formal.trigger.as_ref());
        let (&first, &last) = (triggers.first()?, triggers.last()?);
        let ub = self.ub;
        let missing = |range: RangeInclusive<usize>| !range.into_iter().any(|j| self.res(j));
        match &self.formal.timing {
            Timing::Immediately => triggers.iter().find(|&&t| !self.res(t)).map(|&t| (t, t)),
            Timing::Always => (first..=ub).find(|&j| !self.res(j)).map(|j| (first, j)),
            Timing::Never => (first..=ub).find(|&j| self.res(j)).map(|j| (first, j)),
            Timing::Eventually => missing(last..=ub).then_some((last, ub)),
            Timing::Within(d) => triggers.iter().find_map(|&t| {
                let end = ahead(t, *d, ub)?;
                missing(t..=end).then_some((t, end))
            }),
            Timing::For(d) => triggers.iter().find_map(|&t| {
                let end = ahead(t, *d, ub).unwrap_or(ub);
                (t..=end).find(|&j| !self.res(j)).map(|j| (t, j))
            }),
            Timing::After(d) => triggers
                .iter()
                .find_map(|&t| self.early(t, *d).map(|j| (t, j))),
            Timing::Between(lo, hi) => triggers.iter().find_map(|&t| {
                if let Some(early) = self.early(t, *lo) {
                    return Some((t, early));
                }
                let end = ahead(t, *hi, ub)?;
                let open = usize::try_from(*lo).ok().and_then(|lo| t.checked_add(lo));
                let met = open.is_some_and(|open| (open..=end).any(|j| self.res(j)));
                (!met).then_some((t, end))
            }),
            Timing::Every(d) => {
                let width = d.saturating_sub(1);
                (first..=ub).find_map(|k| {
                    let end = ahead(k, width, ub)?;
                    missing(k..=end).then_some((first, end))
                })
            }
            Timing::Until(event) => {
                let stops = self.edges(Some(event));
                triggers.iter().find_map(|&t| {
                    let stop = self.first_stop(&stops, t);
                    (t..stop).find(|&j| !self.res(j)).map(|j| (t, j))
                })
            }
            Timing::Before(event) => {
                let stops = self.edges(Some(event));
                triggers.iter().find_map(|&t| {
                    let stop = self.first_stop(&stops, t);
                    let due = stop <= ub && !(t..stop).any(|j| self.res(j));
                    due.then_some((t, stop))
                })
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formal::Mode;
    use alloc::string::ToString;

    fn event(name: &str) -> Fact {
        Fact::Event(name.to_string())
    }

    /// The response every test requires: `T` does `x`.
    fn x() -> Fact {
        Fact::Action {
            system: "T".to_string(),
            action: "x".to_string(),
            object: None,
        }
    }

    fn on() -> Fact {
        Fact::State {
            subject: "T".to_string(),
            value: "On".to_string(),
        }
    }

    /// A trace from rows of a fact and a timeline, where `x` marks a tick
    /// the fact is true at, such as `(event("E"), "..x..x")`.
    fn trace(rows: &[(Fact, &str)]) -> Trace {
        let n = rows.iter().map(|(_, line)| line.len()).max().unwrap_or(0);
        let mut ticks = vec![BTreeSet::new(); n];
        for (fact, line) in rows {
            for (t, mark) in line.bytes().enumerate() {
                if mark == b'x' {
                    ticks[t].insert(fact.clone());
                }
            }
        }
        Trace {
            features: BTreeSet::new(),
            ticks,
        }
    }

    /// The requirement that `E`, or with `None` the start of each scope
    /// interval, triggers `x` with `timing`.
    fn formal(trigger: Option<&str>, timing: Timing) -> Formal {
        Formal {
            features: Vec::new(),
            scope: Vec::new(),
            trigger: trigger.map(str::to_string),
            timing,
            response: x(),
        }
    }

    /// The verdict for `timing` triggered by `E`, on a trace where `E`
    /// occurs at the `x`s of `triggers` and `x` happens at those of `res`.
    fn on_e(timing: Timing, triggers: &str, res: &str) -> Verdict {
        let rows = [(event("E"), triggers), (x(), res)];
        evaluate(&formal(Some("E"), timing), &[], &trace(&rows))
    }

    fn fails(trigger: usize, at: usize) -> Verdict {
        Verdict::Fails { trigger, at }
    }

    #[test]
    fn the_proposals_trace_breaks_the_quiet_tick_assumption() {
        // Readings at ticks 5 and 6 merge into one FRET trigger, so FRET
        // would pass this trace although the second reading got no log.
        let within = Timing::Within(2);
        let burst = Verdict::Burst {
            event: "E".to_string(),
            tick: 6,
        };
        assert_eq!(on_e(within.clone(), ".....xx...", ".....x...."), burst);
        // With a quiet tick between them, the second is its own trigger.
        assert_eq!(on_e(within, ".....x.x..", ".....x...."), fails(7, 9));
        // A stop event is held to the assumption too, and any other event
        // is not.
        let rows = [(event("E"), ".x...."), (event("S"), "...xx."), (x(), "")];
        let until = formal(Some("E"), Timing::Until("S".to_string()));
        let stop_burst = Verdict::Burst {
            event: "S".to_string(),
            tick: 4,
        };
        assert_eq!(evaluate(&until, &[], &trace(&rows)), stop_burst);
        let rows = [
            (event("E"), ".x...."),
            (event("F"), "xxxxxx"),
            (x(), ".x...."),
        ];
        let immediately = formal(Some("E"), Timing::Immediately);
        assert_eq!(evaluate(&immediately, &[], &trace(&rows)), Verdict::Holds);
    }

    #[test]
    fn immediately_needs_the_response_at_each_trigger() {
        let timing = || Timing::Immediately;
        assert_eq!(on_e(timing(), "..x..x", "..x..x"), Verdict::Holds);
        assert_eq!(on_e(timing(), "..x..x", "..x...",), fails(5, 5));
        assert_eq!(on_e(timing(), "x.....", "......"), fails(0, 0));
        // With no trigger, the start of the run triggers it.
        let untriggered = formal(None, timing());
        assert_eq!(
            evaluate(&untriggered, &[], &trace(&[(x(), "x.")])),
            Verdict::Holds
        );
        assert_eq!(
            evaluate(&untriggered, &[], &trace(&[(x(), ".x")])),
            fails(0, 0)
        );
    }

    #[test]
    fn always_and_never_run_from_the_first_trigger_to_the_end() {
        assert_eq!(on_e(Timing::Always, "...x..x.", "...xxxxx"), Verdict::Holds);
        assert_eq!(on_e(Timing::Always, "...x..x.", "...xxx.x"), fails(3, 6));
        assert_eq!(on_e(Timing::Always, "...x....", "...xxxx."), fails(3, 7));
        assert_eq!(on_e(Timing::Never, "..x...", "x....."), Verdict::Holds);
        assert_eq!(on_e(Timing::Never, "..x...", "x...x."), fails(2, 4));
        assert_eq!(on_e(Timing::Never, "..x...", "..x..."), fails(2, 2));
    }

    #[test]
    fn eventually_needs_the_response_after_the_last_trigger() {
        let timing = || Timing::Eventually;
        assert_eq!(on_e(timing(), ".x..x...", "......x."), Verdict::Holds);
        assert_eq!(on_e(timing(), ".x..x...", "....x..."), Verdict::Holds);
        assert_eq!(on_e(timing(), ".x..x...", "...x...."), fails(4, 7));
        assert_eq!(on_e(timing(), "........", "xxxxxxxx"), Verdict::Holds);
    }

    #[test]
    fn within_counts_the_trigger_and_d_ticks_after_it() {
        let within = || Timing::Within(2);
        assert_eq!(on_e(within(), ".x......", "...x...."), Verdict::Holds);
        assert_eq!(on_e(within(), ".x......", ".x......"), Verdict::Holds);
        assert_eq!(on_e(within(), ".x......", "....x..."), fails(1, 3));
        // A deadline at the last tick still counts; one past the end of
        // the trace does not.
        assert_eq!(on_e(within(), ".....x..", "........"), fails(5, 7));
        assert_eq!(on_e(within(), "......x.", "........"), Verdict::Holds);
        // A duration too long for the platform is never due.
        assert_eq!(
            on_e(Timing::Within(u64::MAX), "x...", "...."),
            Verdict::Holds
        );
    }

    #[test]
    fn for_needs_the_response_at_every_tick_it_covers() {
        let held = || Timing::For(2);
        assert_eq!(on_e(held(), ".x.....", ".xxx..."), Verdict::Holds);
        assert_eq!(on_e(held(), ".x.....", ".xx...."), fails(1, 3));
        assert_eq!(on_e(held(), ".x.....", "..xx..."), fails(1, 1));
        // Only the ticks inside the trace count.
        assert_eq!(on_e(held(), ".....x.", ".....xx"), Verdict::Holds);
        assert_eq!(on_e(held(), ".....x.", ".....x."), fails(5, 6));
    }

    #[test]
    fn after_forbids_the_response_until_d_ticks_have_passed() {
        let after = || Timing::After(2);
        // The trigger's tick and the next are too early; the one after is
        // the first allowed.
        assert_eq!(on_e(after(), ".x.....", "...x..."), Verdict::Holds);
        assert_eq!(on_e(after(), ".x.....", "..x...."), fails(1, 2));
        assert_eq!(on_e(after(), ".x.....", ".x....."), fails(1, 1));
        // Nothing is demanded.
        assert_eq!(on_e(after(), ".x.....", "......."), Verdict::Holds);
        assert_eq!(on_e(after(), ".x..x..", "...x..."), Verdict::Holds);
        assert_eq!(on_e(after(), ".x..x..", "...x.x."), fails(4, 5));
        assert_eq!(on_e(Timing::After(u64::MAX), "x..", "..x"), fails(0, 2));
    }

    #[test]
    fn between_needs_the_response_inside_its_window() {
        let between = || Timing::Between(1, 3);
        assert_eq!(on_e(between(), ".x......", "..x....."), Verdict::Holds);
        assert_eq!(on_e(between(), ".x......", "....x..."), Verdict::Holds);
        assert_eq!(on_e(between(), ".x......", ".xxx...."), fails(1, 1));
        assert_eq!(on_e(between(), ".x......", ".....x.."), fails(1, 4));
        assert_eq!(on_e(between(), ".x......", "........"), fails(1, 4));
        // A window that closes past the end is not due, but its early
        // ticks still count.
        assert_eq!(on_e(between(), "......x.", "........"), Verdict::Holds);
        assert_eq!(on_e(between(), "......x.", "......x."), fails(6, 6));
        // Equal bounds mean exactly then.
        let exactly = || Timing::Between(2, 2);
        assert_eq!(on_e(exactly(), "x....", "..x.."), Verdict::Holds);
        assert_eq!(on_e(exactly(), "x....", "...x."), fails(0, 2));
        // A window that opens too late for the platform never opens.
        let late = Timing::Between(u64::MAX, u64::MAX);
        assert_eq!(on_e(late, "x..", "..."), Verdict::Holds);
    }

    #[test]
    fn every_needs_the_response_in_each_run_of_d_ticks() {
        let every = |d| formal(None, Timing::Every(d));
        let run = |d, res| evaluate(&every(d), &[], &trace(&[(x(), res)]));
        assert_eq!(run(3, "x..x..x..x"), Verdict::Holds);
        assert_eq!(run(3, "..x..x..x."), Verdict::Holds);
        assert_eq!(run(3, "x...x..x.."), fails(0, 3));
        assert_eq!(run(3, "x..x..x..."), fails(0, 9));
        // A run that the trace cuts short is not checked.
        assert_eq!(run(3, "x..x..x.."), Verdict::Holds);
        assert_eq!(run(1, "xxxx"), Verdict::Holds);
        assert_eq!(run(1, "xx.x"), fails(0, 2));
        // From the first trigger on.
        let timing = || Timing::Every(2);
        assert_eq!(on_e(timing(), "....x...", "....x.x."), Verdict::Holds);
        assert_eq!(on_e(timing(), "....x.x.", "....x..x"), fails(4, 6));
    }

    /// The verdict for `timing` triggered by `E` with stop event `S`.
    fn stopped(before: bool, triggers: &str, stops: &str, res: &str) -> Verdict {
        let stop = "S".to_string();
        let timing = if before {
            Timing::Before(stop)
        } else {
            Timing::Until(stop)
        };
        let rows = [(event("E"), triggers), (event("S"), stops), (x(), res)];
        evaluate(&formal(Some("E"), timing), &[], &trace(&rows))
    }

    #[test]
    fn until_holds_the_response_to_just_before_the_next_stop() {
        assert_eq!(
            stopped(false, ".x.....", "....x..", ".xxx..."),
            Verdict::Holds
        );
        assert_eq!(stopped(false, ".x.....", "....x..", ".xx...."), fails(1, 3));
        // With no stop after the trigger, to the end of the scope.
        assert_eq!(
            stopped(false, ".x.....", "x......", ".xxxxxx"),
            Verdict::Holds
        );
        assert_eq!(stopped(false, ".x.....", "x......", ".xxxxx."), fails(1, 6));
        // A stop at the trigger's own tick is not after it.
        assert_eq!(
            stopped(false, "..x....", "..x...x", "..xxxx."),
            Verdict::Holds
        );
        assert_eq!(stopped(false, "..x....", "..x...x", "..x...."), fails(2, 3));
    }

    #[test]
    fn before_needs_the_response_ahead_of_the_next_stop() {
        assert_eq!(
            stopped(true, ".x.....", "....x..", "...x..."),
            Verdict::Holds
        );
        assert_eq!(
            stopped(true, ".x.....", "....x..", ".x....."),
            Verdict::Holds
        );
        assert_eq!(stopped(true, ".x.....", "....x..", "....x.."), fails(1, 4));
        assert_eq!(stopped(true, ".x.....", "....x..", "x......"), fails(1, 4));
        assert_eq!(stopped(true, ".x.....", "......x", "......."), fails(1, 6));
        // No stop after the trigger, or none at all: nothing is due.
        assert_eq!(
            stopped(true, ".x.....", "x......", "......."),
            Verdict::Holds
        );
        assert_eq!(
            stopped(true, ".x.....", ".......", "......."),
            Verdict::Holds
        );
        // A stop at the trigger's own tick is not after it. FRET's
        // generated formula flags this trace; its proven definition, which
        // this follows, does not.
        assert_eq!(
            stopped(true, "..x....", "..x....", "......."),
            Verdict::Holds
        );
        assert_eq!(
            stopped(true, "..x....", "..x..x.", "..x...."),
            Verdict::Holds
        );
        assert_eq!(stopped(true, "..x....", "..x..x.", "......."), fails(2, 5));
    }

    /// `formal` scoped to the ticks where `T` is `On`, held for `held`.
    fn scoped(mut formal: Formal, held: u64) -> Formal {
        formal.scope.push(Mode { fact: on(), held });
        formal
    }

    #[test]
    fn each_scope_interval_is_judged_on_its_own() {
        let on_ticks = "..xxx..xxx";
        let start = scoped(formal(None, Timing::Immediately), 0);
        let run = |formal: &Formal, rows: &[(Fact, &str)]| evaluate(formal, &[], &trace(rows));
        assert_eq!(
            run(&start, &[(on(), on_ticks), (x(), "..x....x..")]),
            Verdict::Holds
        );
        assert_eq!(
            run(&start, &[(on(), on_ticks), (x(), "..x.......")]),
            fails(7, 7)
        );
        // `always` ends with each interval and starts again with the next.
        let always = scoped(formal(None, Timing::Always), 0);
        assert_eq!(
            run(&always, &[(on(), on_ticks), (x(), on_ticks)]),
            Verdict::Holds
        );
        assert_eq!(
            run(&always, &[(on(), on_ticks), (x(), "..xxx..x.x")]),
            fails(7, 8)
        );
        // A trigger outside the scope does not count, a trigger at an
        // interval's first tick does, and a deadline past the interval's
        // end is not due.
        let within = scoped(formal(Some("E"), Timing::Within(2)), 0);
        let rows = |e, res| [(on(), on_ticks), (event("E"), e), (x(), res)];
        assert_eq!(
            run(&within, &rows(".x...x....", "..........")),
            Verdict::Holds
        );
        assert_eq!(
            run(&within, &rows("...x......", "..........")),
            Verdict::Holds
        );
        assert_eq!(run(&within, &rows("..x.......", "..........")), fails(2, 4));
        assert_eq!(run(&within, &rows(".......x..", "..........")), fails(7, 9));
        // A scope that never opens, and an empty trace, hold.
        assert_eq!(run(&always, &[(x(), "...")]), Verdict::Holds);
        assert_eq!(
            evaluate(&formal(None, Timing::Always), &[], &Trace::default()),
            Verdict::Holds
        );
    }

    #[test]
    fn a_scope_is_the_conjunction_of_its_modes() {
        let shut = Fact::State {
            subject: "D".to_string(),
            value: "Shut".to_string(),
        };
        let mut always = scoped(formal(None, Timing::Always), 0);
        always.scope.push(Mode {
            fact: shut.clone(),
            held: 0,
        });
        let rows = |res| [(on(), ".xxxx."), (shut.clone(), "..xxxx"), (x(), res)];
        assert_eq!(
            evaluate(&always, &[], &trace(&rows("..xxx."))),
            Verdict::Holds
        );
        assert_eq!(evaluate(&always, &[], &trace(&rows("..x.x."))), fails(2, 3));
    }

    #[test]
    fn a_held_state_opens_the_scope_once_it_has_held_d_more_ticks() {
        let start = scoped(formal(None, Timing::Immediately), 2);
        let run = |on_ticks, res| evaluate(&start, &[], &trace(&[(on(), on_ticks), (x(), res)]));
        // On from tick 3, so held for ticks 3 to 5 by tick 5.
        assert_eq!(run("...xxxxx", ".....x.."), Verdict::Holds);
        assert_eq!(run("...xxxxx", "....x..."), fails(5, 5));
        assert_eq!(run("...xx.xx", "........"), Verdict::Holds);
        // FRET looks back only to tick 0, so a state on from the start
        // counts as held from the start.
        assert_eq!(run("xxxxxxxx", "x......."), Verdict::Holds);
        assert_eq!(run("xxxxxxxx", "..x....."), fails(0, 0));
        assert_eq!(run(".xxxxxxx", "........"), fails(3, 3));
    }

    #[test]
    fn a_trace_must_keep_one_value_of_each_group() {
        let st = |subject: &str, value: &str| Fact::State {
            subject: subject.to_string(),
            value: value.to_string(),
        };
        let group = |subject: &str, name: &str, values: &[&str]| Group {
            subject: subject.to_string(),
            name: name.to_string(),
            values: values.iter().map(|v| v.to_string()).collect(),
            input: false,
        };
        let groups = [
            group("T", "Mode", &["On", "Off"]),
            group("T", "Load", &["Low", "High"]),
        ];
        let always = formal(None, Timing::Always);
        let not_one = |group: &str, tick| Verdict::NotOneValue {
            subject: "T".to_string(),
            group: group.to_string(),
            tick,
        };
        let run = |rows: &[(Fact, &str)]| evaluate(&always, &groups, &trace(rows));
        let low = (st("T", "Low"), "xxxx");
        let x = (x(), "xxxx");
        assert_eq!(
            run(&[
                (on(), "xx.."),
                (st("T", "Off"), "..xx"),
                low.clone(),
                x.clone()
            ]),
            Verdict::Holds
        );
        // No value at tick 2, then two at tick 1.
        assert_eq!(
            run(&[
                (on(), "xx.."),
                (st("T", "Off"), "...x"),
                low.clone(),
                x.clone()
            ]),
            not_one("Mode", 2)
        );
        assert_eq!(
            run(&[
                (on(), "xx.."),
                (st("T", "Off"), ".xxx"),
                low.clone(),
                x.clone()
            ]),
            not_one("Mode", 1)
        );
        // Each group on its own, and only the subject's own values count.
        assert_eq!(
            run(&[(on(), "xxxx"), (st("T", "Low"), "xxx."), x.clone()]),
            not_one("Load", 3)
        );
        let other = (st("U", "Off"), "..xx");
        assert_eq!(
            run(&[(on(), "xx.."), other, low.clone(), x.clone()]),
            not_one("Mode", 2)
        );
        // It is checked before features and the requirement itself, after
        // a burst.
        let mut featured = always.clone();
        featured.features.push("D".to_string());
        let rows = [(on(), "x..."), low.clone()];
        assert_eq!(
            evaluate(&featured, &groups, &trace(&rows)),
            not_one("Mode", 1)
        );
        let immediately = formal(Some("E"), Timing::Immediately);
        let rows = [(event("E"), "xx.."), (on(), "x..."), low];
        let burst = Verdict::Burst {
            event: "E".to_string(),
            tick: 1,
        };
        assert_eq!(evaluate(&immediately, &groups, &trace(&rows)), burst);
        assert_eq!(
            evaluate(&always, &groups, &Trace::default()),
            Verdict::Holds
        );
    }

    #[test]
    fn a_product_without_its_features_is_not_held_to_it() {
        let mut always = formal(None, Timing::Always);
        always.features.push("Display".to_string());
        let mut run = trace(&[(x(), "x.")]);
        assert_eq!(evaluate(&always, &[], &run), Verdict::Holds);
        run.features.insert("Display".to_string());
        assert_eq!(evaluate(&always, &[], &run), fails(0, 1));
    }
}
