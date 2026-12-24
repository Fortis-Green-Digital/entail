//! Monitors: each requirement as a few stream equations over ticks, which
//! say at every tick whether the run so far still meets it.
//!
//! A monitor keeps only what its requirement still demands: a flag for a
//! response owed or a state being held, and a counter of ticks since a
//! trigger or since the last response, capped at the requirement's
//! duration. [`crate::lustre`] prints the equations as Lustre, and this
//! module's tests step the same equations over traces, so the monitors
//! tested against [`crate::evaluate`] are the ones Kind 2 sees.
//!
//! Every timing is a safety property under [`crate::evaluate`]'s
//! semantics, the lenient `eventually` included: a run fails it at some
//! tick, and then every longer run does too. So a monitor's `ok` stream is
//! false at a tick exactly when the run up to that tick fails, and was
//! true at every tick before.

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::formal::{Fact, Formal, Timing};

/// A Boolean stream's value at a tick.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Bool {
    Const(bool),
    /// Whether the fact holds at this tick: an input or output of the
    /// system.
    Fact(Fact),
    /// The value at this tick of an earlier stream.
    Var(usize),
    /// The value of a stream at the last tick, or this constant at tick 0.
    Pre(usize, bool),
    Not(Box<Bool>),
    And(Box<Bool>, Box<Bool>),
    Or(Box<Bool>, Box<Bool>),
    Less(Box<Int>, Box<Int>),
}

/// A counter stream's value at a tick.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Int {
    Const(i128),
    /// The value at this tick of an earlier stream.
    Var(usize),
    /// The value of a stream at the last tick, or this constant at tick 0.
    Pre(usize, i128),
    /// The first if the condition holds, else the second.
    Ite(Box<Bool>, Box<Int>, Box<Int>),
    /// One more than the value, but never more than the cap.
    Inc(Box<Int>, i128),
}

/// How a stream is defined.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Def {
    Bool(Bool),
    Int(Int),
}

/// One stream of a monitor, with a name that says what it tracks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Stream {
    pub name: &'static str,
    pub def: Def,
}

/// A requirement's monitor. Each stream reads only facts, earlier streams
/// at this tick, and any stream at the last tick; the last is `ok`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Monitor {
    pub streams: Vec<Stream>,
}

fn not(b: Bool) -> Bool {
    match b {
        Bool::Const(value) => Bool::Const(!value),
        b => Bool::Not(Box::new(b)),
    }
}

fn and(a: Bool, b: Bool) -> Bool {
    match (a, b) {
        (Bool::Const(true), other) | (other, Bool::Const(true)) => other,
        (Bool::Const(false), _) | (_, Bool::Const(false)) => Bool::Const(false),
        (a, b) => Bool::And(Box::new(a), Box::new(b)),
    }
}

fn or(a: Bool, b: Bool) -> Bool {
    match (a, b) {
        (Bool::Const(false), other) | (other, Bool::Const(false)) => other,
        (Bool::Const(true), _) | (_, Bool::Const(true)) => Bool::Const(true),
        (a, b) => Bool::Or(Box::new(a), Box::new(b)),
    }
}

fn less(a: Int, b: Int) -> Bool {
    Bool::Less(Box::new(a), Box::new(b))
}

fn ite(c: Bool, a: Int, b: Int) -> Int {
    match c {
        Bool::Const(true) => a,
        Bool::Const(false) => b,
        c => Int::Ite(Box::new(c), Box::new(a), Box::new(b)),
    }
}

fn inc(a: Int, cap: i128) -> Int {
    Int::Inc(Box::new(a), cap)
}

/// Builds a monitor stream by stream. Every stream that carries a duty
/// from one tick to the next holds its starting value out of scope, so a
/// new scope interval starts afresh, as [`crate::evaluate`] judges each
/// interval on its own.
struct Build {
    streams: Vec<Stream>,
    /// Whether the scope holds at this tick.
    scope: Bool,
    trigger: Bool,
    response: Bool,
    /// Whether the start of each scope interval triggers the response.
    untriggered: bool,
}

impl Build {
    /// Adds a Boolean stream and returns it.
    fn bool(&mut self, name: &'static str, def: Bool) -> Bool {
        self.streams.push(Stream {
            name,
            def: Def::Bool(def),
        });
        Bool::Var(self.streams.len() - 1)
    }

    /// Adds a counter stream and returns it.
    fn int(&mut self, name: &'static str, def: Int) -> Int {
        self.streams.push(Stream {
            name,
            def: Def::Int(def),
        });
        Int::Var(self.streams.len() - 1)
    }

    /// The index the next stream gets, for one that reads its own last
    /// value.
    fn next(&self) -> usize {
        self.streams.len()
    }

    /// Whether a duty that lasts to the end of the interval is on: from
    /// the first trigger, or with no trigger the whole interval, since its
    /// start triggers it.
    fn active(&mut self) -> Bool {
        if self.untriggered {
            return self.scope.clone();
        }
        let active = Bool::Pre(self.next(), false);
        self.flag("active", active)
    }

    /// A flag set at each trigger and kept while `keep` holds, in scope,
    /// named `name`: the flag's own last value is `Pre(index, false)`,
    /// with the index [`Build::next`] gives before the call.
    fn flag(&mut self, name: &'static str, keep: Bool) -> Bool {
        let def = and(self.scope.clone(), or(self.trigger.clone(), keep));
        self.bool(name, def)
    }

    /// Ticks since the latest trigger in scope, capped at `cap`, which it
    /// is out of scope and before any trigger, so that `cap` also means
    /// none.
    fn since(&mut self, cap: i128) -> Int {
        let i = self.next();
        let counted = ite(
            self.scope.clone(),
            inc(Int::Pre(i, cap), cap),
            Int::Const(cap),
        );
        self.int("since", ite(self.trigger.clone(), Int::Const(0), counted))
    }

    /// Ticks since the oldest trigger in scope whose response is still
    /// owed at this tick, before any response, capped at `cap`; -1 means
    /// none is owed. A response answers every trigger owed. Kind 2 proves
    /// far more with none below the range than with `cap + 1` above it.
    fn age(&mut self, cap: i128) -> Int {
        // `owed`, after this one, keeps the age past this tick's response.
        let owed = Int::Pre(self.next() + 1, -1);
        let pending = not(less(owed.clone(), Int::Const(0)));
        let fresh = ite(self.trigger.clone(), Int::Const(0), Int::Const(-1));
        let def = ite(pending, inc(owed, cap), fresh);
        let age = self.int("age", ite(self.scope.clone(), def, Int::Const(-1)));
        let kept = ite(self.response.clone(), Int::Const(-1), age.clone());
        self.int("owed", kept);
        age
    }

    /// Whether a response owed `cap` ticks is still missing at this tick.
    fn late(&mut self, cap: i128) -> Bool {
        let age = self.age(cap);
        and(not(less(age, Int::Const(cap))), not(self.response.clone()))
    }
}

/// The monitor for `formal`. It ignores the requirement's features, which
/// decide only which products have it. It reads a trigger or stop event as
/// occurring afresh at every tick it holds, since a run keeps the
/// assumption that no such event occurs on two adjacent ticks.
pub(crate) fn monitor(formal: &Formal) -> Monitor {
    let mut b = Build {
        streams: Vec::new(),
        scope: Bool::Const(true),
        trigger: Bool::Const(false),
        response: Bool::Const(false),
        untriggered: formal.trigger.is_none(),
    };
    let mut scope = Bool::Const(true);
    for mode in &formal.scope {
        let fact = Bool::Fact(mode.fact.clone());
        let open = if mode.held == 0 {
            fact
        } else {
            // Counters read facts only through Boolean streams, which is
            // where the printer looks for a node's inputs.
            let fact = b.bool("state", fact);
            // Ticks in a row the state has held, up to `held + 1`, and
            // whether it has held since tick 0, which `persisted` counts.
            let cap = i128::from(mode.held) + 1;
            let run = b.next();
            let counted = inc(Int::Pre(run, 0), cap);
            let run = b.int("held", ite(fact.clone(), counted, Int::Const(0)));
            let first = b.next();
            let first = b.bool("since_start", and(fact, Bool::Pre(first, true)));
            or(less(Int::Const(cap - 1), run), first)
        };
        scope = and(scope, open);
    }
    // A stream for the scope only when there is one, or when the start of
    // each interval triggers a timing that must find it.
    let flagged = matches!(
        formal.timing,
        Timing::Always | Timing::Never | Timing::Every(_)
    );
    let i = b.next();
    if !formal.scope.is_empty() || (b.untriggered && !flagged) {
        b.scope = b.bool("scope", scope);
    }
    b.trigger = match &formal.trigger {
        Some(event) => {
            let def = and(b.scope.clone(), Bool::Fact(Fact::Event(event.clone())));
            b.bool("trigger", def)
        }
        // `active` is the scope itself, and needs no start.
        None if flagged => Bool::Const(false),
        None => {
            let def = and(b.scope.clone(), not(Bool::Pre(i, false)));
            b.bool("start", def)
        }
    };
    b.response = b.bool("response", Bool::Fact(formal.response.clone()));
    let (scope, trigger, response) = (b.scope.clone(), b.trigger.clone(), b.response.clone());
    let stop = |b: &mut Build, event: &str| {
        let def = and(b.scope.clone(), Bool::Fact(Fact::Event(event.into())));
        b.bool("stop", def)
    };
    let ok = match &formal.timing {
        Timing::Immediately => or(not(trigger), response),
        Timing::Always | Timing::Never => {
            let active = b.active();
            let wanted = if formal.timing == Timing::Always {
                response
            } else {
                not(response)
            };
            or(not(active), wanted)
        }
        Timing::Eventually => {
            // Owed since the last trigger, and due only when the interval
            // closes, at the first tick out of scope.
            let owed = b.next();
            let def = and(
                scope.clone(),
                and(or(trigger, Bool::Pre(owed, false)), not(response)),
            );
            b.bool("owed", def);
            not(and(not(scope), Bool::Pre(owed, false)))
        }
        Timing::Within(d) => not(b.late(i128::from(*d))),
        Timing::For(d) => {
            // The latest trigger's hold reaches furthest.
            let d = i128::from(*d) + 1;
            let since = b.since(d);
            or(not(less(since, Int::Const(d))), response)
        }
        Timing::After(d) => {
            let d = i128::from(*d);
            let since = b.since(d);
            not(and(less(since, Int::Const(d)), response))
        }
        Timing::Between(lo, hi) => {
            // A response that comes too early for the latest trigger
            // fails; any other answers every trigger still owed, because
            // each came no later than the latest.
            let (lo, hi) = (i128::from(*lo), i128::from(*hi));
            let since = b.since(lo);
            let early = b.bool("early", and(less(since, Int::Const(lo)), response));
            let late = b.late(hi);
            not(or(early, late))
        }
        Timing::Every(d) => {
            // Every(0) checks windows of one tick, as Every(1) does.
            let d = i128::from(*d).max(1);
            let active = b.active();
            let gap = b.next();
            let missed = ite(response, Int::Const(0), inc(Int::Pre(gap, 0), d));
            let gap = b.int("gap", ite(active.clone(), missed, Int::Const(0)));
            not(and(active, not(less(gap, Int::Const(d)))))
        }
        Timing::Until(event) => {
            let stop = stop(&mut b, event);
            let hold = Bool::Pre(b.next(), false);
            let hold = b.flag("hold", and(hold, not(stop)));
            or(not(hold), response)
        }
        Timing::Before(event) => {
            let stop = stop(&mut b, event);
            let owed = b.next();
            let before = Bool::Pre(owed, false);
            let def = and(
                or(trigger, and(before.clone(), not(stop.clone()))),
                not(response),
            );
            b.bool("owed", and(scope, def));
            not(and(stop, before))
        }
    };
    b.bool("ok", ok);
    Monitor { streams: b.streams }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::{Trace, Verdict, evaluate};
    use crate::smt::tests::{formals, random_trace};
    use alloc::string::ToString;

    impl Monitor {
        /// The `ok` stream's value at each tick of `trace`.
        fn run(&self, trace: &Trace) -> Vec<bool> {
            let mut last: Vec<i128> = Vec::new();
            let mut oks = Vec::new();
            for (t, facts) in trace.ticks.iter().enumerate() {
                let mut now: Vec<i128> = Vec::new();
                for stream in &self.streams {
                    let step = Step {
                        facts,
                        now: &now,
                        last: (t > 0).then_some(last.as_slice()),
                    };
                    let value = match &stream.def {
                        Def::Bool(b) => i128::from(step.bool(b)),
                        Def::Int(i) => step.int(i),
                    };
                    now.push(value);
                }
                oks.push(now.last().is_some_and(|&ok| ok != 0));
                last = now;
            }
            oks
        }
    }

    /// What a stream's definition reads at one tick.
    struct Step<'a> {
        facts: &'a alloc::collections::BTreeSet<Fact>,
        now: &'a [i128],
        /// Every stream's value at the last tick, or `None` at tick 0.
        last: Option<&'a [i128]>,
    }

    impl Step<'_> {
        fn bool(&self, b: &Bool) -> bool {
            match b {
                Bool::Const(value) => *value,
                Bool::Fact(fact) => self.facts.contains(fact),
                Bool::Var(i) => self.now[*i] != 0,
                Bool::Pre(i, init) => self.last.map_or(*init, |last| last[*i] != 0),
                Bool::Not(b) => !self.bool(b),
                Bool::And(a, b) => self.bool(a) && self.bool(b),
                Bool::Or(a, b) => self.bool(a) || self.bool(b),
                Bool::Less(a, b) => self.int(a) < self.int(b),
            }
        }

        fn int(&self, i: &Int) -> i128 {
            match i {
                Int::Const(value) => *value,
                Int::Var(v) => self.now[*v],
                Int::Pre(v, init) => self.last.map_or(*init, |last| last[*v]),
                Int::Ite(c, a, b) => {
                    if self.bool(c) {
                        self.int(a)
                    } else {
                        self.int(b)
                    }
                }
                Int::Inc(a, cap) => {
                    let value = self.int(a);
                    if value >= *cap { *cap } else { value + 1 }
                }
            }
        }
    }

    #[test]
    fn a_monitor_fails_where_the_evaluator_first_does() {
        let mut seed = 11;
        let mut seen = [0usize; 2];
        for formal in formals() {
            let monitor = monitor(&formal);
            for n in (1..10).chain([13, 17]) {
                for _ in 0..6 {
                    let mut trace = random_trace(&mut seed, n);
                    // The monitor ignores features, so the trace has them.
                    trace.features.insert("D".to_string());
                    if matches!(evaluate(&formal, &[], &trace), Verdict::Burst { .. }) {
                        continue;
                    }
                    let oks = monitor.run(&trace);
                    for k in 1..=n {
                        let prefix = Trace {
                            features: trace.features.clone(),
                            ticks: trace.ticks[..k].to_vec(),
                        };
                        let verdict = evaluate(&formal, &[], &prefix);
                        let expected = verdict == Verdict::Holds;
                        let got = oks[..k].iter().all(|&ok| ok);
                        assert_eq!(got, expected, "{formal:?} on {prefix:?}: {verdict:?}");
                    }
                    seen[usize::from(oks.iter().all(|&ok| ok))] += 1;
                }
            }
        }
        // Both verdicts come up often.
        let total: usize = seen.iter().sum();
        assert!(seen.iter().all(|&count| count > total / 8), "{seen:?}");
    }
}
