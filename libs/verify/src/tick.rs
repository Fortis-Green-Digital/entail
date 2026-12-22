//! The length of time one tick of a trace stands for.

use core::num::NonZeroU64;

use entail_dsl::{Requirement, TimingKind};

/// The tick for `requirements`, in nanoseconds: the longest length that
/// divides every duration they hold, `while … for d` included, and that
/// fits at least twice into `gap`, the shortest time between two
/// occurrences of one event, if the project sets one. Every duration is
/// then a whole number of ticks, and events `gap` apart are never on
/// adjacent ticks.
///
/// With no durations, the gap alone sets it, at half the gap. With neither,
/// returns `None`: nothing fixes a length, and every requirement means the
/// same at any tick. It is never shorter than 1 ns, so a gap under 2 ns,
/// which only a caller of this function can give, since `entail.toml`'s
/// is at least 1 ms, gets a tick that does not fit into it twice.
pub fn tick<'a>(
    requirements: impl IntoIterator<Item = &'a Requirement>,
    gap: Option<NonZeroU64>,
) -> Option<NonZeroU64> {
    let bound = gap.map_or(u64::MAX, |gap| gap.get() / 2);
    let nanos = requirements.into_iter().flat_map(durations).reduce(gcd);
    let tick = match nanos {
        Some(whole) => largest_divisor(whole, bound),
        None => {
            gap?;
            bound
        }
    };
    NonZeroU64::new(tick.max(1))
}

/// Each duration in `requirement`, in nanoseconds.
fn durations(requirement: &Requirement) -> impl Iterator<Item = u64> + '_ {
    let held = requirement.states.iter().filter_map(|s| s.held.as_ref());
    let timed = requirement.timing.iter().flat_map(|t| match &t.kind {
        TimingKind::Within(d)
        | TimingKind::After(d)
        | TimingKind::For(d)
        | TimingKind::Every(d) => [Some(d), None],
        TimingKind::Between(lo, hi) => [Some(lo), Some(hi)],
        _ => [None, None],
    });
    held.chain(timed.flatten()).map(|d| d.nanos)
}

/// The greatest common divisor of `a` and `b`.
fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// The largest divisor of `n` that is at most `bound`, or 1 if none is.
/// It tries the divisors of √n and above first, as `n / k` for each `k`
/// from the smallest that brings `n / k` under `bound`, and then those
/// below √n from `bound` down. Either stops at its first hit, so `n` within
/// `bound`, the case with no gap, takes one step, and none takes over √n.
fn largest_divisor(n: u64, bound: u64) -> u64 {
    let root = n.isqrt();
    let large = (n.div_ceil(bound.max(1))..=root).find(|&k| n.is_multiple_of(k));
    if let Some(k) = large {
        return n / k;
    }
    let small = (1..=bound.min(root)).rev().find(|&d| n.is_multiple_of(d));
    small.unwrap_or(1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;

    const MS: u64 = 1_000_000;

    /// The requirements of `src`, which must parse.
    fn reqs(src: &str) -> Vec<Requirement> {
        let (spec, diagnostics) = entail_dsl::parse(src);
        assert_eq!(diagnostics, [], "{src}");
        spec.requirements
    }

    /// The tick of `src`'s requirements with a gap of `gap` ms, in ms.
    fn tick_ms(src: &str, gap: Option<u64>) -> Option<f64> {
        let gap = gap.map(|ms| NonZeroU64::new(ms * MS).unwrap());
        let tick = tick(&reqs(src), gap)?;
        Some(tick.get() as f64 / MS as f64)
    }

    #[test]
    fn takes_the_longest_length_that_divides_every_duration() {
        // 600 and 900 share 300; 1 s alone would be its own tick.
        let src = "req A { when E the T shall x within 600 ms }\n\
                   req B { when E the T shall x within 900 ms }";
        assert_eq!(tick_ms(src, None), Some(300.0));
        assert_eq!(
            tick_ms("req A { the T shall x every 1 s }", None),
            Some(1000.0)
        );
        // Each place a duration can be counts, `while … for d` and both
        // `between` bounds included.
        for (part, expected) in [
            ("while T is On for 1250 ms the T shall x every 1 s", 250.0),
            ("when E the T shall x after 1050 ms", 50.0),
            ("when E the T shall be On for 1100 ms", 100.0),
            ("when E the T shall x between 1 s and 1400 ms", 200.0),
            ("when E the T shall x between 1200 ms and 2 s", 400.0),
            ("the T shall x every 1150 ms", 50.0),
        ] {
            let src =
                alloc::format!("req A {{ when E the T shall x within 2 s }}\nreq B {{ {part} }}");
            assert_eq!(tick_ms(&src, None), Some(expected), "{part}");
        }
        // Timings with no duration add nothing.
        let src = "req A { the T shall x every 2 s }\n\
                   req B { when E the T shall x immediately }\n\
                   req C { when E the T shall be On until F }";
        assert_eq!(tick_ms(src, None), Some(2000.0));
    }

    #[test]
    fn fits_the_tick_twice_into_the_event_gap() {
        let src = "req A { the T shall x every 1 s }";
        // Two ticks of 1 s fit a 2 s gap exactly, but not 1999 ms.
        assert_eq!(tick_ms(src, Some(2000)), Some(1000.0));
        assert_eq!(tick_ms(src, Some(1999)), Some(500.0));
        // 300 ms allows up to 150 ms, and 1 s's largest divisor that fits
        // is 125 ms, which is not a round number of the gap.
        assert_eq!(tick_ms(src, Some(300)), Some(125.0));
        assert_eq!(tick_ms(src, Some(250)), Some(125.0));
        assert_eq!(tick_ms(src, Some(249)), Some(100.0));
        // A divisor above √n counts too: under a 3 s gap, 7 s's largest
        // that fits is 7 s / 5, not a power of ten.
        let src = "req A { the T shall x every 7 s }";
        assert_eq!(tick_ms(src, Some(3000)), Some(1400.0));
        assert_eq!(tick_ms(src, Some(14000)), Some(7000.0));
        // The gap can force the tick below 1 ms, never below 1 ns.
        assert_eq!(tick_ms(src, Some(1)), Some(0.5));
        let one_ns = NonZeroU64::new(1).unwrap();
        assert_eq!(tick(&reqs(src), Some(one_ns)), Some(one_ns));
    }

    #[test]
    fn with_no_durations_the_gap_alone_sets_it() {
        let src = "req A { when E the T shall x immediately }";
        assert_eq!(tick_ms(src, Some(300)), Some(150.0));
        assert_eq!(tick_ms(src, None), None);
        assert_eq!(tick_ms("", None), None);
        assert_eq!(tick_ms("", Some(3)), Some(1.5));
        let one_ns = NonZeroU64::new(1).unwrap();
        assert_eq!(tick(&reqs(src), Some(one_ns)), Some(one_ns));
    }

    #[test]
    fn finds_common_divisors_and_bounded_ones() {
        assert_eq!(gcd(12, 18), 6);
        assert_eq!(gcd(18, 12), 6);
        assert_eq!(gcd(7, 0), 7);
        assert_eq!(gcd(35, 64), 1);
        for (n, bound, expected) in [
            (36, 36, 36),
            (36, 35, 18),
            (36, 7, 6),
            (36, 6, 6),
            (36, 5, 4),
            (49, 48, 7),
            (49, 7, 7),
            (49, 6, 1),
            (1, 1, 1),
            (1, 0, 1),
            (1, 5, 1),
            (12, 100, 12),
            (12, 11, 6),
            (35, 6, 5),
            (35, 4, 1),
        ] {
            assert_eq!(largest_divisor(n, bound), expected, "{n} {bound}");
        }
        // Durations may run to u64::MAX ns, whose square root is over 4e9:
        // a search of every divisor up to it would take seconds here.
        let huge = 18_446_744_073_709_551_557; // the largest prime in u64
        assert_eq!(largest_divisor(huge, u64::MAX), huge);
        let prime = 9_223_372_036_854_775_783; // the largest below 2^63
        assert_eq!(largest_divisor(2 * prime, huge), prime);
        assert_eq!(largest_divisor(2 * prime, 3), 2);
    }
}
