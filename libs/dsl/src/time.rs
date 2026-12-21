//! Durations: a whole number and a unit of time, counted in nanoseconds.

use alloc::format;
use alloc::string::{String, ToString};

/// The units a duration may take, as diagnostics list them.
pub(crate) const UNITS: &str = "`ms`, `s`, `min`, or `h`";

/// Why a number and a unit are not a duration.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Problem {
    /// The unit is not one of [`UNITS`].
    Unit,
    /// The number has a fraction, such as `1.5`.
    Fraction,
    Zero,
    /// Longer than `u64::MAX` nanoseconds, about 584 years.
    TooLong,
}

impl Problem {
    /// What to say, as a message and a label, given the unit as written.
    pub(crate) fn describe(&self, unit: &str) -> (String, String) {
        let (message, label) = match self {
            Self::Unit => {
                return (
                    format!("`{unit}` is not a unit of time"),
                    format!("expected {UNITS}"),
                );
            }
            Self::Fraction => (
                "a duration is a whole number",
                "use a smaller unit, such as `500 ms` for half a second",
            ),
            Self::Zero => (
                "a duration must be longer than zero",
                "write a length above zero",
            ),
            Self::TooLong => ("this duration is too long", "write less than 584 years"),
        };
        (message.to_string(), label.to_string())
    }
}

/// `amount`, digits with an optional fraction as the lexer reads a number,
/// in `unit`, as nanoseconds. Only whole numbers are durations, so the
/// smallest is 1 ms.
pub(crate) fn nanos(amount: &str, unit: &str) -> Result<u64, Problem> {
    let per: u64 = match unit {
        "ms" => 1_000_000,
        "s" => 1_000_000_000,
        "min" => 60_000_000_000,
        "h" => 3_600_000_000_000,
        _ => return Err(Problem::Unit),
    };
    if amount.contains('.') {
        return Err(Problem::Fraction);
    }
    let mut count: u64 = 0;
    for digit in amount.bytes() {
        let next = count.checked_mul(10);
        count = next
            .and_then(|n| n.checked_add(u64::from(digit - b'0')))
            .ok_or(Problem::TooLong)?;
    }
    if count == 0 {
        return Err(Problem::Zero);
    }
    count.checked_mul(per).ok_or(Problem::TooLong)
}

/// Reads `text`, a number and a unit such as `100 ms`, as nanoseconds, as
/// an `entail.toml` setting gives it. Otherwise returns what is wrong, as
/// a message and a label.
pub fn duration(text: &str) -> Result<u64, (String, String)> {
    let text = text.trim();
    let end = text
        .find(|c: char| !c.is_ascii_digit() && c != '.')
        .unwrap_or(text.len());
    let (amount, unit) = (&text[..end], text[end..].trim_start());
    let (whole, fraction) = amount.split_once('.').unwrap_or((amount, "0"));
    let digits = |part: &str| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit());
    if !digits(whole) || !digits(fraction) || unit.is_empty() {
        return Err((
            "expected a duration, such as `100 ms`".to_string(),
            format!("write a whole number and then {UNITS}"),
        ));
    }
    nanos(amount, unit).map_err(|problem| problem.describe(unit))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn converts_each_unit_to_nanoseconds() {
        for (amount, unit, expected) in [
            ("1", "ms", 1_000_000),
            ("2", "s", 2_000_000_000),
            ("3", "min", 180_000_000_000),
            ("4", "h", 14_400_000_000_000),
            ("1500", "ms", 1_500_000_000),
            ("007", "ms", 7_000_000),
            // u64::MAX nanoseconds is 18446744073709.551615 ms.
            ("18446744073709", "ms", 18_446_744_073_709_000_000),
        ] {
            assert_eq!(nanos(amount, unit), Ok(expected), "{amount} {unit}");
        }
    }

    #[test]
    fn says_why_a_number_and_unit_are_no_duration() {
        for (amount, unit, problem) in [
            ("1", "sec", Problem::Unit),
            ("1", "S", Problem::Unit),
            ("1.5", "sec", Problem::Unit),
            ("1.5", "s", Problem::Fraction),
            ("2.0", "ms", Problem::Fraction),
            ("0.5", "h", Problem::Fraction),
            ("0", "s", Problem::Zero),
            ("000", "h", Problem::Zero),
            ("18446744073710", "ms", Problem::TooLong),
            ("18446744074", "s", Problem::TooLong),
            ("99999999999999999999", "ms", Problem::TooLong),
        ] {
            assert_eq!(nanos(amount, unit), Err(problem), "{amount} {unit}");
        }
        assert_eq!(
            Problem::Unit.describe("sec"),
            (
                "`sec` is not a unit of time".to_string(),
                "expected `ms`, `s`, `min`, or `h`".to_string()
            )
        );
        assert_eq!(
            Problem::Fraction.describe("s"),
            (
                "a duration is a whole number".to_string(),
                "use a smaller unit, such as `500 ms` for half a second".to_string()
            )
        );
        assert_eq!(
            Problem::Zero.describe("s").0,
            "a duration must be longer than zero"
        );
        assert_eq!(
            Problem::TooLong.describe("s").0,
            "this duration is too long"
        );
    }

    #[test]
    fn reads_a_setting_with_or_without_a_space() {
        assert_eq!(duration("100 ms"), Ok(100_000_000));
        assert_eq!(duration(" 15s "), Ok(15_000_000_000));
        assert_eq!(
            duration("1.5 s").unwrap_err().0,
            "a duration is a whole number"
        );
        assert_eq!(duration("2  min"), Ok(120_000_000_000));
        let not_a_duration = Err((
            "expected a duration, such as `100 ms`".to_string(),
            "write a whole number and then `ms`, `s`, `min`, or `h`".to_string(),
        ));
        for bad in ["ms", "", "5", ".5 s", "5. s", "1.2.3 s", "1..2 s", "-1 s"] {
            assert_eq!(duration(bad), not_a_duration, "{bad:?}");
        }
        assert_eq!(
            duration("5 sec").unwrap_err().0,
            "`sec` is not a unit of time"
        );
        assert_eq!(
            duration("0 s").unwrap_err().0,
            "a duration must be longer than zero"
        );
    }
}
