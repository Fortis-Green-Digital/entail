//! A global allocator that counts bytes, so the fuzz target can fail an
//! input whose memory grows faster than its length. libFuzzer's own
//! `-malloc_limit_mb` needs a sanitizer, and its `-rss_limit_mb` cannot see
//! growth on inputs of a few kilobytes.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

/// Bytes an input may allocate at its peak for each byte of its length.
const BYTES_PER_INPUT_BYTE: usize = 1024;

/// Bytes any input may allocate at its peak, whatever its length.
const BASE_BYTES: usize = 1 << 20;

/// The system allocator, counting the bytes the program holds and the most
/// it has held since the last [`Counting::start`].
pub struct Counting {
    /// Bytes allocated and not yet freed.
    held: AtomicUsize,
    /// The highest `held` since the last `start`.
    peak: AtomicUsize,
}

impl Counting {
    /// A counter that has seen no allocations. Not named `new`, which
    /// cargo-mutants would skip.
    pub const fn zero() -> Counting {
        Counting {
            held: AtomicUsize::new(0),
            peak: AtomicUsize::new(0),
        }
    }

    /// Records `bytes` more held.
    fn add(&self, bytes: usize) {
        let held = self.held.fetch_add(bytes, Relaxed) + bytes;
        self.peak.fetch_max(held, Relaxed);
    }

    /// Records `bytes` fewer held.
    fn sub(&self, bytes: usize) {
        self.held.fetch_sub(bytes, Relaxed);
    }

    /// Runs `f`, which handles input `len` bytes long, and fails if it
    /// allocated more at its peak than [`BYTES_PER_INPUT_BYTE`] times `len`
    /// plus [`BASE_BYTES`], above what was held before.
    pub fn within_bound(
        &self,
        len: usize,
        f: impl FnOnce() -> Result<(), String>,
    ) -> Result<(), String> {
        let before = self.held.load(Relaxed);
        self.peak.store(before, Relaxed);
        f()?;
        let peak = self.peak.load(Relaxed) - before;
        let bound = BYTES_PER_INPUT_BYTE * len + BASE_BYTES;
        if peak > bound {
            return Err(format!(
                "an input of {len} bytes allocated {peak} bytes at its peak, over the bound of \
                 {bound}"
            ));
        }
        Ok(())
    }
}

// cargo-mutants never mutates `unsafe fn`, so these only forward to the
// system allocator and leave the counting to `add` and `sub`.
unsafe impl GlobalAlloc for Counting {
    // mutants: forwards to System and counts through `add`.
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller keeps `GlobalAlloc::alloc`'s contract.
        let ptr = unsafe { System.alloc(layout) };
        if !ptr.is_null() {
            self.add(layout.size());
        }
        ptr
    }

    // mutants: forwards to System and counts through `sub`.
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller keeps `GlobalAlloc::dealloc`'s contract.
        unsafe { System.dealloc(ptr, layout) };
        self.sub(layout.size());
    }

    // mutants: forwards to System and counts through `add` and `sub`.
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: the caller keeps `GlobalAlloc::realloc`'s contract.
        let new = unsafe { System.realloc(ptr, layout, new_size) };
        if !new.is_null() {
            self.add(new_size);
            self.sub(layout.size());
        }
        new
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The bound for an input of 2 bytes.
    const BOUND: usize = 2 * 1024 + (1 << 20);

    /// A counter, not the global allocator, holding 1000 bytes after a
    /// peak far over the bound.
    fn counter() -> Counting {
        let counting = Counting::zero();
        counting.add(3 * BOUND);
        counting.sub(3 * BOUND - 1000);
        counting
    }

    #[test]
    fn fails_an_input_whose_peak_passes_the_bound() {
        let peak_of = |bytes: usize| {
            let counting = counter();
            counting.within_bound(2, || {
                counting.add(bytes);
                counting.sub(bytes);
                Ok(())
            })
        };
        // Only what the input adds counts, not the 1000 bytes held before
        // or the earlier peak.
        assert_eq!(peak_of(0), Ok(()));
        assert_eq!(peak_of(BOUND), Ok(()));
        assert_eq!(
            peak_of(BOUND + 1),
            Err(format!(
                "an input of 2 bytes allocated {} bytes at its peak, over the bound of {BOUND}",
                BOUND + 1
            ))
        );
    }

    #[test]
    fn freed_bytes_do_not_count_toward_the_peak() {
        let counting = counter();
        let half = BOUND / 2 + 1;
        let checked = counting.within_bound(2, || {
            counting.add(half);
            counting.sub(half);
            counting.add(half);
            Ok(())
        });
        assert_eq!(checked, Ok(()));
    }

    #[test]
    fn passes_on_the_inputs_own_failure() {
        let counting = counter();
        let checked = counting.within_bound(2, || Err("broken".to_owned()));
        assert_eq!(checked, Err("broken".to_owned()));
    }
}
