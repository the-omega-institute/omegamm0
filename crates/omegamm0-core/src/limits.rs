//! Checked ranges used by the MMB reader and proof stack.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Exclusive end of a range contained in [0, limit).
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_some() == (start + count <= limit),
        result.is_some() ==> result.unwrap() == start + count,
))]
pub fn end(start: usize, count: usize, limit: usize) -> Option<usize> {
    if start <= limit && count <= limit - start {
        Some(start + count)
    } else {
        None
    }
}

/// First argument of an application, or None if the stack is too short.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_some() == (arity <= height),
        result.is_some() ==> result.unwrap() + arity == height,
))]
pub fn base(height: usize, arity: usize) -> Option<usize> {
    if arity <= height {
        Some(height - arity)
    } else {
        None
    }
}
