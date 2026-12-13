//! MM0B v1 command decoding for the zero-axiom profile.
#[cfg(verus_keep_ghost)]
extern crate vstd;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Only public term/definition and theorem records may follow the sort table.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == Some(false) <==> opcode == 5,
        r == Some(true) <==> opcode == 6,
        r.is_none() <==> opcode != 5 && opcode != 6,
))]
pub fn declaration(opcode: u8) -> Option<bool> {
    match opcode {
        5 => Some(false),
        6 => Some(true),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.0 == tag % 64,
        r.1 == if tag < 64 {0usize} else if tag < 128 {1} else if tag < 192 {2} else {4},
))]
pub fn split(tag: u8) -> (u8, usize) {
    let len = if tag < 64 {
        0
    } else if tag < 128 {
        1
    } else if tag < 192 {
        2
    } else {
        4
    };
    (tag % 64, len)
}

// Supported widths also cover the table fields. All arithmetic fits u32.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (b.len() == 0 || b.len() == 1 || b.len() == 2 || b.len() == 4),
        b.len() == 0 ==> r.unwrap() == 0,
        b.len() == 1 ==> r.unwrap() == b[0],
        b.len() == 2 ==> r.unwrap() == b[0] + 256 * b[1],
        b.len() == 4 ==> r.unwrap() == b[0] + 256 * b[1] + 65536 * b[2] + 16777216 * b[3],
))]
pub fn little(b: &[u8]) -> Option<u32> {
    match b.len() {
        0 => Some(0),
        1 => Some(b[0] as u32),
        2 => Some(b[0] as u32 + 256 * b[1] as u32),
        4 => Some(b[0] as u32 + 256 * b[1] as u32 + 65536 * b[2] as u32 + 16777216 * b[3] as u32),
        _ => None,
    }
}
