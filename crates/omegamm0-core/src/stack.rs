//! Fixed-capacity storage for expressions and proof obligations.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
#[repr(u8)]
pub enum Error {
    Genesis = 9,
    IllegalDeclaration = 10,
    Witness = 11,
    Proof = 12,
    Syntax = 13,
    ResourceLimit = 14,
}

type Result<T> = core::result::Result<T, Error>;

pub(crate) struct Stack<T, const N: usize> {
    pub(crate) slots: [T; N],
    pub(crate) len: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T: Copy + Default, const N: usize> Stack<T, N> {
    #[cfg_attr(verus_keep_ghost, verus_spec(s => ensures s.len == 0))]
    pub(crate) fn new() -> Self {
        Self {
            slots: [T::default(); N],
            len: 0,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.is_ok() == (old(self).len < N),
            r.is_ok() ==> final(self).len == old(self).len + 1,
            r.is_ok() ==> final(self).slots@ == old(self).slots@.update(old(self).len as int, item),
            r.is_err() ==> r == Err::<(), Error>(Error::ResourceLimit) && *final(self) == *old(self),
    ))]
    pub(crate) fn push(&mut self, item: T) -> Result<()> {
        if self.len >= N {
            return Err(Error::ResourceLimit);
        }
        self.slots[self.len] = item;
        self.len += 1;
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.is_ok() == (0 < old(self).len <= N),
            r.is_ok() ==> final(self).len + 1 == old(self).len,
            r.is_ok() ==> r == Ok::<T, Error>(old(self).slots@[final(self).len as int]),
            r.is_err() ==> r == Err::<T, Error>(Error::Proof) && final(self).len == old(self).len,
            final(self).slots == old(self).slots,
    ))]
    pub(crate) fn pop(&mut self) -> Result<T> {
        if self.len == 0 || self.len > N {
            return Err(Error::Proof);
        }
        self.len -= 1;
        Ok(self.slots[self.len])
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.is_ok() == (i < self.len <= N),
            r.is_ok() ==> r == Ok::<T, Error>(self.slots@[i as int]),
            r.is_err() ==> r == Err::<T, Error>(Error::Proof),
    ))]
    pub(crate) fn get(&self, i: usize) -> Result<T> {
        if i < self.len && self.len <= N {
            Ok(self.slots[i])
        } else {
            Err(Error::Proof)
        }
    }
}
