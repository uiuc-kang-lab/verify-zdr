//! One UTF-8 repair transition for the two-slot reply path.
use super::*;
use crate::embedding::select;

verus! {

#[inline(always)]
fn select_byte(take: bool, previous: u8, next: u8) -> (v: u8)
    ensures v == if take { next } else { previous },
{
    select(take,previous as u32,next as u32) as u8
}

#[inline(always)]
fn scalar_width(b: u8) -> (w: usize)
    ensures w == width(b), w <= 4,
{
    (b < 128) as usize + 2 * (((b >= 0xc2) & (b <= 0xdf)) as usize)
        + 3 * (((b >= 0xe0) & (b <= 0xef)) as usize)
        + 4 * (((b >= 0xf0) & (b <= 0xf4)) as usize)
}

impl TextDecoder {
    /// Run the same transition on every physical byte and commit its state
    /// and emission only for positions in the logical token.
    #[inline(never)]
    pub(super) fn reply_slot(&mut self, active: bool, byte: u8, emitted: &mut [u8;6]) -> (n: usize)
        requires old(self).valid(),
        ensures final(self).valid(), n <= 6,
            active ==> (final(self).state(),final(emitted)@.take(n as int)) == byte_step(old(self).state(),byte),
            !active ==> final(self).state() == old(self).state() && n == 0,
    {
        #[cfg(test)]
        tests::record_visit();
        let previous = self.pending;
        let previous_len = self.len;
        let count = self.step_reply(byte,emitted);
        let ghost candidate = self.pending@;
        let ghost next = self.state();
        let ghost candidate_len = self.len;
        let ghost candidate_valid = self.valid();
        for i in 0..4
            invariant forall|k:int| 0 <= k < 4 ==> #[trigger] self.pending@[k] ==
                    if !active && k < i { previous@[k] } else { candidate[k] },
        {
            self.pending[i] = select_byte(active,previous[i],self.pending[i]);
        }
        self.len = select(active,previous_len as u32,self.len as u32) as usize;
        proof {
            if active {
                assert(self.pending@ =~= candidate);
                assert(self.state() =~= next);
            } else {
                assert(self.pending@ =~= old(self).pending@);
                assert(self.state() =~= old(self).state());
            }
        }
        select(active,0,count as u32) as usize
    }

    /// Compute the pending state and all six emission slots on every call.
    /// A rejected pending prefix and an invalid new lead can each emit U+FFFD.
    #[inline(never)]
    pub(super) fn step_reply(&mut self, byte: u8, emitted: &mut [u8;6]) -> (n: usize)
        requires old(self).valid(),
        ensures final(self).valid(), n <= 6,
            final(self).state() == byte_step(old(self).state(),byte).0,
            final(emitted)@.take(n as int) == byte_step(old(self).state(),byte).1,
            written(final(emitted)@,final(emitted)@.take(n as int)),
    {
        let count = self.len;
        let first = self.pending[0];
        let allowed = (byte >= 0x80) & (byte <= 0xbf) & ((count != 1)
            | (((first != 0xe0) | (byte >= 0xa0)) & ((first != 0xed) | (byte <= 0x9f))
            & ((first != 0xf0) | (byte >= 0x90)) & ((first != 0xf4) | (byte <= 0x8f))));
        let follows = (count != 0) & allowed;
        let complete = follows & (count+1 == scalar_width(first));
        let extend = follows & !complete;
        let rejected = (count != 0) & !allowed;
        let w = scalar_width(byte);
        let lead = !follows & (w >= 2);
        let invalid = !follows & (w == 0);
        let ascii = !follows & (w == 1);

        let mut joined = self.pending;
        for i in 0..4
            invariant count <= 3,
                forall|k:int| 0 <= k < 4 ==> #[trigger] joined@[k] ==
                    if k < i && k == count { byte } else { old(self).pending@[k] },
                forall|k:int| 0 <= k < i ==> #[trigger] self.pending@[k] ==
                    if extend { joined@[k] } else if lead && k == 0 { byte } else { 0u8 },
        {
            joined[i] = select_byte(i == count,joined[i],byte);
            self.pending[i] = select_byte(extend,select_byte(lead & (i == 0),0,byte),joined[i]);
        }
        self.len = select(extend,0,(count+1) as u32) as usize + lead as usize;

        let replacement = rejected | invalid;
        emitted[0] = select_byte(complete,select_byte(ascii,0,byte),joined[0]);
        emitted[0] = select_byte(replacement,emitted[0],0xef);
        emitted[1] = select_byte(complete,select_byte(replacement,0,0xbf),joined[1]);
        emitted[2] = select_byte(complete,select_byte(replacement,0,0xbd),joined[2]);
        emitted[3] = select_byte(complete,select_byte(rejected & ascii,0,byte),joined[3]);
        emitted[3] = select_byte(rejected & invalid,emitted[3],0xef);
        emitted[4] = select_byte(rejected & invalid,0,0xbf);
        emitted[5] = select_byte(rejected & invalid,0,0xbd);
        let used = select(complete,0,(count+1) as u32) as usize + 3*(rejected as usize)
            + 3*(invalid as usize) + ascii as usize;
        proof {
            let p = old(self).state();
            assert(joined@.take(count+1) =~= p.push(byte));
            assert forall|k:int| count < k < 4 implies #[trigger] joined@[k] == 0 by {
                assert(old(self).pending@.skip(count as int)[k-count] == 0);
            }
            assert(self.state() =~= byte_step(p,byte).0);
            if extend {
                assert forall|k:int| 1 <= k < self.state().len() implies
                    continuation(self.state()[0], k as nat, #[trigger] self.state()[k]) by {
                    if k < count { assert(self.state()[k] == p[k]); }
                }
            }
            assert forall|k:int| 0 <= k < self.pending@.skip(self.len as int).len() implies
                #[trigger] self.pending@.skip(self.len as int)[k] == 0 by {
                assert(self.pending@.skip(self.len as int)[k] == self.pending@[self.len+k]);
            }
            let expected = byte_step(p,byte).1;
            assert(emitted@.take(used as int) =~= expected);
            assert forall|k:int| 0 <= k < 6-used implies #[trigger] emitted@.skip(used as int)[k] == 0 by {
                assert(emitted@.skip(used as int)[k] == emitted@[used+k]);
            }
        }
        used
    }
}
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use core::cell::Cell;

    std::thread_local! { static VISITS: Cell<usize> = const { Cell::new(0) }; }

    pub(super) fn record_visit() {
        VISITS.with(|visits| visits.set(visits.get()+1));
    }

    #[test]
    fn padding_and_errors_consume_both_token_buffers() {
        for ids in [[0,0],[151643,151645],[151669,0],[0,151669],[56940,56940]] {
            for capacity in [0,1,1024] {
                for skip in [false,true] {
                    let mut expected = [0xff;1024];
                    let mut actual = expected;
                    let reference = decode(&ids,&mut expected[..capacity],skip);
                    VISITS.with(|visits| visits.set(0));
                    assert_eq!(decode_reply_slots(&ids,&mut actual[..capacity],skip),reference);
                    assert_eq!(actual,expected);
                    VISITS.with(|visits| assert_eq!(visits.get(),256));
                }
            }
        }
    }

    #[test]
    fn all_next_bytes_preserve_repair_state_and_emitted_text() {
        let prefixes: &[&[u8]] = &[&[], &[0xc2], &[0xe0], &[0xed], &[0xf0], &[0xf4],
            &[0xe0,0xa0], &[0xf0,0x90], &[0xf4,0x8f,0xbf]];
        for &prefix in prefixes {
            for byte in 0..=255 {
                let mut expected = TextDecoder::new();
                let mut actual = TextDecoder::new();
                for &b in prefix {
                    expected.step(b,&mut [0;6]);
                    actual.reply_slot(true,b,&mut [0;6]);
                }
                let mut old_output = [0xff;6];
                let mut new_output = old_output;
                assert_eq!(actual.reply_slot(false,byte,&mut new_output),0);
                assert_eq!((actual.pending,actual.len),(expected.pending,expected.len));
                let n = expected.step(byte,&mut old_output);
                assert_eq!(actual.reply_slot(true,byte,&mut new_output),n);
                assert_eq!(new_output,old_output);
                assert_eq!((actual.pending,actual.len),(expected.pending,expected.len));
            }
        }
    }
}
