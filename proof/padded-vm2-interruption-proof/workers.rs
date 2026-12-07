//! Lift the two socket outcomes to the existing addressed private-return queue.
use crate::{addressed::{self, Address}, experiment as e, joint, private_return};
use vstd::prelude::*;

verus! {

pub type Poll = (e::State<()>, (), Seq<joint::PrivateReply>);

// Only completion of this client's private read and receipt write permits polling its record.
pub open spec fn client_poll(state: e::State<()>, owner: Address, returned: Option<Seq<u8>>) -> Poll {
    addressed::poll(state, owner, returned.is_some())
}

// A stopped client preserves all pending entries, whether the other worker proceeds or stays pending.
pub proof fn refusal(state: e::State<()>, interrupted: Address, returned: Option<Seq<u8>>)
    requires returned.is_none(),
    ensures client_poll(state, interrupted, returned) == (state, (), Seq::<joint::PrivateReply>::empty()),
{}

pub open spec fn outcomes(interrupted: Address, survivor: Address, state: e::State<()>,
    short_record: Option<Seq<u8>>, full_record: Option<Seq<u8>>) -> bool {
    let short = client_poll(state, interrupted, short_record);
    let full = client_poll(short.0, survivor, full_record);
    let k = addressed::key(survivor);
    let other = addressed::key(interrupted);
    let retry = addressed::poll(full.0, survivor, true);
    &&& short.0 == state && short.2 == Seq::<joint::PrivateReply>::empty()
    &&& short.0.0.awaiting_receipt.contains_key(k)
    &&& short.0.0.awaiting_receipt[k] == state.0.awaiting_receipt[k]
    &&& full.2 == seq![addressed::reply(survivor, full_record.unwrap())]
    &&& full.0 == (e::Protected{awaiting_receipt: state.0.awaiting_receipt.remove(k), ..state.0}, state.1)
    &&& full.0.0.awaiting_receipt.contains_key(other)
    &&& full.0.0.awaiting_receipt[other] == state.0.awaiting_receipt[other]
    &&& !full.0.0.awaiting_receipt.contains_key(k)
    &&& retry.0 == full.0 && retry.2 == Seq::<joint::PrivateReply>::empty()
}

// The full queue key suffices to preserve a different entry.
pub proof fn finish(interrupted: Address, survivor: Address, state: e::State<()>,
    short_record: Option<Seq<u8>>, full_record: Option<Seq<u8>>)
    requires
        addressed::key(interrupted) != addressed::key(survivor),
        state.0.awaiting_receipt.contains_key(addressed::key(interrupted)),
        state.0.awaiting_receipt.contains_key(addressed::key(survivor)),
        short_record.is_none(),
        full_record == Some(state.0.awaiting_receipt[addressed::key(survivor)].record),
    ensures outcomes(interrupted, survivor, state, short_record, full_record),
{
    refusal(state, interrupted, short_record);
}

// Both role assignments start from the same pair of genuine publications. The records may
// even be byte-for-byte identical; ownership is selected by address.
pub proof fn either_worker(a: Address, b: Address, state: e::State<()>, ma: Seq<u8>, mb: Seq<u8>)
    requires addressed::key(a) != addressed::key(b),
    ensures ({
        let ready = private_return::queued(private_return::queued(state, a, ma), b, mb);
        &&& outcomes(a, b, ready, None, Some(mb))
        &&& outcomes(b, a, ready, None, Some(ma))
    }),
{
    let ready = private_return::queued(private_return::queued(state, a, ma), b, mb);
    assert(addressed::key(a) != addressed::key(b));
    finish(a, b, ready, None, Some(mb));
    finish(b, a, ready, None, Some(ma));
}


pub open spec fn capture_address(b: bool) -> Address {
    if b { Address{context:72, attempt:14, socket:0} }
    else { Address{context:71, attempt:13, socket:0} }
}

// Instantiate each recorded orientation and prefix length. As in the capture,
// the survivor's completed receipt write returns its own record. The selected
// socket's private return requires a complete read; the measured prefix rules it out.
pub proof fn captured_cut(interrupt_b: bool, cut: nat, frame: Seq<u8>, received: Seq<u8>,
    state: e::State<()>, interrupted_bytes: Seq<u8>, survivor_bytes: Seq<u8>,
    interrupted_result: Option<Seq<u8>>)
    requires
        cut == 3 || cut == 4 || cut == 61473,
        frame.len() == 61474, received == frame.take(cut as int),
        interrupted_result.is_some() ==> received.len() == frame.len(),
    ensures ({
        let i = capture_address(interrupt_b);
        let s = capture_address(!interrupt_b);
        let ready = private_return::queued(private_return::queued(state, i, interrupted_bytes), s, survivor_bytes);
        &&& received.len() == cut && received != frame && interrupted_result.is_none()
        &&& outcomes(i, s, ready, interrupted_result, Some(survivor_bytes))
        &&& addressed::reply(i, interrupted_bytes).address != addressed::reply(s, survivor_bytes).address
    }),
{
    let i = capture_address(interrupt_b);
    let s = capture_address(!interrupt_b);
    either_worker(i, s, state, interrupted_bytes, survivor_bytes);
}

}
