use vstd::prelude::*;

verus! {

// A fetched A64 word together with the pre-instruction value of its Rt.
// Ordinary EL0 execution is projected onto FPCR only. Kernel restoration,
// signals and instructions outside the analyzed image have a separate premise.
pub open spec fn writes_fpcr(word: u32) -> bool {
    (word & 0xffffffe0u32) == 0xd51b4400u32
}

pub open spec fn preserves_zero(word: u32) -> bool {
    !writes_fpcr(word) || (word & 31u32) == 31u32
}

// Connect the scan of all 32-bit encodings of MSR FPCR, Xt to the
// hypothesis consumed by the trace induction.
pub proof fn only_zero_writer_is_safe(word: u32)
    requires (word & 0xffffffe0u32) != 0xd51b4400u32 || word == 0xd51b441fu32,
    ensures preserves_zero(word),
{
    assert((0xd51b441fu32 & 31u32) == 31u32) by(bit_vector);
}

pub open spec fn next_control(control: u64, step: (u32, u64)) -> u64 {
    if writes_fpcr(step.0) {
        if (step.0 & 31u32) == 31u32 { 0u64 } else { step.1 }
    } else {
        control
    }
}

// MRS X8,FPCR; SUBS XZR,X8,#0; CSINC W0,WZR,WZR,NE; RET.
// TBZ W0,#0 takes the failure edge when the low bit is clear.
pub open spec fn readback_result(fpcr: u64) -> u32 {
    let zero_flag = fpcr.wrapping_sub(0u64) == 0u64;
    if !zero_flag { 0u32 } else { 0u32.wrapping_add(1u32) }
}

pub proof fn worker_guard(fpcr: u64)
    ensures ((readback_result(fpcr) & 1u32) != 0u32) == (fpcr == 0u64),
{
    assert(0u32.wrapping_add(1u32) == 1u32) by(bit_vector);
    assert((1u32 & 1u32) == 1u32 && (0u32 & 1u32) == 0u32) by(bit_vector);
}

pub proof fn establishes_zero(fpcr: u64, unused_register: u64)
    ensures next_control(fpcr, (0xd51b441fu32, unused_register)) == 0u64,
            readback_result(next_control(fpcr, (0xd51b441fu32, unused_register))) == 1u32,
{
    assert((0xd51b441fu32 & 0xffffffe0u32) == 0xd51b4400u32
           && (0xd51b441fu32 & 31u32) == 31u32) by(bit_vector);
}

pub open spec fn control_after(control: u64, steps: Seq<(u32, u64)>) -> u64
    decreases steps.len(),
{
    if steps.len() == 0 { control }
    else { next_control(control_after(control, steps.drop_last()), steps.last()) }
}

pub proof fn zero_for_every_prefix(steps: Seq<(u32, u64)>)
    requires forall|i: int| 0 <= i < steps.len() ==> preserves_zero(#[trigger] steps[i].0),
    ensures control_after(0u64, steps) == 0u64,
    decreases steps.len(),
{
    if steps.len() > 0 {
        let prefix = steps.drop_last();
        assert forall|i: int| 0 <= i < prefix.len() implies preserves_zero(#[trigger] prefix[i].0) by {
            assert(prefix[i] == steps[i]);
        }
        zero_for_every_prefix(prefix);
        assert(steps.last() == steps[steps.len() - 1]);
        assert(preserves_zero(steps[steps.len() - 1].0));
    }
}
}
