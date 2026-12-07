//! Finite distributions for successive 32-byte NSM fills that complete successfully.
use crate::{challenge_sampling as finite, entropy};
use vstd::prelude::*;

verus! {
pub open spec fn surplus(extra: Seq<nat>) -> nat
    decreases extra.len(),
{
    if extra.len() == 0 { 0 } else { extra[0] + surplus(extra.skip(1)) }
}

pub open spec fn size(extra: Seq<nat>) -> nat {
    32 * extra.len() + surplus(extra)
}

/// Each entry records how many bytes from its last decoded reply were discarded.
pub open spec fn selected(extra: Seq<nat>, raw: Seq<u8>) -> Seq<u8>
    decreases extra.len(),
{
    if extra.len() == 0 { Seq::empty() } else {
        raw.take(32) + selected(extra.skip(1), raw.skip(32 + extra[0] as int))
    }
}

pub open spec fn discarded(extra: Seq<nat>, raw: Seq<u8>) -> Seq<u8>
    decreases extra.len(),
{
    if extra.len() == 0 { Seq::empty() } else {
        raw.subrange(32, 32 + extra[0] as int)
            + discarded(extra.skip(1), raw.skip(32 + extra[0] as int))
    }
}

pub open spec fn interleave(extra: Seq<nat>, seeds: Seq<u8>, rest: Seq<u8>) -> Seq<u8>
    decreases extra.len(),
{
    if extra.len() == 0 { Seq::empty() } else {
        seeds.take(32) + rest.take(extra[0] as int)
            + interleave(extra.skip(1), seeds.skip(32), rest.skip(extra[0] as int))
    }
}

proof fn sequence_parts<A>(a: Seq<A>, b: Seq<A>, c: Seq<A>)
    ensures
        (a+b+c).take(a.len() as int) == a,
        (a+b+c).subrange(a.len() as int, (a.len()+b.len()) as int) == b,
        (a+b+c).skip((a.len()+b.len()) as int) == c,
{
    assert((a+b+c).take(a.len() as int) =~= a);
    assert((a+b+c).subrange(a.len() as int, (a.len()+b.len()) as int) =~= b);
    assert((a+b+c).skip((a.len()+b.len()) as int) =~= c);
}

pub proof fn recover_inputs(extra: Seq<nat>, seeds: Seq<u8>, rest: Seq<u8>)
    requires seeds.len() == 32*extra.len(), rest.len() == surplus(extra),
    ensures
        interleave(extra,seeds,rest).len() == size(extra),
        selected(extra,interleave(extra,seeds,rest)) == seeds,
        discarded(extra,interleave(extra,seeds,rest)) == rest,
    decreases extra.len(),
{
    if extra.len() == 0 {
        assert(seeds =~= Seq::empty());
        assert(rest =~= Seq::empty());
    } else {
        let d = extra[0] as int;
        let next = interleave(extra.skip(1),seeds.skip(32),rest.skip(d));
        recover_inputs(extra.skip(1),seeds.skip(32),rest.skip(d));
        sequence_parts(seeds.take(32),rest.take(d),next);
        assert(seeds.take(32)+seeds.skip(32) =~= seeds);
        assert(rest.take(d)+rest.skip(d) =~= rest);
    }
}

pub proof fn recover_tape(extra: Seq<nat>, raw: Seq<u8>)
    requires raw.len() == size(extra),
    ensures
        selected(extra,raw).len() == 32*extra.len(),
        discarded(extra,raw).len() == surplus(extra),
        interleave(extra,selected(extra,raw),discarded(extra,raw)) == raw,
    decreases extra.len(),
{
    if extra.len() == 0 {
        assert(raw =~= Seq::empty());
    } else {
        let d = extra[0] as int;
        let next = raw.skip(32+d);
        recover_tape(extra.skip(1),next);
        let seed = raw.take(32);
        let drop = raw.subrange(32,32+d);
        let seeds = selected(extra,raw);
        let rest = discarded(extra,raw);
        assert(seeds.take(32) =~= seed);
        assert(seeds.skip(32) =~= selected(extra.skip(1),next));
        assert(rest.take(d) =~= drop);
        assert(rest.skip(d) =~= discarded(extra.skip(1),next));
        assert(seed+drop+next =~= raw);
    }
}

/// Number a tape inside the fiber of one specified successful seed sequence.
pub open spec fn index(extra: Seq<nat>, raw: Seq<u8>) -> nat {
    finite::rank(discarded(extra,raw))
}

pub open spec fn tape(extra: Seq<nat>, seeds: Seq<u8>, i: nat) -> Seq<u8> {
    interleave(extra,seeds,finite::bytes(i,surplus(extra)))
}

pub proof fn fiber_forward(extra: Seq<nat>, seeds: Seq<u8>, i: nat)
    requires seeds.len() == 32*extra.len(), i < finite::power(256,surplus(extra)),
    ensures tape(extra,seeds,i).len() == size(extra), selected(extra,tape(extra,seeds,i)) == seeds,
        index(extra,tape(extra,seeds,i)) == i,
{
    finite::rank_roundtrip(i,surplus(extra));
    recover_inputs(extra,seeds,finite::bytes(i,surplus(extra)));
}

pub proof fn fiber_reverse(extra: Seq<nat>, raw: Seq<u8>)
    requires raw.len() == size(extra),
    ensures index(extra,raw) < finite::power(256,surplus(extra)),
        tape(extra,selected(extra,raw),index(extra,raw)) == raw,
{
    recover_tape(extra,raw);
    finite::byte_roundtrip(discarded(extra,raw));
}

/// Exercise the actual verified fill entry. The next successful sample starts
/// after every supplied byte, including any unused part of the last NSM reply.
pub fn observed_fill<S: entropy::Source>(source: &mut S, failed: &mut bool, out: &mut [u8;32]) -> (ok:bool)
    ensures
        *final(failed) == (*old(failed) || !ok),
        ok ==> final(source).supplied().len() >= old(source).supplied().len()+32,
        ok ==> final(source).supplied().take(old(source).supplied().len() as int) == old(source).supplied(),
        ok ==> {
            let added = final(source).supplied().skip(old(source).supplied().len() as int);
            &&& added.len() >= 32
            &&& selected(seq![(added.len()-32) as nat], added) == final(out)@
            &&& discarded(seq![(added.len()-32) as nat], added) == added.skip(32)
        },
        !ok ==> forall|i:int| 0 <= i < 32 ==> #[trigger] final(out)@[i] == 0,
{
    let ghost before = source.supplied().len() as int;
    let ok = entropy::fill(source,failed,&mut out[..]);
    proof {
        if ok {
            let added = source.supplied().skip(before);
            let extra = seq![(added.len()-32) as nat];
            reveal_with_fuel(selected,2);
            reveal_with_fuel(discarded,2);
            assert(extra.skip(1) =~= Seq::empty());
            assert(added.take(32) =~= out@);
            assert(added.subrange(32,32+extra[0] as int) =~= added.skip(32));
            assert(selected(extra,added) =~= out@);
            assert(discarded(extra,added) =~= added.skip(32));
        }
    }
    ok
}

/// Append one completed device log segment to an arbitrary previously observed history.
pub proof fn append_fill(extra: Seq<nat>, old_raw: Seq<u8>, added: Seq<u8>)
    requires old_raw.len() == size(extra), added.len() >= 32,
    ensures ({
        let next = extra.push((added.len()-32) as nat);
        &&& size(next) == old_raw.len() + added.len()
        &&& selected(next,old_raw+added) == selected(extra,old_raw) + added.take(32)
        &&& discarded(next,old_raw+added) == discarded(extra,old_raw) + added.skip(32)
    }),
    decreases extra.len(),
{
    let d = (added.len()-32) as nat;
    reveal_with_fuel(selected,2);
    reveal_with_fuel(discarded,2);
    reveal_with_fuel(surplus,2);
    let next = extra.push(d);
    if extra.len() == 0 {
        assert(old_raw =~= Seq::empty());
        assert(next.skip(1) =~= Seq::empty());
        assert(added.subrange(32,32+d as int) =~= added.skip(32));
    } else {
        let p = 32+extra[0] as int;
        assert(extra.skip(1).push(d) =~= next.skip(1));
        assert((old_raw+added).take(32) =~= old_raw.take(32));
        assert((old_raw+added).subrange(32,p) =~= old_raw.subrange(32,p));
        assert((old_raw+added).skip(p) =~= old_raw.skip(p)+added);
        append_fill(extra.skip(1),old_raw.skip(p),added);
        assert(selected(next,old_raw+added) =~= selected(extra,old_raw)+added.take(32));
        assert(discarded(next,old_raw+added) =~= discarded(extra,old_raw)+added.skip(32));
    }
}

pub fn next_fill<S: entropy::Source>(source: &mut S, failed: &mut bool, out: &mut [u8;32],
    Ghost(origin): Ghost<int>, Ghost(extra): Ghost<Seq<nat>>) -> (ok:bool)
    requires 0<=origin<=old(source).supplied().len(), old(source).supplied().skip(origin).len() == size(extra),
    ensures
        *final(failed) == (*old(failed) || !ok),
        !ok ==> forall|i:int| 0<=i<32 ==> #[trigger] final(out)@[i]==0,
        ok ==> ({
            let before = old(source).supplied().skip(origin);
            let after = final(source).supplied().skip(origin);
            let added = after.skip(before.len() as int);
            let next = extra.push((added.len()-32) as nat);
            &&& size(next) == after.len()
            &&& selected(next,after) == selected(extra,before)+final(out)@
            &&& discarded(next,after) == discarded(extra,before)+added.skip(32)
        }),
{
    let ghost original = source.supplied();
    let ok = observed_fill(source,failed,out);
    proof {
        if ok {
            let before = original.skip(origin);
            let after = source.supplied().skip(origin);
            let added = source.supplied().skip(original.len() as int);
            let whole = source.supplied();
            assert(after.skip(before.len() as int) =~= added);
            assert forall|i:int| 0<=i<before.len() implies #[trigger] after[i]==before[i] by {
                assert(whole.take(original.len() as int)[origin+i] == original[origin+i]);
            }
            assert(after =~= before+added);
            assert(added.take(32) =~= out@);
            append_fill(extra,before,added);
        }
    }
    ok
}
}
