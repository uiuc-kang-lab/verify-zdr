//! Finite entropy tapes for the Linux client's public challenge and private ephemeral.
use crate::{challenge_sampling as finite, noise_encoding as encoding};
use vstd::prelude::*;

verus! {

/// One public return in either native read loop. errno matters only for -1.
pub struct Call {
    pub file_backend:bool,
    pub returned:i64,
    pub errno:i32,
}
pub open spec fn interrupted(c:Call)->bool { c.returned == -1 && c.errno == 4 }
pub open spec fn progress(c:Call,need:nat)->bool { 0 < c.returned <= need }

/// A complete call history stops exactly when the last byte was returned.
pub open spec fn complete(need:nat, log:Seq<Call>)->bool
    decreases log.len(),
{
    if log.len()==0 { need==0 }
    else if need==0 { false }
    else if interrupted(log[0]) { complete(need,log.skip(1)) }
    else { progress(log[0],need) && complete((need-log[0].returned) as nat,log.skip(1)) }
}

/// Interpret the native read results, accumulating bytes and preserving the
/// unconsumed suffix for the next call. A malformed or incomplete log cannot succeed.
pub open spec fn fill(need:nat,log:Seq<Call>,raw:Seq<u8>)->Option<(Seq<u8>,Seq<u8>)>
    decreases log.len(),
{
    if log.len()==0 {
        if need==0 {Some((Seq::empty(),raw))} else {None}
    } else if need==0 {None}
    else if interrupted(log[0]) {fill(need,log.skip(1),raw)}
    else {
        let n=log[0].returned as int;
        if !progress(log[0],need) || n>raw.len() {None} else {
            match fill((need-n) as nat,log.skip(1),raw.skip(n)) {
                Some((more,rest))=>Some((raw.take(n)+more,rest)),
                None=>None,
            }
        }
    }
}

pub proof fn exact_fill(need:nat,log:Seq<Call>,raw:Seq<u8>)
    ensures fill(need,log,raw)==
        (if complete(need,log) && need<=raw.len() {Some((raw.take(need as int),raw.skip(need as int)))} else {None}),
    decreases log.len(),
{
    if log.len()==0 && need==0 {
        assert(raw.take(0) =~= Seq::empty());
        assert(raw.skip(0) =~= raw);
    } else if log.len()>0 && need>0 {
        if interrupted(log[0]) {
            exact_fill(need,log.skip(1),raw);
        } else if progress(log[0],need) && log[0].returned<=raw.len() {
            let n=log[0].returned as int;
            let k=(need-n) as nat;
            exact_fill(k,log.skip(1),raw.skip(n));
            if need<=raw.len() {
                assert(raw.take(n)+raw.skip(n).take(k as int) =~= raw.take(need as int));
                assert(raw.skip(n).skip(k as int) =~= raw.skip(need as int));
            }
        }
    }
}

pub type First = spec_fn(Seq<u8>)->Seq<Call>;
pub type Next = spec_fn(Seq<u8>,Seq<u8>)->Seq<Call>;

/// The second schedule sees prior public history and the returned challenge.
pub open spec fn pair(h:Seq<u8>,first:First,next:Next,raw:Seq<u8>)
    ->Option<(Seq<u8>,Seq<u8>,Seq<u8>)> {
    match fill(32,first(h),raw) {
        Some((c,left))=>match fill(32,next(h,c),left) {
            Some((ephemeral,rest))=>Some((c,ephemeral,rest)), None=>None,
        },
        None=>None,
    }
}
pub open spec fn admissible(h:Seq<u8>,first:First,next:Next,c:Seq<u8>)->bool {
    complete(32,first(h)) && complete(32,next(h,c))
}

pub proof fn exact_pair(h:Seq<u8>,first:First,next:Next,raw:Seq<u8>)
    ensures pair(h,first,next,raw)==
        (if raw.len()>=64 && admissible(h,first,next,raw.take(32)) {
            Some((raw.take(32),raw.subrange(32,64),raw.skip(64)))
        } else {None}),
{
    exact_fill(32,first(h),raw);
    if raw.len()>=32 {
        exact_fill(32,next(h,raw.take(32)),raw.skip(32));
        if raw.len()>=64 {
            assert(raw.skip(32).take(32) =~= raw.subrange(32,64));
            assert(raw.skip(32).skip(32) =~= raw.skip(64));
        }
    }
}

/// One integer in the existing finite 64-byte sample space realizes this pair.
pub proof fn raw_forward(h:Seq<u8>,first:First,next:Next,c:Seq<u8>,e:Seq<u8>)
    requires c.len()==32, e.len()==32, admissible(h,first,next,c),
    ensures finite::rank(c+e)<finite::power(256,64),
        pair(h,first,next,finite::bytes(finite::rank(c+e),64))==Some((c,e,Seq::empty())),
{
    let raw=c+e;
    finite::byte_roundtrip(raw);
    assert(raw.take(32) =~= c);
    assert(raw.subrange(32,64) =~= e);
    assert(raw.skip(64) =~= Seq::empty());
    exact_pair(h,first,next,raw);
}

pub proof fn raw_reverse(h:Seq<u8>,first:First,next:Next,i:nat,c:Seq<u8>,e:Seq<u8>,rest:Seq<u8>)
    requires i<finite::power(256,64),pair(h,first,next,finite::bytes(i,64))==Some((c,e,rest)),
    ensures c.len()==32,e.len()==32,rest.len()==0,admissible(h,first,next,c),finite::rank(c+e)==i,
{
    finite::rank_roundtrip(i,64);
    let raw=finite::bytes(i,64);
    exact_pair(h,first,next,raw);
    assert(c+e =~= raw);
}

/// For a revealed challenge, each possible fresh private sample has one index
/// in the finite nonce alphabet, including when the public schedule depends on c.
pub proof fn after_challenge(h:Seq<u8>,next:Next,c:Seq<u8>,i:nat)
    requires c.len()==32, complete(32,next(h,c)), i<finite::space(),
    ensures fill(32,next(h,c),finite::bytes(i,32))==Some((finite::bytes(i,32),Seq::empty())),
        finite::rank(finite::bytes(i,32))==i,
{
    finite::rank_roundtrip(i,32);
    let raw=finite::bytes(i,32);
    assert(raw.take(32) =~= raw);
    assert(raw.skip(32) =~= Seq::empty());
    exact_fill(32,next(h,c),raw);
}

/// Number the complete continuations after this challenge has been revealed.
pub proof fn conditional_forward(h:Seq<u8>,first:First,next:Next,c:Seq<u8>,j:nat)
    requires c.len()==32, admissible(h,first,next,c), j<finite::space(),
    ensures ({
        let e=finite::bytes(j,32);
        let i=finite::rank(c+e);
        &&& i<finite::power(256,64) && finite::rank(e)==j
        &&& pair(h,first,next,finite::bytes(i,64))==Some((c,e,Seq::empty()))
    }),
{
    finite::rank_roundtrip(j,32);
    raw_forward(h,first,next,c,finite::bytes(j,32));
}

pub proof fn conditional_reverse(h:Seq<u8>,first:First,next:Next,i:nat,c:Seq<u8>,e:Seq<u8>,rest:Seq<u8>)
    requires i<finite::power(256,64), pair(h,first,next,finite::bytes(i,64))==Some((c,e,rest)),
    ensures finite::rank(e)<finite::space(), finite::bytes(finite::rank(e),32)==e,
        finite::rank(c+finite::bytes(finite::rank(e),32))==i,
{
    raw_reverse(h,first,next,i,c,e,rest);
    finite::byte_roundtrip(e);
}

/// Two equal, actually returned challenges from different calls witness a
/// collision in the finite challenge tape, including when the application
/// selects which completed calls to compare after seeing their challenges.
pub proof fn observed_challenge_collision(
    tape: Seq<nat>, i: int, j: int, log_i: Seq<Call>, log_j: Seq<Call>,
    tail_i: Seq<u8>, tail_j: Seq<u8>, challenge: Seq<u8>,
)
    requires
        0 <= i < tape.len(), 0 <= j < tape.len(), i != j,
        tape[i] < finite::space(), tape[j] < finite::space(),
        fill(32, log_i, finite::bytes(tape[i],32) + tail_i) == Some((challenge,tail_i)),
        fill(32, log_j, finite::bytes(tape[j],32) + tail_j) == Some((challenge,tail_j)),
    ensures
        finite::repeats(tape),
        2 * finite::space() * finite::wins(finite::space(),Seq::empty(),tape.len())
            <= tape.len() * (tape.len()-1) * finite::power(finite::space(),tape.len()),
{
    let first = finite::bytes(tape[i],32);
    let second = finite::bytes(tape[j],32);
    finite::rank_roundtrip(tape[i],32);
    finite::rank_roundtrip(tape[j],32);
    exact_fill(32,log_i,first + tail_i);
    exact_fill(32,log_j,second + tail_j);
    assert((first + tail_i).take(32) =~= first);
    assert((second + tail_j).take(32) =~= second);
    finite::observed(tape,i,j);
    finite::challenge_bound(tape.len());
}

/// Clamping affects only the second draw. Its five discarded bits index the
/// entire fiber while the first, public draw is left exactly as returned.
pub proof fn mixed_forward(h:Seq<u8>,first:First,next:Next,c:Seq<u8>,scalar:Seq<u8>,bits:u8)
    requires c.len()==32,encoding::clamped(scalar),bits<32,admissible(h,first,next,c),
    ensures ({
        let e=encoding::restore(scalar,bits);
        let i=finite::rank(c+e);
        &&& i<finite::power(256,64)
        &&& pair(h,first,next,finite::bytes(i,64))==Some((c,e,Seq::empty()))
        &&& encoding::clamp_model(e)==scalar && encoding::removed_bits(e)==bits
    }),
{
    encoding::clamped_seed_roundtrip(scalar,bits);
    raw_forward(h,first,next,c,encoding::restore(scalar,bits));
}

pub proof fn mixed_reverse(h:Seq<u8>,first:First,next:Next,i:nat,c:Seq<u8>,e:Seq<u8>,rest:Seq<u8>)
    requires i<finite::power(256,64),pair(h,first,next,finite::bytes(i,64))==Some((c,e,rest)),
    ensures encoding::clamped(encoding::clamp_model(e)),encoding::removed_bits(e)<32,
        finite::rank(c+encoding::restore(encoding::clamp_model(e),encoding::removed_bits(e)))==i,
        c.len()==32,rest.len()==0,admissible(h,first,next,c),
{
    raw_reverse(h,first,next,i,c,e,rest);
    encoding::raw_seed_roundtrip(e);
}

/// A public continuation may refuse every challenge except one. Conditioning
/// jointly on the success of such a policy selects that challenge.
pub open spec fn single(n:i64)->Seq<Call> {
    seq![Call {file_backend:false,returned:n,errno:0}]
}
pub open spec fn select_only(target:Seq<u8>)->Next {
    |h:Seq<u8>,c:Seq<u8>| if c==target { single(32) } else { single(0) }
}
pub proof fn selection_example(h:Seq<u8>,target:Seq<u8>,raw:Seq<u8>)
    requires target.len()==32,raw.len()==64,
    ensures ({
        let first:First=|h:Seq<u8>| single(32);
        let out=pair(h,first,select_only(target),raw);
        &&& (out is Some)==(raw.take(32)==target)
        &&& out is Some ==> out->Some_0.0==target
    }),
{
    let first:First=|h:Seq<u8>| single(32);
    assert(single(32).skip(1) =~= Seq::empty());
    assert(single(0).skip(1) =~= Seq::empty());
    reveal_with_fuel(complete,2);
    exact_pair(h,first,select_only(target),raw);
}

pub proof fn denominators()
    ensures finite::power(256,64)==finite::space()*finite::space(),
        finite::power(256,64)==finite::power(2,512),
        finite::power(256,64)==32*finite::power(2,507),
        finite::space()==32*finite::power(2,251),
{
    assert(finite::power(256,64)==finite::space()*finite::space()) by(compute);
    assert(finite::power(256,64)==finite::power(2,512)) by(compute);
    assert(finite::power(256,64)==32*finite::power(2,507)) by(compute);
    assert(finite::space()==32*finite::power(2,251)) by(compute);
}
}
