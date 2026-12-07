//! Symbolic observer closure for the exact public/encrypted emission abstraction.
//! This is an ideal-cryptography theorem, not a computational proof of Noise.
//! The concrete primitive-to-symbolic refinement is an explicit named premise.
use vstd::prelude::*;
use alloc::boxed::Box;

verus! {
/// Private atoms name request data/intermediates; private key names distinguish
/// sessions/directions. Public bytes include the explicitly permitted leakage.
pub enum Term {
    Public(Seq<u8>),
    Private(nat),
    Key(nat),
    Pair(Box<Term>,Box<Term>),
    Cipher(nat,Box<Term>),
    Hash(Box<Term>),
}

/// A term contains no observable protected atom or protected key. A ciphertext
/// under a protected key may carry arbitrary private data; an unprotected-key
/// ciphertext must have a safe payload. Hashes preserve safety conservatively.
pub open spec fn safe(term:Term,protected:Set<nat>)->bool
    decreases term,
{
    match term {
        Term::Public(_)=>true,
        Term::Private(_)=>false,
        Term::Key(k)=>!protected.contains(k),
        Term::Pair(a,b)=>safe(*a,protected)&&safe(*b,protected),
        Term::Cipher(k,p)=>protected.contains(k)||safe(*p,protected),
        Term::Hash(p)=>safe(*p,protected),
    }
}

pub enum Rule {
    Observe(nat),
    Public(Seq<u8>),
    AttackerKey(nat),
    Pair(nat,nat),
    First(nat),
    Second(nat),
    Encrypt(nat,nat),
    Decrypt(nat,nat),
    Hash(nat),
}

pub closed spec fn justified(rule:Rule,result:Term,observed:Seq<Term>,known:Seq<Term>,protected:Set<nat>)->bool {
    match rule {
        Rule::Observe(i)=>i<observed.len()&&result==observed[i as int],
        Rule::Public(bytes)=>result==Term::Public(bytes),
        Rule::AttackerKey(k)=>!protected.contains(k)&&result==Term::Key(k),
        Rule::Pair(i,j)=>i<known.len()&&j<known.len()
            &&result==Term::Pair(Box::new(known[i as int]),Box::new(known[j as int])),
        Rule::First(i)=>i<known.len()&&match known[i as int] { Term::Pair(a,_)=>result==*a,_=>false },
        Rule::Second(i)=>i<known.len()&&match known[i as int] { Term::Pair(_,b)=>result==*b,_=>false },
        Rule::Encrypt(i,j)=>i<known.len()&&j<known.len()&&match known[i as int] {
            Term::Key(k)=>result==Term::Cipher(k,Box::new(known[j as int])),_=>false },
        Rule::Decrypt(i,j)=>i<known.len()&&j<known.len()&&match (known[i as int],known[j as int]) {
            (Term::Cipher(k,p),Term::Key(k2))=>k==k2&&result==*p,_=>false },
        Rule::Hash(i)=>i<known.len()&&result==Term::Hash(Box::new(known[i as int])),
    }
}

pub open spec fn all_safe(terms:Seq<Term>,protected:Set<nat>)->bool {
    forall|i:int| 0<=i<terms.len() ==> #[trigger] safe(terms[i],protected)
}

/// The adversary may copy/replay, concatenate/split, hash, choose arbitrary
/// public values and its own keys, and encrypt/decrypt using any known key.
pub proof fn deduction_preserves_confidentiality(rule:Rule,result:Term,observed:Seq<Term>,known:Seq<Term>,protected:Set<nat>)
    requires all_safe(observed,protected),all_safe(known,protected),
        justified(rule,result,observed,known,protected),
    ensures safe(result,protected),
{
    reveal(justified);
    match rule {
        Rule::Observe(i)=>{ assert(safe(observed[i as int],protected)); },
        Rule::Public(_)=>{},
        Rule::AttackerKey(_)=>{},
        Rule::Pair(i,j)=>{ assert(safe(known[i as int],protected));assert(safe(known[j as int],protected)); },
        Rule::First(i)=>{ assert(safe(known[i as int],protected)); },
        Rule::Second(i)=>{ assert(safe(known[i as int],protected)); },
        Rule::Encrypt(i,j)=>{ assert(safe(known[j as int],protected)); },
        Rule::Decrypt(i,j)=>{
            assert(safe(known[i as int],protected));
            assert(safe(known[j as int],protected));
        },
        Rule::Hash(i)=>{ assert(safe(known[i as int],protected)); },
    }
}

proof fn derivation_prefix_safe(observed:Seq<Term>,known:Seq<Term>,rules:Seq<Rule>,protected:Set<nat>,count:int)
    requires all_safe(observed,protected),known.len()==rules.len(),0<=count<=known.len(),
        forall|i:int| 0<=i<known.len() ==> #[trigger] justified(rules[i],known[i],observed,known.take(i),protected),
    ensures all_safe(known.take(count),protected),
    decreases count,
{
    if count>0 {
        derivation_prefix_safe(observed,known,rules,protected,count-1);
        assert(justified(rules[count-1],known[count-1],observed,known.take(count-1),protected));
        deduction_preserves_confidentiality(rules[count-1],known[count-1],observed,known.take(count-1),protected);
        assert forall|i:int| 0<=i<count implies safe(known.take(count)[i],protected) by {
            if i<count-1 { assert(safe(known.take(count-1)[i],protected)); }
        }
    }
}

/// Arbitrarily long finite adversary derivations cannot recover a private atom
/// or a protected session key from permitted observations. No bound on the
/// number of attacker computation steps is used in this symbolic theorem.
pub proof fn observer_cannot_recover_private(observed:Seq<Term>,known:Seq<Term>,rules:Seq<Rule>,protected:Set<nat>)
    requires all_safe(observed,protected),known.len()==rules.len(),
        forall|i:int| 0<=i<known.len() ==> #[trigger] justified(rules[i],known[i],observed,known.take(i),protected),
    ensures all_safe(known,protected),
        forall|i:int| 0<=i<known.len() ==> !(#[trigger] known[i] is Private),
        forall|i:int| 0<=i<known.len() ==> match #[trigger] known[i] { Term::Key(k)=>!protected.contains(k),_=>true },
{
    derivation_prefix_safe(observed,known,rules,protected,known.len() as int);
    assert(known.take(known.len() as int)==known);
    assert forall|i:int| 0<=i<known.len() implies !(#[trigger] known[i] is Private) by {
        assert(safe(known[i],protected));
    }
    assert forall|i:int| 0<=i<known.len() implies match #[trigger] known[i] { Term::Key(k)=>!protected.contains(k),_=>true } by {
        assert(safe(known[i],protected));
    }
}
/// Concrete-to-ideal boundary: a protected transport operation is represented
/// by an opaque ciphertext of its exact plaintext. Public origins are proved
/// by effects::{connect,serve,request}; `permitted` alone is not an information-
/// flow classifier for arbitrary caller-created Public descriptors.
pub open spec fn ideal_emission<T:crate::composition::Transport>(event:crate::effects::Emission<T>,
    key:spec_fn(T)->nat,label:spec_fn(Seq<u8>)->nat)->Term {
    match event {
        crate::effects::Emission::Public{kind,bytes}=>Term::Public(bytes),
        crate::effects::Emission::Encrypted{before,ciphertext,plaintext}=>
            Term::Cipher(key(before),Box::new(Term::Private(label(plaintext)))),
    }
}
pub open spec fn ideal_trace<T:crate::composition::Transport>(events:Seq<crate::effects::Emission<T>>,
    key:spec_fn(T)->nat,label:spec_fn(Seq<u8>)->nat)->Seq<Term> {
    events.map(|i:int,event:crate::effects::Emission<T>|ideal_emission(event,key,label))
}
pub open spec fn keys_protected<T:crate::composition::Transport>(events:Seq<crate::effects::Emission<T>>,
    key:spec_fn(T)->nat,protected:Set<nat>)->bool {
    forall|i:int| 0<=i<events.len() ==> match #[trigger] events[i] {
        crate::effects::Emission::Encrypted{before,ciphertext,plaintext}=>protected.contains(key(before)),
        _=>true,
    }
}

/// The exact actual emission descriptors produced by checked I/O admit no
/// private-atom/key deduction under the stated ideal-channel interpretation.
/// Giving the observer complete packets overapproximates failed/partial writes:
/// effects::trace_of proves the actual byte suffix is a prefix of these frames.
pub proof fn checked_trace_confidentiality<T:crate::composition::Transport>(
    before:Seq<u8>,after:Seq<u8>,events:Seq<crate::effects::Emission<T>>,
    key:spec_fn(T)->nat,label:spec_fn(Seq<u8>)->nat,protected:Set<nat>,known:Seq<Term>,rules:Seq<Rule>)
    requires crate::effects::permitted_trace(events),crate::effects::trace_of(before,after,events),
        keys_protected(events,key,protected),known.len()==rules.len(),
        forall|i:int| 0<=i<known.len() ==> #[trigger] justified(rules[i],known[i],ideal_trace(events,key,label),known.take(i),protected),
    ensures all_safe(known,protected),
        forall|i:int| 0<=i<known.len() ==> !(#[trigger] known[i] is Private),
        forall|i:int| 0<=i<known.len() ==> match #[trigger] known[i] { Term::Key(k)=>!protected.contains(k),_=>true },
{
    let observed=ideal_trace(events,key,label);
    assert forall|i:int| 0<=i<observed.len() implies safe(observed[i],protected) by {
        assert(keys_protected(events,key,protected));
        assert(events[i].permitted());
        match events[i] {
            crate::effects::Emission::Encrypted{before,ciphertext,plaintext}=>{
                assert(protected.contains(key(before)));
                assert(before.outgoing(ciphertext,plaintext));
            },
            _=>{},
        }
    }
    observer_cannot_recover_private(observed,known,rules,protected);
}

}
