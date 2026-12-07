use alloc::vec::Vec;
use vstd::prelude::*;
use crate::{attestation_path as path, offer_verifier_queries as source, p384_signature as scalar};

verus! {
pub struct Exchange {
    pub key:Seq<u8>, pub message:Seq<u8>, pub signature:Seq<u8>, pub answer:bool,
}
pub trait Normalizer {
    spec fn identity(point:Seq<u8>)->Seq<u8>;
    fn normalize(&self, point:&[u8])->(key:Vec<u8>)
        ensures key@==Self::identity(point@);
}

// The callback can be stateful. Each return appends just the current request
// and its answer; private verifier state, future replies and the execution log
// are absent from its executable argument list.
pub struct Request {pub key:Seq<u8>, pub message:Seq<u8>, pub signature:Seq<u8>}
pub open spec fn answered(q:Request,answer:bool)->Exchange {
    Exchange{key:q.key,message:q.message,signature:q.signature,answer}
}
pub trait RawOracle {
    spec fn history(&self)->Seq<Exchange>;
    spec fn pending(&self)->Option<Request>;
    spec fn possible(row:Exchange)->bool;

    fn send_check_raw(&mut self,key:&[u8],message:&[u8],signature:&[u8])
        requires old(self).pending() is None, signature.len()==96,
        ensures final(self).history()==old(self).history(),
            final(self).pending()==Some(Request{key:key@,message:message@,signature:signature@});
    fn receive_check_raw(&mut self)->(answer:bool)
        requires old(self).pending() is Some,
        ensures final(self).pending() is None, ({
            let row=answered(old(self).pending()->Some_0,answer);
            &&& final(self).history()==old(self).history().push(row)
            &&& Self::possible(row)
        });
}

pub open spec fn cap(cose:bool)->int {if cose {17} else {16}}
pub open spec fn message_cap(cose:bool)->int {if cose {16297} else {1024}}

pub struct Port<K:Normalizer,O:RawOracle> {
    pub keys:K, pub oracle:O, pub base:Ghost<Seq<Exchange>>,
}

pub open spec fn project<K:Normalizer>(q:source::Query)->Exchange {
    Exchange{key:K::identity(q.check.key),message:q.check.message,signature:q.check.signature,answer:q.answer}
}
pub open spec fn projected<K:Normalizer>(log:Seq<source::Query>)->Seq<Exchange> {
    log.map(|_:int,q:source::Query| project::<K>(q))
}
impl<K:Normalizer,O:RawOracle> Port<K,O> {
    pub fn new(keys:K,oracle:O)->(port:Self)
        requires oracle.pending() is None,
        ensures port.keys==keys,port.oracle==oracle,port.base@==oracle.history(),port.joined(Seq::empty()),
    {
        let base=Ghost(oracle.history());
        proof {assert(base@ + projected::<K>(Seq::empty()) =~= base@);}
        Port{keys,oracle,base}
    }
    pub open spec fn joined(&self,log:Seq<source::Query>)->bool {
        self.oracle.pending() is None && self.oracle.history()==self.base@ + projected::<K>(log)
    }
    pub open spec fn charged(&self)->int {
        self.oracle.history().len() as int-self.base@.len() + if self.oracle.pending() is Some {1int} else {0int}
    }
    pub fn send(&mut self,point:&[u8],raw:&[u8],sig:&[u8],cose:Ghost<bool>)
        requires old(self).oracle.pending() is None,sig.len()==96,
            0<=old(self).charged()<cap(cose@),raw.len()<=message_cap(cose@),
        ensures final(self).base==old(self).base,final(self).oracle.history()==old(self).oracle.history(),
            final(self).charged()==old(self).charged()+1 && final(self).charged()<=cap(cose@),
            final(self).oracle.pending()==Some(Request{key:K::identity(point@),message:raw@,signature:sig@}),
    {
        let key=self.keys.normalize(point);
        self.oracle.send_check_raw(&key,raw,sig);
    }
    // Unconditional online transition. In particular a false answer is
    // returned to the calling branch and incurs one submission.
    pub fn submit(&mut self,point:&[u8],raw:&[u8],sig:&[u8],cose:Ghost<bool>)->(answer:bool)
        requires old(self).oracle.pending() is None,sig.len()==96,
            0<=old(self).charged()<cap(cose@),raw.len()<=message_cap(cose@),
        ensures final(self).base==old(self).base,final(self).oracle.pending() is None, ({
            let row=Exchange{key:K::identity(point@),message:raw@,signature:sig@,answer};
            &&& final(self).oracle.history()==old(self).oracle.history().push(row)
            &&& O::possible(row)
        }),
    {
        self.send(point,raw,sig,cose);
        proof {assert(self.charged()<=cap(cose@));}
        self.oracle.receive_check_raw()
    }
}

// Conditional source equivalence. This sufficient condition applies to allowed public
// answers on scalar-valid signatures. The lower transition also accepts an arbitrary oracle.
pub open spec fn agrees_here<P:path::Primitives,K:Normalizer>(p:&P,point:Seq<u8>,row:Exchange)->bool {
    row.key==K::identity(point) && row.answer==p.signature_valid(point,P::sha384(row.message),row.signature)
}
pub open spec fn aligned<P:path::Primitives,K:Normalizer,O:RawOracle>(p:&P)->bool {
    forall|point:Seq<u8>,message:Seq<u8>,sig:Seq<u8>,answer:bool|
        #[trigger] O::possible(Exchange{key:K::identity(point),message,signature:sig,answer}) &&
            scalar::point_encoding(point) && scalar::valid(sig) ==> agrees_here::<P,K>(p,point,Exchange{key:K::identity(point),message,signature:sig,answer})
}

// The executable guard establishes this transition for *every* returned
// callback, before imposing any cryptographic relation on the answer.
pub open spec fn dispatched<K:Normalizer>(before:Seq<Exchange>,after:Seq<Exchange>,
        point:Seq<u8>,raw:Seq<u8>,sig:Seq<u8>,actual:bool)->bool {
    if scalar::valid(sig) {
        after==before.push(Exchange{key:K::identity(point),message:raw,signature:sig,answer:actual})
    } else {after==before && !actual}
}

// For this reached call only, compare to the original scalar filter and
// native signature verdict. No premise quantifies over another point or reply.
pub proof fn reached_decision<P:path::Primitives,K:Normalizer>(p:&P,before:Seq<Exchange>,after:Seq<Exchange>,
        point:Seq<u8>,raw:Seq<u8>,sig:Seq<u8>,digest:[u8;48],actual:bool)
    requires dispatched::<K>(before,after,point,raw,sig,actual),digest==P::sha384(raw),
    ensures (actual==(scalar::valid(sig) && p.signature_valid(point,digest,sig))) ==
        (!scalar::valid(sig) || agrees_here::<P,K>(p,point,after.last())),
{
    if scalar::valid(sig) {
        assert(after.last()==Exchange{key:K::identity(point),message:raw,signature:sig,answer:actual});
    }
}

pub proof fn append<K:Normalizer>(base:Seq<Exchange>,log:Seq<source::Query>,row:source::Query)
    ensures (base+projected::<K>(log)).push(project::<K>(row))==base+projected::<K>(log.push(row)),
{
    assert(projected::<K>(log).push(project::<K>(row)) =~= projected::<K>(log.push(row)));
    assert((base+projected::<K>(log)).push(project::<K>(row)) =~= base+projected::<K>(log.push(row)));
}
pub proof fn prefix<K:Normalizer,O:RawOracle>(port:&Port<K,O>,log:Seq<source::Query>,i:int)
    requires port.joined(log),0<=i<=log.len(),
    ensures port.oracle.history().take(port.base@.len() as int+i)==port.base@+projected::<K>(log.take(i)),
{
    assert(port.oracle.history().take(port.base@.len() as int+i) =~= port.base@+projected::<K>(log.take(i)));
}
}
