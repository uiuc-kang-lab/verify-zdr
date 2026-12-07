use vstd::prelude::*;
use confined_boundary::{composition::Handler,effects::{Hash,Io},header::Monitor,nitro_client::Initiator,
    noise_nk::Primitives,stream::Raw};
use crate::{adjacent,bank_view::Common,capture as c,driver::Driver,events,from_original,
    joint::{self as j,Address},journal::{self,Journal,Wire},tape};
verus! {
// The grader uses the receiving environment's actual reply at the indicated
// generation. Host scheduling is still restricted to the public projection.
pub proof fn trial<V,P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor,D:Hash>(
    z:Seq<V>,j:Journal<P,N,H,I,S,M,D>,o:Common<V>)
    requires j.valid(),({let b=j.source().ledger();!(b.failure() matches Some(c::Failure::Finish(_))) || tape::vote(b.history(),b.target(),b.status())}),({
        let b=j.source().ledger();let y=adjacent::endpoint(z,b);let tr=y.trial(o);
        &&& tape::choices(tr.env,tr.host,b.initial(),Seq::empty(),b.moves())
        &&& (o.test)(z,b.history())==tape::vote(b.history(),b.target(),b.status())
    }),
    ensures ({
        let b=j.source().ledger();let y=adjacent::endpoint(z,b);
        &&& y.history(o)==events::rounds(j.trace())
        &&& y.vote(o)==if events::observed(j.trace(),b.target(),b.status()){1nat}else{0nat}
    }),
{
    let b=j.source().ledger();let y=adjacent::endpoint(z,b);let tr=y.trial(o);
    tape::replay(tr.env,tr.host,b.initial(),Seq::empty(),b.moves(),Seq::empty());
    assert(Seq::empty()+b.history() =~= b.history());
    assert(tape::events(b.moves())+Seq::empty() =~= tape::events(b.moves()));
    events::status(j.trace(),b.target(),b.status());
}
pub proof fn stoppable<V,P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor,D:Hash>(
    z:Seq<V>,j:Journal<P,N,H,I,S,M,D>,env:spec_fn(Seq<V>,j::History<crate::dispatch::Public>)->Option<((),Seq<u8>)>,
    host:spec_fn(Seq<V>,j::HostHistory<crate::dispatch::Public>,Seq<u8>)->crate::dispatch::Action)
    requires j.valid(),({let b=j.source().ledger();!(b.failure() matches Some(c::Failure::Finish(_))) || tape::vote(b.history(),b.target(),b.status())}),({
        let b=j.source().ledger();let o=Common{env,host,test:|z:Seq<V>,h|tape::vote(h,b.target(),b.status())};
        let tr=adjacent::endpoint(z,b).trial(o);
        tape::choices(tr.env,tr.host,b.initial(),Seq::empty(),b.moves())
    }),
    ensures ({
        let b=j.source().ledger();let o=Common{env,host,test:|z:Seq<V>,h|tape::vote(h,b.target(),b.status())};
        &&& adjacent::endpoint(z,b).vote(o)==if events::observed(j.trace(),b.target(),b.status()){1nat}else{0nat}
    }),
{
    let b=j.source().ledger();let o=Common{env,host,test:|z:Seq<V>,h|tape::vote(h,b.target(),b.status())};
    trial(z,j,o);
}
// An incomplete finish may hide later effects. A previously delivered matching
// status remains true under every unseen extension to the actual joint history.
pub proof fn persistent(h:j::History<crate::dispatch::Public>,later:j::History<crate::dispatch::Public>,at:Address,status:u8)
    requires tape::vote(h,at,status),
    ensures tape::vote(h+later,at,status),
    decreases later.len(),
{
    if later.len()==0{assert(h+later =~= h);}
    else{
        persistent(h,later.drop_last(),at,status);
        assert((h+later).drop_last() =~= h+later.drop_last());
    }
}
// The original observer starts its request header after 88 earlier trusted-client
// bytes on this same stream. Later ciphertext and receipt bytes do not change
// this checkpoint's early reading provided the checkpoint keeps its real offset.
pub proof fn original_cut(pre:Seq<u8>,returned:Seq<u8>,later:Seq<u8>,k:int)
    requires pre.len()==88,pre.len()+returned.len()<=usize::MAX,0<=k<=4,
    ensures from_original::at_cut(pre+returned+later,Some((pre.len()+returned.len()) as usize),k).early==
        from_original::latch(returned,k),
{
    let w=pre+returned+later;
    assert(w.subrange(88,88+returned.len() as int) =~= returned);
}
// Compute the existing observer's exact latch on previously returned writes
// to this address. No later install or eventual completion is an input.
pub fn latch(rows:&[journal::Row],at:Address,k:usize)->(r:Option<alloc::vec::Vec<u8>>)
    requires k<=4,
    ensures match r{Some(v)=>from_original::latch(journal::bytes(journal::view(rows@),at),k as int)==Some(v@),
        None=>from_original::latch(journal::bytes(journal::view(rows@),at),k as int).is_none()},
{
    let mut got=alloc::vec::Vec::new();let mut i=0usize;
    while i<rows.len()
        invariant i<=rows.len(),got@==journal::bytes(journal::view(rows@.take(i as int)),at),
        decreases rows.len()-i,
    {
        let row=&rows[i];
        let ghost oldword=got@;
        if row.address.0==at.0 && row.address.1==at.1{
            let mut n=0usize;
            while n<row.bytes.len()
                invariant n<=row.bytes.len(),got@==oldword+row.bytes@.take(n as int),
                decreases row.bytes.len()-n,
            {
                got.push(row.bytes[n]);
                assert((oldword+row.bytes@.take(n as int)).push(row.bytes@[n as int]) =~= oldword+row.bytes@.take(n+1));
                n+=1;
            }
            assert(row.bytes@.take(n as int) =~= row.bytes@);
        }
        proof{
            let a=journal::view(rows@.take(i as int));let b=journal::view(rows@.take(i+1));
            assert(b.drop_last() =~= a);assert(b.last()==journal::public(rows@[i as int]));
        }
        i+=1;
    }
    assert(rows@.take(i as int) =~= rows@);
    if got.len()<k{None}else{got.truncate(k);Some(got)}
}
pub open spec fn returned(rows:Seq<journal::Row>,at:Address)->bool{
    exists|i:int|0<=i<rows.len() && (#[trigger] rows[i]).address==at
}
pub open spec fn reached(rows:Seq<journal::Row>,p:Seq<(Address,crate::sensor::Notice)>,at:Address,id:usize)->bool{
    returned(rows,at) || crate::sensor::pending(p,at,id).is_some()
}
// The two read-only inputs must belong to the same registered socket, incarnation
// and cut. With an empty callback log this is the return-only observation.
pub fn nominated(rows:&[journal::Row],port:&[(Address,crate::sensor::Notice)],at:Address,id:usize,k:usize)
    ->(r:Option<alloc::vec::Vec<u8>>)
    requires k<=4,
    ensures ({
        let decision=if reached(rows@,port@,at,id){from_original::latch(journal::bytes(journal::view(rows@),at),k as int)}else{None};
        match r{Some(v)=>decision==Some(v@),None=>decision.is_none()}
    }),
{
    if crate::sensor::issued(port,at,id).is_some(){return latch(rows,at,k);}
    let mut i=0usize;
    while i<rows.len()
        invariant k<=4,crate::sensor::pending(port@,at,id).is_none(),i<=rows.len(),forall|j:int|0<=j<i ==> (#[trigger] rows@[j]).address!=at,
        decreases rows.len()-i,
    {
        if rows[i].address.0==at.0 && rows[i].address.1==at.1{
            assert(returned(rows@,at)) by {assert(rows@[i as int].address==at);}
            return latch(rows,at,k);
        }
        i+=1;
    }
    None
}
pub proof fn original_reading(pre:Seq<u8>,rows:Seq<journal::Row>,port:Seq<(Address,crate::sensor::Notice)>,
    at:Address,id:usize,later:Seq<u8>,k:int)
    requires pre.len()==88, pre.len()+journal::bytes(journal::view(rows),at).len()<=usize::MAX,0<=k<=4,
    ensures ({
        let w=journal::bytes(journal::view(rows),at);
        let seen=reached(rows,port,at,id);let end=if seen{Some((pre.len()+w.len()) as usize)}else{None};
        from_original::at_cut(pre+w+later,end,k).early==if seen{from_original::latch(w,k)}else{None}
    }),
{original_cut(pre,journal::bytes(journal::view(rows),at),later,k);}

}
