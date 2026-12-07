//! Connect the game to the enrolled offer, the approval's carried signing log and both Noise writes.
use vstd::prelude::*;
use confined_boundary::{server,client,policy,nitro_client::{Authority,Initiator,Attested},
    receipt_gate::Epoch,signed_origin::{self,Signing}};
use crate::{noise,odh_traffic as o,key_law as law,key_law::tickets as bank,probability::Population,
    experiment::Point,second_mix as mix};
verus! {
pub struct Ledger {pub keys:Set<law::Bytes>,pub log:Seq<Signing>,pub epochs:Seq<Epoch>}
pub proof fn signed<R:server::Primitives,A:Authority,N:Initiator>(x:law::Start<Ledger>,key:Point,
    started:server::Started<R::Handshake>,expected:policy::Policy,nonce:&[u8;32],request:u32,response:u32,
    encoded:law::Bytes,result:client::Accepted<N::Handshake>,packet:law::Bytes)
    requires server::bound::<R>(started,nonce,expected.deployment,request,response),started.encoded(encoded),
        client::accepted::<Attested<A,N>>(expected,encoded,nonce,result,packet),
        started.session().key==key,(x.issue)(key).1==Some(encoded),
        (x.caller.binding)(key)==o::binding::<Attested<A,N>>(*nonce,*expected.deployment)(key),
    ensures ({
        let ledger=(x.issue)(key).0;let evidence=encoded.subrange(176,encoded.len() as int);
        &&& result.session().key==key
        &&& (x.caller.binding)(key)==result.session().binding@
        &&& R::issued(evidence,started.session().binding)
        &&& signed_origin::provenance::<A,N>(evidence,result.approval(),ledger.keys,ledger.log,ledger.epochs)
    }),
{
    let l=(x.issue)(key).0;
    server::offered_binding::<R>(started,nonce,expected.deployment,request,response,encoded);
    o::approved::<Attested<A,N>>(expected,encoded,*nonce,result,packet);
    signed_origin::accepted_report::<A,N>(expected,encoded,nonce,result,packet,l.keys,l.log,l.epochs);
    assert(started.session().key@ =~= result.session().key@);
}
pub proof fn writes<P:noise::Primitives,S>(p:Population,l:law::Plans<S>,r:nat,a:law::Bytes,e:law::Bytes,
    msg1:law::Bytes,ck1:law::Bytes,h1:law::Bytes,msg2:law::Bytes,ck2:law::Bytes,h2:law::Bytes)
    requires ({
        let(i,u,_,_,_)=bank::unpack(p,r);let x=l(i).caller;let setup=p.setup(u);let n=setup.public().names;let g=p.group;
        &&& p.h==mix::mac::<P>()
        &&& P::public_model(a)==n.0@ && P::public_model(e)==(g.public)(x.ephemeral)@
        &&& P::dh_model(a,n.1@)==Some((g.encode)(g.shared(setup.keys)))
        &&& P::dh_model(e,n.0@)==Some((g.encode)((g.dh)(x.ephemeral,n.0)))
        &&& noise::write_relation::<P>(noise::protocol_model(),o::initial::<P>(x,n),a,n.1@,msg1,ck1,h1)
        &&& noise::write_relation::<P>(ck1,h1,e,n.0@,msg2,ck2,h2)
    }),
    ensures ({
        let(i,u,_,_,_)=bank::unpack(p,r);let n=p.setup(u).public().names;
        let out=bank::run::<P,S>(p,l,r,true);
        &&& out==law::deliver(l(i),n,msg1,msg2,ck2)
        &&& out.key.is_some() ==> out.key==Some(ck2)
    }),
{
    let(i,u,_,_,_)=bank::unpack(p,r);
    o::reached::<P>(p,u,l(i).caller,a,e,msg1,ck1,h1,msg2,ck2,h2);
}
}
