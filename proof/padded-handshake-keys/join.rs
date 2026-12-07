use vstd::prelude::*;
use crate::{client,server,issued,noise_nk as nk,handshake::{Crypto,Endpoint}};
use confined_boundary::composition::Transport;
verus! {
// Algebraic capability of the selected DH and hash implementations on reached secret widths.
pub open spec fn laws<P:nk::Primitives>()->bool {
    &&& forall|a:Seq<u8>,b:Seq<u8>| a.len()==32 && b.len()==32 ==>
        #[trigger] P::dh_model(a,P::public_model(b))==P::dh_model(b,P::public_model(a))
    &&& forall|x:Seq<u8>| #[trigger] P::sha(x).len()==32
}
pub open spec fn extracted<P:nk::Primitives>(a:client::Accepted<nk::Handshake<P>>,second:Seq<u8>)->Seq<u8> {
    let e=a.state().seed();
    nk::mix_key::<P>(nk::mix_key::<P>(nk::protocol_model(),e,a.session().key@),e,second.take(32))
}
pub fn complete<P:nk::Primitives>(a:client::Accepted<nk::Handshake<P>>,s:server::Started<nk::Handshake<P>>,
    first:&[u8],second:&mut[u8;48])->(out:Option<(client::Established<nk::Channel<P>>,issued::Ready<P>)>)
    requires a.valid(),s.valid(),a.state().grounded(),s.state().grounded(),laws::<P>(),
        a.session()==s.session(),a.first()==first@,
    ensures out matches Some((left,right)) ==> {
        let c=left.transport();let r=right.transport();let ck=extracted::<P>(a,final(second)@);
        &&& left.approval()==a.approval() && left.valid() && c.session()==a.session()
        &&& right.request_limit()==s.request_limit() && right.response_limit()==s.response_limit()
        &&& crate::handshake::matching(c,r) && c.transcript()==seq![first@,final(second)@]
        &&& nk::slots(c,ck,true) && nk::slots(r,ck,false)
        &&& c.send_key()==r.receive_key() && c.receive_key()==r.send_key()
        &&& c.send_key().len()==32 && c.receive_key().len()==32
    }
{
    let r=issued::finish(s,first,second)?;
    let c=a.finish(second)?;
    proof {
        a.initial_endpoint();s.initial_endpoint();
        a.state().initial_facts();s.state().initial_facts();
        a.state().final_facts(c.transport());s.state().final_facts(r.transport());
        let se=choose|e:Seq<u8>| nk::server_witness(r.transport(),s.state().first_ck(),s.state().seed(),e);
        let ce=a.state().seed();let sk=s.state().seed();
        assert(P::dh_model(ce,P::public_model(sk))==P::dh_model(sk,P::public_model(ce)));
        assert(P::dh_model(ce,P::public_model(se))==P::dh_model(se,P::public_model(ce)));
        let ck=extracted::<P>(a,second@);
        assert(nk::slots(c.transport(),ck,true));
        assert(nk::slots(r.transport(),ck,false));
        assert(c.transport().send_key().len()==32 && c.transport().receive_key().len()==32);
        c.endpoint_binding();
        assert(crate::handshake::matching(c.transport(),r.transport()));
    }
    Some((c,r))
}
pub open spec fn reached<P:nk::Primitives>(a:nk::Channel<P>,b:nk::Channel<P>,e:Seq<u8>)->bool {
    let ck=nk::mix_key::<P>(nk::mix_key::<P>(nk::protocol_model(),e,a.session().key@),e,a.transcript()[1].take(32));
    e.len()==32 && a.transcript()[0].take(32)==P::public_model(e) && nk::slots(a,ck,true) && nk::slots(b,ck,false)
}
// Hand the exact encoded offer and both flights between their actual endpoint methods.
pub fn exchange<P:nk::Primitives,C:client::Primitives<Handshake=nk::Handshake<P>>,
    S:server::Primitives<Handshake=nk::Handshake<P>>>(client:&mut C,server:&mut S,
    expected:crate::policy::Policy,nonce:&[u8;32],deployment:&[[u8;32];4],q:u32,r:u32)
    ->(out:Option<(client::Established<nk::Channel<P>>,issued::Ready<P>)>)
    requires laws::<P>(),*expected.deployment==*deployment,
        forall|x:Seq<u8>| #[trigger] C::digest(x)==S::digest(x),
    ensures out matches Some((left,right)) ==> {
        let a=left.transport();let b=right.transport();
        &&& left.valid() && right.request_limit()==q && right.response_limit()==r
        &&& left.approval().max_request==q && left.approval().max_response==r
        &&& crate::handshake::matching(a,b) && a.send_key()==b.receive_key() && a.receive_key()==b.send_key()
        &&& a.send_key().len()==32 && a.receive_key().len()==32
        &&& exists|e:Seq<u8>| #[trigger] reached(a,b,e)
    }
{
    let started=server::start(server,nonce,deployment,q,r)?;
    let mut bytes=vec![0u8;started.offer_length()];
    if !started.encode(&mut bytes){return None;}
    let mut first=[0u8;48];let mut second=[0u8;48];
    let a=client::approve(client,expected,nonce,&bytes,&mut first)?;
    proof {
        server::offered_binding::<S>(started,nonce,deployment,q,r,bytes@);
        client::accepted_binding::<C>(expected,bytes@,nonce,a,first@);
        assert(a.session().key==started.session().key);
        assert(a.session()==started.session());
        started.offer_caps(bytes@);
        a.initial_endpoint();a.state().initial_facts();
    }
    let (left,right)=complete(a,started,&first,&mut second)?;
    proof {
        let e=a.state().seed();
        let ck=extracted::<P>(a,second@);
        assert(left.transport().session()==a.session());
        assert(nk::slots(left.transport(),ck,true));
        assert(reached(left.transport(),right.transport(),e));
    }
    Some((left,right))
}

}
