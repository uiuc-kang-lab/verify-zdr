use core::marker::PhantomData;
use alloc::vec::Vec;
use vstd::prelude::*;
use crate::{application::{self,Source},composition::Transport,coverage::Row,effects::{Hash,measured_prelude::{Run,Epoch,respond_observed},Io},
    handshake::Crypto,issuer::{Issuer,Issuance,Return,epochs},nitro_client::{Authority,Initiator},noise_nk::{self as nk,Secret},
    provider::Provider,server::Primitives,setup};

verus! {

// The restricted issuer is supplied by Provider. This backend provides only
// the two original checked Noise operations and cannot issue a document.
pub struct Noise<P:nk::Primitives,D:Hash>{ engine:Option<P>, marker:PhantomData<D> }
impl<P:nk::Primitives,D:Hash> Noise<P,D>{
    pub fn new(engine:P)->Self{Self{engine:Some(engine),marker:PhantomData}}
}
impl<P:nk::Primitives,D:Hash> Primitives for Noise<P,D>{
    type Private=P::Secret;
    type Handshake=nk::Handshake<P>;
    open spec fn keypair(k:P::Secret,key:[u8;32])->bool{key@==P::public_model(k.view())}
    open spec fn digest(bytes:Seq<u8>)->[u8;32]{D::digest(bytes)}
    open spec fn issued(_doc:Seq<u8>,_binding:[u8;32])->bool{false}
    fn generate(&mut self)->Option<(P::Secret,[u8;32])>{
        match self.engine.as_mut(){Some(p)=>nk::generate_keypair(p),None=>None}
    }
    fn sha256(bytes:&[u8])->[u8;32]{D::sha256(bytes)}
    fn build_responder(&mut self,k:P::Secret,key:&[u8;32],binding:&[u8;32])->Option<nk::Handshake<P>>{
        let p=match self.engine.take(){Some(p)=>p,None=>return None};
        let h=nk::Handshake::responder(p,k,binding);
        proof{assert(h.session().key =~= *key);}
        Some(h)
    }
    fn evidence(&mut self,_binding:&[u8;32])->Option<Vec<u8>>{None}
}
pub fn respond<W:Io,P:nk::Primitives,D:Hash,J:Issuer,A:Authority,N:Initiator>(
    e:Epoch<Provider<Noise<P,D>,J,A,N>>,io:&mut W)->(out:Run<nk::Channel<P>>)
    requires e.source().returned@ is None,e.source().pending is None,
    ensures out.joined::<J,A>(),out.cap().slot==e.source().configuration.context,
        out.live() is Some ==> exists|k:P::Secret| #[trigger] Noise::<P,D>::keypair(k,out.live().unwrap().session().key),
{respond_observed(e,io)}

// The actual Channel implements its two directions using its retained keys.
// A caller must still establish that this protected run completed.
pub proof fn authorized_channel<P:nk::Primitives,D:Hash,J:Issuer,A:Authority,N:Initiator>(
    prior:Seq<Issuance>,earlier:Seq<Return>,x:Row,run:Run<nk::Channel<P>>,cipher:Seq<u8>,plain:Seq<u8>)
    requires crate::coverage::admissible::<J,A,N>(prior,x),run.joined::<J,A>(),run.live() is Some,
        x.returned==application::append(earlier,run.cap()),x.at_test==run.cap().after,
        x.test.approval is Some,!setup::in_archive(epochs(prior),x.test.nonce),!setup::exception::<A,N>(x.test),
        forall|j:int| 0<=j<earlier.len() ==> (#[trigger]earlier[j]).issue.offered.claim.key@!=x.test.approval.unwrap().0.key@,
        exists|k:P::Secret| #[trigger] Noise::<P,D>::keypair(k,run.live().unwrap().session().key),
    ensures ({
        let t=run.live().unwrap();let a=x.test.approval.unwrap().0;let r=run.cap().ret.unwrap();
        &&& run.cap().ret is Some && crate::coverage::bound::<J,A>(r,x.test)
        &&& t.session().key@==a.key@ && t.session().binding==r.issue.offered.claim.binding
        &&& exists|k:P::Secret| #[trigger] P::public_model(k.view())==a.key@
        &&& (t.outgoing(cipher,plain) <==> cipher==P::seal_model(t.send_key(),0,Seq::empty(),plain))
        &&& t.incoming(cipher)==P::open_model(t.receive_key(),0,Seq::empty(),cipher)
    }),
{
    let s=application::exclusive::<J,A,N,nk::Channel<P>>(prior,earlier,x,run);
    let t=run.live().unwrap();assert(s is LocalRetained);
    let k=choose|k:P::Secret| #[trigger] Noise::<P,D>::keypair(k,t.session().key);
    assert(P::public_model(k.view())==x.test.approval.unwrap().0.key@);
    t.packet_operations(cipher,plain);
}
}
