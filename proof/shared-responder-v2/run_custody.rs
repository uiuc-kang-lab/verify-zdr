//! One protected dispatcher for registered and public-model external clients.
use confined_boundary::{effects::measured_prelude::owned::Label,server};
use external_continuation::{issue_epoch,IssuedEpoch,IssuedPeer};
use issued_inputs::Adapter as GameAdapter;
use issued_outputs::{RawPort,Replies};
use public_external::{application_lane::Digest,ModelEpoch,ModelPeer,PublicModel};
use std::marker::PhantomData;
use vstd::prelude::*;
use wire_origin::{Answer as GameAnswer,Relay};

// A downstream route would receive the protected relay and pending key material.
// Keep implementations inside this verified crate.
mod sealed {
    use vstd::prelude::*;
    verus! { pub trait Route {} }
}
include!("run_route.rs.in");

verus! {
pub struct Profile<'m,'w,P:server::Primitives,D:Digest> {
    deployment:[[u8;32];4], model:&'m PublicModel<'w,D>, provider:PhantomData<P>,
}
pub enum Prepared<'m,'w,D:Digest> { Standard(IssuedEpoch), WithModel(ModelEpoch<'m,'w,D>) }
pub enum Destination { Registered(Label), PublicModel }
pub enum Peer<'m,'w,D:Digest> { Registered(IssuedPeer), PublicModel(ModelPeer<'m,'w,D>) }

impl<'m,'w,P:server::Primitives,D:Digest> Profile<'m,'w,P,D> {
    pub closed spec fn deployment(&self)->[[u8;32];4] {self.deployment}
    pub closed spec fn model(&self)->PublicModel<'w,D> {*self.model}
    pub fn new(deployment:[[u8;32];4],model:&'m PublicModel<'w,D>)->(s:Self)
        requires model.valid(), ensures s.configured(),s.deployment()==deployment,s.model()==*model,
    {Profile{deployment,model,provider:PhantomData}}
}
impl<'m,'w,P:server::Primitives,D:Digest> sealed::Route for Profile<'m,'w,P,D> {}
impl<'m,'w,P:server::Primitives,D:Digest> ApplicationRoute for Profile<'m,'w,P,D> {
    type Provider=P;
    type Selection=Destination;
    type Epoch=Prepared<'m,'w,D>;
    type Peer=Peer<'m,'w,D>;
    open spec fn configured(&self)->bool {self.model().valid()}
    open spec fn eligible(&self,w:Seq<u8>)->bool {external_continuation::usable_settings::<P>(w)}
    open spec fn issued(e:Self::Epoch)->IssuedEpoch {
        match e {Prepared::Standard(x)=>x,Prepared::WithModel(m)=>m.epoch()}
    }
    open spec fn usable(e:Self::Epoch)->bool {e matches Prepared::WithModel(m) ==> m.selected()}
    open spec fn prepared(&self,e:Self::Epoch)->bool {
        &&& Self::usable(e)
        &&& (e is WithModel)==public_external::profile_matches::<D>(Self::issued(e).offer(),self.deployment(),self.model())
        &&& e matches Prepared::WithModel(m) ==> m.deployment()==self.deployment() && m.model()==self.model()
    }
    proof fn prepared_usable(&self,e:Self::Epoch) {}
    open spec fn allowed(e:Self::Epoch,choice:Destination)->bool {choice is Registered || e is WithModel}
    open spec fn linked(e:Self::Epoch,choice:Destination,m:IssuedMaterial,p:Self::Peer)->bool {
        match (choice,p) {
            (Destination::Registered(label),Peer::Registered(peer))=>peer.valid() && peer.epoch()==Self::issued(e)
                && peer.source()==m && peer.assignment().owner==label && peer.prefix().len()==0,
            (Destination::PublicModel,Peer::PublicModel(peer))=>e matches Prepared::WithModel(profile)
                && peer.valid() && peer.linked() && peer.profile()==profile && peer.source()==m && peer.prefix().len()==0,
            _=>false,
        }
    }
    fn issue<G:RawPort>(&self,r:&mut Backend<G>,ch:[u8;32])->(out:(Option<(usize,GameAnswer)>,Option<Self::Epoch>)) {
        let (reply,epoch)=issue_epoch::<P,G,Inbox>(r,ch);
        let Some(epoch)=epoch else {return (reply,None);};
        let Some((_,GameAnswer::Ready(body)))=&reply else {unreachable!()};
        let e=match public_external::select_profile(epoch,body,&self.deployment,self.model) {
            Ok(m)=>Prepared::WithModel(m),Err(x)=>Prepared::Standard(x),
        };
        (reply,Some(e))
    }
    fn connect(e:Self::Epoch,choice:Destination,f:Flushed)->(p:Option<Self::Peer>) {
        match choice {
            Destination::Registered(label)=>{
                let x=match e {Prepared::Standard(x)=>x,Prepared::WithModel(m)=>m.into_epoch()};
                match IssuedPeer::connect(f,x,label) {Some(p)=>Some(Peer::Registered(p)),None=>None}
            },
            Destination::PublicModel=>match e {
                Prepared::Standard(_)=>None,
                Prepared::WithModel(m)=>match ModelPeer::connect(f,m) {Some(p)=>Some(Peer::PublicModel(p)),None=>None},
            },
        }
    }
}
}
