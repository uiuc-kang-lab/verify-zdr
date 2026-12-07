//! Measured service's keypair and build_responder operations for the staged interface.
use crate::{handshake::Crypto,noise_nk::{self,Primitives,Secret,Handshake}};
use vstd::prelude::*;
verus! {
pub struct Provider<P:Primitives>{primitives:Option<P>}
impl<P:Primitives> Provider<P>{
    pub fn generate(&mut self)->(result:Option<(P::Secret,[u8;32])>)
        ensures result matches Some((s,key)) ==> s.view().len()==32 && key@==P::public_model(s.view()),
    {noise_nk::generate_keypair(self.primitives.as_mut()?)}
    pub fn build_responder(&mut self,private:P::Secret,key:&[u8;32],binding:&[u8;32])->(state:Option<Handshake<P>>)
        requires private.view().len()==32,key@==P::public_model(private.view()),
        ensures state matches Some(s) ==> s.grounded() && s.session().key@==key@ && s.session().binding==*binding,
    {let h=Some(noise_nk::Handshake::responder(self.primitives.take()?, private, binding));
     proof {assert(h.unwrap().session().key@ =~= key@);}
     h}
}
}
