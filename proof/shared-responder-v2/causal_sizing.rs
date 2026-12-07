//! A response-size choice made outside the private application. The policy's
//! input must already be public in the experiment that uses the decision.
use vstd::prelude::*;

verus! {
pub trait PublicSizing {
    type Past;
    spec fn past(&self) -> Self::Past;
    spec fn rule() -> spec_fn(Self::Past,usize) -> Option<u32>;
    fn choose(&self, socket: usize) -> (out: Option<u32>)
        ensures out == Self::rule()(self.past(),socket);
}

pub struct Decision { socket: usize, body: Option<u32> }

impl Decision {
    pub closed spec fn socket(&self) -> usize { self.socket }
    pub closed spec fn body(&self) -> Option<u32> { self.body }
    pub fn address(&self) -> (out:usize) ensures out == self.socket() { self.socket }
    pub fn selected(&self) -> (out:Option<u32>) ensures out == self.body() { self.body }
}

pub fn decide<D:PublicSizing>(policy:&D, socket:usize) -> (out:Decision)
    ensures out.socket()==socket, out.body()==D::rule()(policy.past(),socket),
{
    Decision { socket, body:policy.choose(socket) }
}
}
