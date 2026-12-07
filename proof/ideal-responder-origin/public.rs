// Public ideal values may be used to compute any target name. They cannot be
// converted into the concrete affine T required by admit_external.
use alloc::vec::Vec;
use vstd::prelude::*;
use crate::{effects::Io,composition::Handler,issuer::Issuer,nitro_client::{Authority,Initiator},
            noise_nk::Primitives,transparent_driver::{End,Policy},responder_book::{self as book,Cap,Factory,Port}};

verus! {
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Operation{Start,Connect,Submit,Complete,StopDispose}
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Command{Public(Operation),Ask{address:usize,owner:usize},Relay{slot:usize,owner:usize}}
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Effect{Public(Operation),NoFactoryReturn,NoEndpoint,Allocated(usize),Entered(End)}

pub open spec fn empty_effect(c:Command)->Effect {
    match c{Command::Public(v)=>Effect::Public(v),Command::Ask{..}=>Effect::NoFactoryReturn,
        Command::Relay{..}=>Effect::NoEndpoint}
}
pub open spec fn empty_word(c:Seq<Command>)->Seq<Effect> {c.map(|_:int,k:Command|empty_effect(k))}
pub open spec fn unmaterialized(e:Seq<Effect>)->bool{
    forall|i:int| 0<=i<e.len() ==> !(#[trigger] e[i] is Allocated) && !(e[i] is Entered)
}

// Public marks describe an ordinary call to F, whose public and private outcomes
// remain with the original functionality. Any attempt to use a resulting byte
// string as a factory/port name is represented separately by Ask or Relay.
pub fn act<P:Primitives,J:Issuer,A:Authority,N:Initiator,I:Io,H:Handler,F:Factory<Cap<P,J,A,N,I,H>>,W:Policy>(
    p:&mut Port<Cap<P,J,A,N,I,H>,F>,c:Command,w:&mut W)->(out:Effect)
    requires old(p).state().valid(),
    ensures final(p).state().valid(),
        final(p).state().admissions()==old(p).state().admissions(),
        final(p).state().size()==old(p).state().size()+if out is Allocated {1nat}else{0nat},
        final(p).state().log().len()==old(p).state().log().len()+if out is Entered {1nat}else{0nat},
        book::empty(old(p).state()) ==> book::empty(final(p).state()) && out==empty_effect(c)
            && final(w).calls()==old(w).calls(),
        out matches Effect::Entered(end) ==> final(p).state().log().len()==old(p).state().log().len()+1
            && final(p).state().log().last().end==end,
        out matches Effect::Allocated(slot) ==> old(p).state().grants().is_some() && slot==old(p).state().size()
            && final(p).state().dir(slot as int).1 is Factory,
{
    match c{
        Command::Public(op)=>Effect::Public(op),
        Command::Ask{address,owner}=>match p.request(address,owner){None=>Effect::NoFactoryReturn,Some(s)=>Effect::Allocated(s)},
        Command::Relay{slot,owner}=>match p.relay(slot,owner,w){None=>Effect::NoEndpoint,Some(e)=>Effect::Entered(e)},
    }
}

pub fn public_batch<P:Primitives,J:Issuer,A:Authority,N:Initiator,I:Io,H:Handler,F:Factory<Cap<P,J,A,N,I,H>>,W:Policy>(
    p:&mut Port<Cap<P,J,A,N,I,H>,F>,cs:&[Command],w:&mut W)->(out:Vec<Effect>)
    requires book::empty(old(p).state()),
    ensures book::empty(final(p).state()),out@==empty_word(cs@),unmaterialized(out@),final(w).calls()==old(w).calls(),
{
    let mut i=0;let mut out=Vec::new();
    while i<cs.len()
        invariant i<=cs.len(),out@.len()==i,book::empty(p.state()),w.calls()==old(w).calls(),
            forall|j:int| 0<=j<i ==> #[trigger] out@[j]==empty_effect(cs@[j]),
        decreases cs.len()-i,
    {
        let e=act(p,cs[i],w);out.push(e);i+=1;
    }
    proof {assert(out@ =~= empty_word(cs@));}
    out
}

pub open spec fn counts(out:Seq<Effect>)->(nat,nat)
    decreases out.len(),
{
    if out.len()==0{(0,0)}else{
        let previous=counts(out.drop_last());
        (previous.0+if out.last() is Allocated{1nat}else{0nat},
         previous.1+if out.last() is Entered{1nat}else{0nat})
    }
}
// This runs the true setup at every step. A finite observed prefix of any
// adaptive controller can be supplied as the commands up to its stopping cut.
pub fn replay<P:Primitives,J:Issuer,A:Authority,N:Initiator,I:Io,H:Handler,F:Factory<Cap<P,J,A,N,I,H>>,W:Policy>(
    p:&mut Port<Cap<P,J,A,N,I,H>,F>,cs:&[Command],w:&mut W)->(out:Vec<Effect>)
    requires old(p).state().valid(),
    ensures final(p).state().valid(),out@.len()==cs.len(),
        final(p).state().admissions()==old(p).state().admissions(),
        final(p).state().size()==old(p).state().size()+counts(out@).0,
        final(p).state().log().len()==old(p).state().log().len()+counts(out@).1,
        old(p).state().log().len()+counts(out@).1<=old(p).state().size()+counts(out@).0,
{
    let mut out=Vec::new();let mut i=0;
    while i<cs.len()
        invariant i<=cs.len(),out@.len()==i,p.state().valid(),
            p.state().admissions()==old(p).state().admissions(),
            p.state().size()==old(p).state().size()+counts(out@).0,
            p.state().log().len()==old(p).state().log().len()+counts(out@).1,
        decreases cs.len()-i,
    {
        let ghost before=out@;
        let e=act(p,cs[i],w);out.push(e);i+=1;
        proof {assert(out@.drop_last() =~= before);}
    }
    proof {book::activation_budget(p.state());}
    out
}
}
