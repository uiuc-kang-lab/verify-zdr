// This controller lives outside the protected bridge module. Its executable inputs
// are public scheduling choices, the selected owner address and an opaque endpoint.
use vstd::prelude::*;
use crate::{bridge::{self,Local,Closed,Grant,Poll,Seed,Call,Opened}, effects::Io,composition::{Handler,Transport},
    issuer::Issuer,noise_nk::Primitives,nitro_client::{Authority,Initiator}};

verus! {
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Stage { Challenge, First, Request, Receipt }
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum End {Stopped(Stage),Refused(Stage),Matched}

// A policy gets the addressed public stage after the preceding step returned.
// The service does not give it plaintext, the model result, a signing operation,
// a Noise operation or a value that can be converted into a traffic key.
pub trait Policy {
    spec fn calls(&self)->Seq<(usize,Stage,bool)>;
    fn next(&mut self,id:usize,stage:Stage)->(forward:bool)
        ensures final(self).calls()==old(self).calls().push((id,stage,forward));
}

// Concrete common policy for transparent passage through every stage or stopping
// at one designated phase. Its log is erased.
pub struct Forward {stop:Option<Stage>,log:Ghost<Seq<(usize,Stage,bool)>>}
impl Forward {
    pub fn new(stop:Option<Stage>)->(f:Self) ensures f.calls().len()==0,{Self{stop,log:Ghost(Seq::empty())}}
}
impl Policy for Forward {
    closed spec fn calls(&self)->Seq<(usize,Stage,bool)>{self.log@}
    fn next(&mut self,id:usize,stage:Stage)->(forward:bool){
        let forward=match self.stop {Some(s)=>s!=stage,None=>true};
        proof {self.log=Ghost(self.log@.push((id,stage,forward)));}
        forward
    }
}

fn select<S,I:Io,H:Handler,W:Policy>(p:Local<S,I,H>,stage:Stage,policy:&mut W)
    ->(r:Result<Grant<S,I,H>,Closed<I,H>>)
    ensures match r {
        Ok(g)=>g.source()==p && final(policy).calls()==old(policy).calls().push((p.owner(),stage,true)),
        Err(c)=>c.input()==p.input() && c.output()==p.output() && c.handler()==p.handler() && c.owner()==p.owner()
            && final(policy).calls()==old(policy).calls().push((p.owner(),stage,false)),
    },
{
    let id=p.locator();let forward=policy.next(id,stage);
    match bridge::poll(p,id,!forward) {
        Poll::Other(_)=>unreachable!(), Poll::Stopped(c)=>Err(c), Poll::Ready(g)=>Ok(g),
    }
}

pub struct Witness<P:Primitives,H:Handler,N:Initiator>{pub offer:Opened<P>,pub call:Call<P,N,H>}
pub open spec fn complete<P:Primitives,H:Handler,J:Issuer,A:Authority,N:Initiator>
    (w:Witness<P,H,N>,owner:usize,before:H,after:H,read:Seq<u8>,write:Seq<u8>,did_read_receipt:bool)->bool {
    let o=w.offer;let c=w.call;let t=c.live.channel();
    let sent=crate::effects::frame(o.bytes())+crate::effects::frame(t.transcript()[1])+crate::effects::frame(c.response);
    let inbound=crate::effects::frame(o.draw()@)+crate::effects::frame(t.transcript()[0])+crate::effects::frame(c.request);
    &&& o.valid::<J,A,N>() && o.id()==owner && c.live.tied(owner) && c.live.returned()==o.returned()
    &&& c.before==before && c.after==after && c.authentic()
    &&& c.after.calls().len()==before.calls().len()+1
    &&& write==sent
    &&& if did_read_receipt {read==inbound+crate::effects::frame(N::digest(c.response)@)}
        else {read==inbound}
}

// Active may be retried only when the requested owner differs. Every completed
// or refused attempt returns an opaque terminal value with no continuation.
pub enum Run<P:Primitives,J:Issuer,A:Authority,N:Initiator,I:Io,H:Handler>{
    Foreign(Local<Seed<P,J,A,N>,I,H>),
    End(End,Closed<I,H>,Ghost<Option<Witness<P,H,N>>>),
}

pub open spec fn plan(end:End,id:usize)->Seq<(usize,Stage,bool)> {
    let a=(id,Stage::Challenge,true);let b=(id,Stage::First,true);let c=(id,Stage::Request,true);
    match end {
        End::Stopped(Stage::Challenge)=>seq![(id,Stage::Challenge,false)],
        End::Refused(Stage::Challenge)=>seq![a],
        End::Stopped(Stage::First)=>seq![a,(id,Stage::First,false)],
        End::Refused(Stage::First)=>seq![a,b],
        End::Stopped(Stage::Request)=>seq![a,b,(id,Stage::Request,false)],
        End::Refused(Stage::Request)=>seq![a,b,c],
        End::Stopped(Stage::Receipt)=>seq![a,b,c,(id,Stage::Receipt,false)],
        _=>seq![a,b,c,(id,Stage::Receipt,true)],
    }
}

pub fn run<P:Primitives,J:Issuer,A:Authority,N:Initiator,I:Io,H:Handler,W:Policy>(
    p:Local<Seed<P,J,A,N>,I,H>,address:usize,policy:&mut W)->(r:Run<P,J,A,N,I,H>)
    requires p.state().provider().pending.is_none(),p.state().provider().returned@.is_none(),p.handler().ready(),
    ensures match r {
        Run::Foreign(s)=>address!=p.owner() && s==p && final(policy).calls()==old(policy).calls(),
        Run::End(end,closed,w)=>{
            &&& address==p.owner() && closed.owner()==p.owner()
            &&& final(policy).calls()==old(policy).calls()+plan(end,address)
            &&& p.handler().calls().len()<=closed.handler().calls().len()<=p.handler().calls().len()+1
            &&& (end==End::Stopped(Stage::First)||end==End::Refused(Stage::First)||end==End::Stopped(Stage::Request)
                ||end==End::Stopped(Stage::Challenge)||end==End::Refused(Stage::Challenge)) ==> closed.handler()==p.handler()
            &&& end==End::Stopped(Stage::Challenge) ==> closed.input()==p.input() && closed.output()==p.output()
            &&& end==End::Stopped(Stage::First) ==> exists|o:Opened<P>| o.valid::<J,A,N>() && o.id()==address
                && closed.input()==p.input()+crate::effects::frame(o.draw()@)
                && closed.output()==p.output()+crate::effects::frame(o.bytes())
            &&& end==End::Refused(Stage::First) ==> exists|o:Opened<P>| o.valid::<J,A,N>() && o.id()==address
                && (closed.output()==p.output()+crate::effects::frame(o.bytes()) || exists|first:Seq<u8>,second:Seq<u8>|
                    first.len()==48 && second.len()==48
                    && closed.input()==(p.input()+crate::effects::frame(o.draw()@))+crate::effects::frame(first)
                    && crate::effects::extension(p.output()+crate::effects::frame(o.bytes()),closed.output(),crate::effects::frame(second)))
            &&& (end==End::Matched || end==End::Stopped(Stage::Receipt)) ==> (w@ matches Some(v) &&
                complete::<P,H,J,A,N>(v,p.owner(),p.handler(),closed.handler(),closed.input().skip(p.input().len() as int),
                                      closed.output().skip(p.output().len() as int),end==End::Matched))
            &&& end==End::Refused(Stage::Receipt) ==> (w@ matches Some(v) &&
                v.offer.valid::<J,A,N>() && v.offer.id()==address && v.call.live.returned()==v.offer.returned()
                && v.call.live.tied(address) && v.call.authentic() && v.call.before==p.handler() && v.call.after==closed.handler()
                && closed.output()==((p.output()+crate::effects::frame(v.offer.bytes()))
                     +crate::effects::frame(v.call.live.channel().transcript()[1]))+crate::effects::frame(v.call.response)
                && closed.input()!=(((p.input()+crate::effects::frame(v.offer.draw()@))
                    +crate::effects::frame(v.call.live.channel().transcript()[0]))+crate::effects::frame(v.call.request))
                    +crate::effects::frame(N::digest(v.call.response)@))
        },
    },
{
    if address!=p.locator(){return Run::Foreign(p);}
    let ghost initial=p;
    let start=match select(p,Stage::Challenge,policy){Ok(s)=>s,Err(c)=>return Run::End(End::Stopped(Stage::Challenge),c,Ghost(None))};
    let offer=match bridge::offer(start){Ok(s)=>s,Err(c)=>return Run::End(End::Refused(Stage::Challenge),c,Ghost(None))};
    let ghost offered=offer.state().opened();
    let first=match select(offer,Stage::First,policy){Ok(s)=>s,Err(c)=>{
        proof {assert(offered.valid::<J,A,N>());}
        return Run::End(End::Stopped(Stage::First),c,Ghost(None))}};
    let active=match bridge::first(first){Ok(s)=>s,Err(c)=>{
        proof {
            if c.output()!=first.source().output(){
                let (a,b,t)=choose|a:Seq<u8>,b:Seq<u8>,t:crate::noise_nk::Channel<P>|
                    a.len()==48 && b.len()==48 && t.transcript()==seq![a,b]
                    && t.session()==(crate::handshake::Session{key:offered.returned().issue.offered.claim.key,
                        binding:offered.returned().issue.offered.claim.binding})
                    && c.input()==first.source().input()+crate::effects::frame(a)
                    && crate::effects::extension(first.source().output(),c.output(),crate::effects::frame(b));
            }
        }
        return Run::End(End::Refused(Stage::First),c,Ghost(None))}};

    let app=match select(active,Stage::Request,policy){Ok(s)=>s,Err(c)=>return Run::End(End::Stopped(Stage::Request),c,Ghost(None))};
    let waiting=match bridge::application(app){Ok(s)=>s,Err(c)=>return Run::End(End::Refused(Stage::Request),c,Ghost(None))};
    let ghost audit=Witness{offer:offered,call:waiting.state().call()};
    let ghost in0=initial.input();let ghost out0=initial.output();
    let ghost t=audit.call.live.channel();
    let ghost inbound=crate::effects::frame(offered.draw()@)+crate::effects::frame(t.transcript()[0])+crate::effects::frame(audit.call.request);
    let ghost outbound=crate::effects::frame(offered.bytes())+crate::effects::frame(t.transcript()[1])+crate::effects::frame(audit.call.response);
    proof {
        assert(waiting.output() =~= out0+outbound);assert(waiting.input() =~= in0+inbound);
        assert(waiting.output().skip(out0.len() as int) =~= outbound);assert(waiting.input().skip(in0.len() as int) =~= inbound);
    }
    let link=match select(waiting,Stage::Receipt,policy){
        Ok(s)=>s,Err(c)=>return Run::End(End::Stopped(Stage::Receipt),c,Ghost(Some(audit)))};
    let (ok,c)=bridge::receipt(link);
    proof {if ok{
        let wire=crate::effects::frame(N::digest(audit.call.response)@);
        assert(c.input().skip(in0.len() as int) =~= inbound+wire);
    }}
    Run::End(if ok{End::Matched}else{End::Refused(Stage::Receipt)},c,Ghost(Some(audit)))
}
}
