//! Live protected application inputs and an addressed fixed-plaintext wire continuation.
use vstd::prelude::*;
use confined_boundary::{composition::Transport,effects::{self,Hash,Io},handshake::Endpoint,noise_nk::{Channel,Primitives}};
use roster::{duplex::Frame,noise,stock,two,wire_source,Direction};
use crate::{actors as a,delayed::Parked,hybrid as h,interleaved as i,joint as g,machine as m,pending,queue_game as queue,
    tester,timed,workers as w};
verus! {
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Flow {Request,Response}
pub struct Call {pub socket:nat,pub flow:Flow}
pub open spec fn operand(flow:Flow)->Seq<u8> {
    match flow {Flow::Request=>stock::public_operand(Direction::Initiator,16392),
        Flow::Response=>stock::public_operand(Direction::Responder,61440)}
}
// Only an address and direction cross into the fixed sender.
pub open spec fn call(p:i::Plan)->Option<Call> {
    match p {
        i::Plan::Request(socket,Some(_),_)=>Some(Call{socket,flow:Flow::Request}),
        i::Plan::Response(socket,Some(_))=>Some(Call{socket,flow:Flow::Response}),
        _=>None
    }
}
pub open spec fn emit(epochs:Seq<Parked>,c:Call)->Frame {
    if c.socket>=epochs.len() {None} else {
        match epochs[c.socket as int].keys {None=>None,Some(keys)=>{
            let key=match c.flow{Flow::Request=>keys.0,Flow::Response=>keys.1};
            Some(confined_boundary::packet_game::packet_frame(wire_source::seal(key,operand(c.flow))))
        }}
    }
}
pub open spec fn packet(epochs:Seq<Parked>,c:Option<Call>)->Frame {match c{Some(x)=>emit(epochs,x),None=>None}}
// A real continuation gets its enrolled channel from the provisioner. Only the
// expected role may use it. The channel's native one-use send gate remains active.
fn send<P:Primitives,I:Io>(channel:&mut Channel<P>,io:&mut I,flow:Flow)->(ok:bool)
    requires match flow {Flow::Request=>old(channel).endpoint()==Endpoint::Client,Flow::Response=>old(channel).endpoint()==Endpoint::Server},
    ensures final(channel).endpoint()==old(channel).endpoint(),final(channel).session()==old(channel).session(),
        final(channel).transcript()==old(channel).transcript(),final(channel).send_used(),
        effects::extension(old(io).observed(),final(io).observed(),
        effects::frame(P::seal_model(old(channel).send_key(),0,seq![],operand(flow)))),
        ok ==> {
        let ciphertext=P::seal_model(old(channel).send_key(),0,seq![],operand(flow));
        &&& !old(channel).send_used() && final(channel).send_used()
        &&& final(channel).sent()==old(channel).sent().push(operand(flow))
        &&& final(io).observed()==old(io).observed()+effects::frame(ciphertext)
    },
{
    proof {let full=effects::frame(P::seal_model(channel.send_key(),0,seq![],operand(flow)));
        assert(full.take(0) =~= seq![]);assert(channel.send_key()==old(channel).send_key());}
    let plain=match flow {Flow::Request=>stock::dummy(Direction::Initiator,16392),Flow::Response=>stock::dummy(Direction::Responder,61440)};
    let mut encrypted=vec![0u8;plain.len()+16];
    let Ok(n)=channel.seal_once(&plain,&mut encrypted) else{return false;};
    if n!=encrypted.len(){return false;}
    proof {
        assert(encrypted@.take(n as int) =~= encrypted@);
        old(channel).packet_operations(encrypted@,plain@);
    }
    effects::write_frame(io,&encrypted,n).is_ok()
}
pub struct Enrolled<P:Primitives> {socket:usize,flow:Flow,channel:Channel<P>}
impl<P:Primitives> Enrolled<P> {
    pub closed spec fn address(&self)->usize {self.socket}
    pub closed spec fn direction(&self)->Flow {self.flow}
    pub closed spec fn transport(&self)->Channel<P> {self.channel}
    // The trusted provisioner binds the actual connection to this socket label.
    pub fn retain(socket:usize,flow:Flow,channel:Channel<P>)->(endpoint:Self)
        requires match flow {
            Flow::Request=>channel.endpoint()==Endpoint::Client,Flow::Response=>channel.endpoint()==Endpoint::Server},
        ensures endpoint.address()==socket && endpoint.direction()==flow && endpoint.transport()==channel,
    {Self{socket,flow,channel}}
    pub fn publish<I:Io>(&mut self,socket:usize,flow:Flow,io:&mut I)->(ok:bool)
        requires match old(self).direction(){Flow::Request=>old(self).transport().endpoint()==Endpoint::Client,
            Flow::Response=>old(self).transport().endpoint()==Endpoint::Server},
        ensures final(self).address()==old(self).address(),final(self).direction()==old(self).direction(),
            final(self).transport().endpoint()==old(self).transport().endpoint(),
            final(self).transport().session()==old(self).transport().session(),
            final(self).transport().transcript()==old(self).transport().transcript(),
            socket!=old(self).address() || flow!=old(self).direction() ==> !ok && *final(self)==*old(self) && *final(io)==*old(io),
            socket==old(self).address() && flow==old(self).direction() ==> final(self).transport().send_used()
                && effects::extension(old(io).observed(),final(io).observed(),effects::frame(P::seal_model(
                    old(self).transport().send_key(),0,seq![],operand(flow)))),
            ok ==> !old(self).transport().send_used() && final(io).observed()==old(io).observed()+effects::frame(
                P::seal_model(old(self).transport().send_key(),0,seq![],operand(flow))),
    {
        let same=match (self.flow,flow) {(Flow::Request,Flow::Request)|(Flow::Response,Flow::Response)=>true,_=>false};
        if self.socket!=socket || !same {return false;}
        send::<P,I>(&mut self.channel,io,flow)
    }
}
pub fn publish_reached<P:Primitives,I:Io>(endpoint:&mut Enrolled<P>,io:&mut I,socket:usize,flow:Flow,Ghost(epochs):Ghost<Seq<Parked>>)
    ->(ok:bool)
    requires socket==old(endpoint).address(),flow==old(endpoint).direction(),socket<epochs.len(),
        epochs[socket as int].keys.is_some(),
        match flow {
            Flow::Request=>old(endpoint).transport().endpoint()==Endpoint::Client
                && old(endpoint).transport().send_key()==epochs[socket as int].keys.unwrap().0,
            Flow::Response=>old(endpoint).transport().endpoint()==Endpoint::Server
                && old(endpoint).transport().send_key()==epochs[socket as int].keys.unwrap().1
        },
        P::seal_model(old(endpoint).transport().send_key(),0,seq![],operand(flow))
            ==wire_source::seal(old(endpoint).transport().send_key(),operand(flow)),
    ensures ({let bytes=emit(epochs,Call{socket:socket as nat,flow}).unwrap();
        &&& effects::extension(old(io).observed(),final(io).observed(),bytes)
        &&& ok ==> final(io).observed()==old(io).observed()+bytes
        &&& final(endpoint).transport().send_used()
    }),
{
    endpoint.publish(socket,flow,io)
}
pub proof fn request_interface(socket:nat,left:roster::selected::Send,right:roster::selected::Send,x:Seq<u8>,y:Seq<u8>)
    ensures call(i::Plan::Request(socket,Some(left),Some(x)))==call(i::Plan::Request(socket,Some(right),Some(y))),
{}
pub proof fn response_interface(socket:nat,x:i::ResultRecord,y:i::ResultRecord)
    ensures call(i::Plan::Response(socket,Some(x)))==call(i::Plan::Response(socket,Some(y))),
{}
pub open spec fn release<D:Hash,B,C>(epochs:Seq<Parked>,z:i::Setup<B,C>,u:i::State<B,C>,input:g::Bytes,signal:g::Bytes,act:timed::Action<a::Command>)
    ->i::State<B,C> {
    // The authorized functionality chooses the addressed submission from the
    // reached execution. Retain its record on the protected side of this boundary.
    let private=i::plan(z,u,input,act);
    match private {
        i::Plan::Show=>i::visible::<D,_,_>(z,u,input,signal,act),
        i::Plan::Launch(index)=>if index==u.seats.len() && index<epochs.len(){
            let e=epochs[index as int];i::visible::<D,_,_>(z,i::opened(u,e.history,e.keys.is_some()),input,signal,act)
        }else{u},
        i::Plan::Request(index,_,record)=>i::sent_request(u,index,packet(epochs,call(private)),record),
        i::Plan::Response(index,record)=>i::sent_response(z,u,index,packet(epochs,call(private)),record),
    }
}
pub open spec fn run<D:Hash,B,C>(epochs:Seq<Parked>,z:i::Setup<B,C>,u:i::State<B,C>,fuel:nat)->i::State<B,C> decreases fuel {
    if fuel==0{u}else{match i::turn(z,u){None=>u,Some((input,signal,act))=>
        run::<D,_,_>(epochs,z,release::<D,_,_>(epochs,z,u,input,signal,act),(fuel-1) as nat)}}
}
pub open spec fn retained_epochs(cs:Seq<m::Channel>)->Seq<Parked>{cs.map(|_:int,c:m::Channel|c.state)}
pub open spec fn paired(cs:Seq<m::Channel>,u:Seq<i::Seat>)->bool {
    &&& u.len()<=cs.len()
    &&& forall|j:int|0<=j<cs.len() ==> !(#[trigger] cs[j]).bit
    &&& forall|j:int|0<=j<u.len() && (u[j].phase is Request || u[j].phase is Response)
        ==> (#[trigger] cs[j]).state.keys.is_some()
}
pub proof fn one<D:Hash,B,C>(cs:Seq<m::Channel>,z:i::Setup<B,C>,u:i::State<B,C>,input:g::Bytes,signal:g::Bytes,act:timed::Action<a::Command>)
    requires paired(cs,u.seats),
    ensures ({
        let step=i::direct::<D,_,_>(cs,z,u,input,signal,act);
        &&& release::<D,_,_>(retained_epochs(cs),z,u,input,signal,act)==step
        &&& paired(cs,step.seats)
    }),
{
    let p=i::plan(z,u,input,act);
    match p {
        i::Plan::Request(j,op,record)=>{
            if let Some(s)=op {
                assert(record.is_some());
                i::request_at_cut(z,u,input,act,j,s,record.unwrap());
                assert(!cs[j as int].bit && cs[j as int].state.keys.is_some());
                assert(s.operand(false)==operand(Flow::Request));
            }
        },
        i::Plan::Response(j,r)=>{
            if let Some(rec)=r {
                i::protected_admission(z,u,input,act,j,rec);
                assert(!cs[j as int].bit && cs[j as int].state.keys.is_some());
                assert(rec.operand.operand(false)==operand(Flow::Response));
            }
        },
        i::Plan::Launch(j)=>{}, i::Plan::Show=>{}
    }
}
pub proof fn every_cut<D:Hash,B,C>(cs:Seq<m::Channel>,z:i::Setup<B,C>,u:i::State<B,C>,fuel:nat)
    requires paired(cs,u.seats),
    ensures run::<D,_,_>(retained_epochs(cs),z,u,fuel)==i::run::<D,_,_>(cs,z,u,fuel), decreases fuel,
{
    if fuel>0 {if let Some((input,signal,act))=i::turn(z,u){
        one::<D,_,_>(cs,z,u,input,signal,act);
        every_cut::<D,_,_>(cs,z,i::direct::<D,_,_>(cs,z,u,input,signal,act),(fuel-1) as nat);
    }}
}
pub proof fn alt<N:noise::Primitives>(s:h::Roster,u:w::Rows)
    ensures ({let cs=h::channels::<N>(s,u,false);cs.len()==s.len() && forall|i:int|0<=i<cs.len() ==> !(#[trigger] cs[i]).bit}),
    decreases s.len(),
{
    if s.len()>0 {alt::<N>(s.drop_last(),u.drop_last());}
}
}
