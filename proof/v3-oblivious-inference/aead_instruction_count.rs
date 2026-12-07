//! Enrolled Snow provider instruction windows for fixed packet widths.
//! Authentication match/mismatch and output alignment are distinct inputs.
use vstd::prelude::*;
verus! {
pub enum Packet { Handshake, Request, Response }
pub enum Operation { Seal, Match, Mismatch }
pub enum Machine { Service, Client }
pub struct Call {
    pub packet:Packet,pub op:Operation,pub output:usize,
    pub libc:spec_fn(nat)->nat,
}
pub enum Open {Ok, Used, Failed, WireShort, ScratchShort, Rejected, Prefix, AuthError}
pub enum Send {Ok, Used, Failed, WireShort, ScratchShort, Rejected}
pub enum Route {Open(Open),Send(Send)}
pub enum Invocation {
    Provider(Call),
    // Entire transport invocation, including its codec and workspace callees.
    // At the service, the ordinary selected response has 26 record bytes.
    WholeTransport {op:Operation,scratch:usize,buffer:usize,libc:spec_fn(nat)->nat},
    Transport {route:Route,output:usize,libc:spec_fn(nat)->nat},
}
pub struct Window {pub call:Invocation,pub begin:nat,pub end:nat}

pub open spec fn core(p:Packet,op:Operation)->nat {
    let row=match p {
        Packet::Handshake=>(5161nat,5336nat,5257nat),
        Packet::Request=>(12742nat,12917nat,8738nat),
        Packet::Response=>(5692nat,5868nat,5270nat),
    };
    match op {Operation::Seal=>row.0,Operation::Match=>row.1,Operation::Mismatch=>row.2}
}
pub open spec fn musl(p:Packet,output:usize)->nat {
    let i=(output%8) as int;
    match p {
        Packet::Handshake=>65nat,
        Packet::Request=>seq![105nat,136,135,134,133,132,131,106][i],
        Packet::Response=>seq![127nat,158,133,132,131,130,129,128][i],
    }
}
pub open spec fn copies(f:spec_fn(nat)->nat,n:nat)->nat decreases n {
    if n==0 {0} else {copies(f,(n-1) as nat)+f((n-1) as nat)}
}
pub open spec fn provider(m:Machine,c:Call)->nat {
    core(c.packet,c.op)+match m {
        Machine::Service=>musl(c.packet,c.output),
        Machine::Client=>copies(c.libc,if c.packet is Handshake {5} else {7}),
    }
}
// Ordinary calls enter the provider once. A stale direction, bad prefix,
// insufficient workspace or rejected outgoing record never enters it.
pub open spec fn outer(r:Route)->nat {
    match r {
        Route::Open(v)=>match v {
            Open::Ok=>172,Open::Used=>88,Open::Failed=>90,Open::WireShort=>64,
            Open::ScratchShort=>59,Open::Rejected=>172,Open::Prefix=>70,Open::AuthError=>159,
        },
        Route::Send(v)=>match v {
            Send::Ok=>156,Send::Used=>80,Send::Failed=>82,Send::WireShort=>50,
            Send::ScratchShort=>50,Send::Rejected=>59,
        },
    }
}
pub open spec fn invokes(r:Route)->Option<Operation> {
    match r {
        Route::Open(Open::Ok)|Route::Open(Open::Rejected)=>Some(Operation::Match),
        Route::Open(Open::AuthError)=>Some(Operation::Mismatch),
        Route::Send(Send::Ok)=>Some(Operation::Seal),
        _=>None,
    }
}
pub open spec fn transport_packet(m:Machine,r:Route)->Packet {
    match (m,r) {
        (Machine::Client,Route::Send(_))|(Machine::Service,Route::Open(_))=>Packet::Request,
        _=>Packet::Response,
    }
}
pub open spec fn large_fill(a:usize)->nat {if a%16==0 {14} else {22}}
pub open spec fn whole_transport(m:Machine,op:Operation,a:usize,b:usize,libc:spec_fn(nat)->nat)->nat {
    match m {
        Machine::Client=>match op {
            Operation::Seal=>12944+copies(libc,12),
            Operation::Match=>6762+copies(libc,10),
            Operation::Mismatch=>5505+copies(libc,10),
        },
        Machine::Service=>match op {
            Operation::Seal=>{
                let payload_dest=((a%8+4)%8) as int;
                let output=((b%8+4)%8) as usize;
                let copy=seq![17nat,48,47,46,45,44,19,18][payload_dest];
                core(Packet::Response,op)+musl(Packet::Response,output)+156+72+3*25+31+copy
            },
            Operation::Match|Operation::Mismatch=>{
                let codec=if op is Match {172nat+25545} else {159nat+1486};
                core(Packet::Request,op)+musl(Packet::Request,a)+codec+2*large_fill(a)+large_fill(b)
            },
        },
    }
}
proof fn alignment_row(i:int)
    requires 0<=i<8,
    ensures 105<=seq![105nat,136,135,134,133,132,131,106][i]<=136,
            127<=seq![127nat,158,133,132,131,130,129,128][i]<=158,
            17<=seq![17nat,48,47,46,45,44,19,18][i]<=48,
{
    if i==0 {} else if i==1 {} else if i==2 {} else if i==3 {}
    else if i==4 {} else if i==5 {} else if i==6 {} else {}
}
pub proof fn transport_bounds(a:usize,b:usize,libc:spec_fn(nat)->nat)
    ensures 38781<=whole_transport(Machine::Service,Operation::Match,a,b,libc)<=38836,
            10530<=whole_transport(Machine::Service,Operation::Mismatch,a,b,libc)<=10585,
            6170<=whole_transport(Machine::Service,Operation::Seal,a,b,libc)<=6232,
{
    alignment_row((a%8) as int);
    alignment_row(((a%8+4)%8) as int);
    alignment_row(((b%8+4)%8) as int);
}
pub proof fn aligned_transport(a:usize,b:usize,libc:spec_fn(nat)->nat)
    requires a%16==0,b%16==0,
    ensures whole_transport(Machine::Service,Operation::Match,a,b,libc)==38781,
            whole_transport(Machine::Service,Operation::Mismatch,a,b,libc)==10530,
            whole_transport(Machine::Service,Operation::Seal,a,b,libc)==6202,
{
    assert(a%8==0 && b%8==0) by (nonlinear_arith)
        requires a%16==0,b%16==0;
}
pub open spec fn total(m:Machine,x:Invocation)->nat {
    match x {
        Invocation::Provider(c)=>provider(m,c),
        Invocation::WholeTransport{op,scratch,buffer,libc}=>whole_transport(m,op,scratch,buffer,libc),
        Invocation::Transport{route,output,libc}=>outer(route)+match invokes(route) {
            Some(op)=>provider(m,Call{packet:transport_packet(m,route),op,output,libc}),
            None=>0nat,
        },
    }
}
pub proof fn service_request(output:usize,libc:spec_fn(nat)->nat)
    requires output%8==0,
    ensures total(Machine::Service,Invocation::Transport{route:Route::Open(Open::Ok),output,libc})==13194,
            total(Machine::Service,Invocation::Transport{route:Route::Open(Open::AuthError),output,libc})==9002,
            total(Machine::Service,Invocation::Transport{route:Route::Open(Open::Used),output,libc})==88,
{}
pub open spec fn prefix(m:Machine,c:Invocation,x:nat)->nat {
    let n=total(m,c); if x<n {x} else {n}
}
pub open spec fn count(m:Machine,w:Window)->nat {
    (prefix(m,w.call,w.end)-prefix(m,w.call,w.begin)) as nat
}
pub open spec fn windows(m:Machine,w:Seq<Window>)->nat decreases w.len() {
    if w.len()==0 {0} else {windows(m,w.drop_last())+count(m,w.last())}
}
pub proof fn adjacent(m:Machine,c:Invocation,a:nat,b:nat,d:nat)
    requires a<=b<=d,
    ensures count(m,Window{call:c,begin:a,end:b})+count(m,Window{call:c,begin:b,end:d})
            ==count(m,Window{call:c,begin:a,end:d}),
            a==0 && d>=total(m,c) ==> count(m,Window{call:c,begin:a,end:d})==total(m,c),
{}
}
