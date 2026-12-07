//! Compare asynchronous admission of the same private atomic write.
use crate::{addressed::{self,Address},experiment as e,joint as j,retained_pipe as p};
use vstd::prelude::*;

verus! {

pub open spec fn demand(owner:Address,r:p::Request)->nat {
    match r { Some((a,n)) if a==owner=>n,_=>0 }
}
pub open spec fn view(buf:Seq<u8>)->p::Pipe {p::Pipe{buffered:buf,held:None,closed:false}}

// An early append can be visible only to a positive read that reaches
// past the remaining old bytes. The final byte of the prefix is safe.
pub proof fn one_read(owner:Address,buf:Seq<u8>,m:Seq<u8>,r:p::Request)
    ensures ({
        let (l,x)=p::read(owner,view(buf+m),r);
        let (s,y)=p::read(owner,view(buf),r);
        let n=demand(owner,r);
        &&& (x==y)==(m.len()==0 || n<=buf.len())
        &&& x==y ==> l.buffered==s.buffered+m
        &&& n<=buf.len() ==> s.buffered==buf.skip(n as int)
    }),
{
    let l=view(buf+m);let s=view(buf);
    p::exact_read(owner,l,s,r);
    let n=demand(owner,r);
    if n<=buf.len() {
        assert((buf+m).take(n as int) =~= buf.take(n as int));
        assert((buf+m).skip(n as int) =~= buf.skip(n as int)+m);
        assert(buf.skip(0) =~= buf);
    }
    if m.len()==0 {assert(buf+m =~= buf);}
}

pub type History=Seq<Seq<j::PrivateReply>>;
pub type Policy=spec_fn(History)->Option<p::Request>;

// These are private reads occurring between the early and late write.
// A stop, a poll on another port, or no private poll consumes no backlog.
pub open spec fn reads(owner:Address,buf:Seq<u8>,h:History,b:nat,cmd:Policy)->(Seq<u8>,History)
    decreases b,
{
    if b==0 || cmd(h).is_none() {(buf,h)} else {
        let (next,rows)=p::read(owner,view(buf),cmd(h).unwrap());
        reads(owner,next.buffered,h.push(rows),(b-1) as nat,cmd)
    }
}

pub open spec fn requested(owner:Address,buf:Seq<u8>,h:History,b:nat,cmd:Policy)->nat
    decreases b,
{
    if b==0 || cmd(h).is_none() {0} else {
        let r=cmd(h).unwrap();
        let (next,rows)=p::read(owner,view(buf),r);
        demand(owner,r)+requested(owner,next.buffered,h.push(rows),(b-1) as nat,cmd)
    }
}

proof fn extends(owner:Address,buf:Seq<u8>,h:History,b:nat,cmd:Policy)
    ensures h.is_prefix_of(reads(owner,buf,h,b,cmd).1),
    decreases b,
{
    if b>0 && cmd(h).is_some() {
        let (p,x)=p::read(owner,view(buf),cmd(h).unwrap());
        extends(owner,p.buffered,h.push(x),(b-1) as nat,cmd);
    }
}

pub proof fn interval(owner:Address,buf:Seq<u8>,m:Seq<u8>,h:History,b:nat,cmd:Policy)
    ensures ({
        let l=reads(owner,buf+m,h,b,cmd);let r=reads(owner,buf,h,b,cmd);
        &&& (l.1==r.1)==(m.len()==0 || requested(owner,buf,h,b,cmd)<=buf.len())
        &&& l.1==r.1 ==> l.0==r.0+m
    }),
    decreases b,
{
    if b>0 && cmd(h).is_some() {
        let req=cmd(h).unwrap();let n=demand(owner,req);
        let (a,x)=p::read(owner,view(buf+m),req);
        let (c,y)=p::read(owner,view(buf),req);
        one_read(owner,buf,m,req);
        let fuel=(b-1) as nat;
        if x==y {
            interval(owner,c.buffered,m,h.push(y),fuel,cmd);
        } else {
            extends(owner,a.buffered,h.push(x),fuel,cmd);
            extends(owner,c.buffered,h.push(y),fuel,cmd);
            let l=reads(owner,buf+m,h,b,cmd).1;let r=reads(owner,buf,h,b,cmd).1;
            assert(h.push(x).is_prefix_of(l) && h.push(y).is_prefix_of(r));
            assert(h.push(x)[h.len() as int]==x && h.push(y)[h.len() as int]==y);
            assert(l[h.len() as int]!=r[h.len() as int]);
        }
    }
}

// The later arm must obtain its record from the actual protected port.
// At its admitted write the whole endpoint state equals the early arm.
pub proof fn catch_up(owner:Address,q:e::State<()>,buf:Seq<u8>,h:History,b:nat,cmd:Policy,
    cap:nat,handed:bool,done:bool)
    requires q.0.awaiting_receipt.contains_key(addressed::key(owner)),handed || done,
        q.0.awaiting_receipt[addressed::key(owner)].record.len()==0 || requested(owner,buf,h,b,cmd)<=buf.len(),
        reads(owner,buf,h,b,cmd).0.len()+q.0.awaiting_receipt[addressed::key(owner)].record.len()<=cap,
    ensures ({
        let m=q.0.awaiting_receipt[addressed::key(owner)].record;
        let l=reads(owner,buf+m,h,b,cmd);let r=reads(owner,buf,h,b,cmd);
        let tick=p::Tick{writer_done:done,grant:true,close_writer:false};
        let late=p::advance(owner,p::waiting(owner,q,r.0,handed),tick,cap);
        &&& l.1==r.1 && late==(addressed::poll(q,owner,true).0,view(l.0))
    }),
{
    let m=q.0.awaiting_receipt[addressed::key(owner)].record;
    interval(owner,buf,m,h,b,cmd);
    let r=reads(owner,buf,h,b,cmd);
    p::backpressure(owner,q,r.0,cap,handed,done,true,None);
}
}

verus! {
// Common public behavior during the skew interval may be stateful and
// driven by host actions chosen from earlier public signals and returns.
pub type Public<S,A,C,P>=spec_fn(S,A,C)->(S,P);
pub open spec fn paused<S,A,C,P>(net:Public<S,A,C,P>)->p::Backend<S,A,C,P> {
    |s:S,a:A,c:C| {let (next,visible)=net(s,a,c);
        (next,visible,p::Tick{writer_done:false,grant:false,close_writer:false})}
}

pub open spec fn public_demand<S,A,C,P>(owner:Address,cap:nat,net:Public<S,A,C,P>,
    env:j::Env<P,p::Request>,host:j::Host<P,A>,s:(S,p::State),h:j::History<P>,tape:Seq<C>)->nat
    decreases tape.len(),
{
    if tape.len()==0 || env(h).is_none() {0} else {
        let cmd=env(h).unwrap();
        let (next,row)=j::advance(p::world(owner,cap,paused(net)),host,s,h,cmd,tape[0]);
        demand(owner,cmd.0)+public_demand(owner,cap,net,env,host,next,h.push(row),tape.skip(1))
    }
}

pub proof fn joint_interval<S,A,C,P>(owner:Address,cap:nat,net:Public<S,A,C,P>,
    env:j::Env<P,p::Request>,host:j::Host<P,A>,state:S,q:e::State<()>,buf:Seq<u8>,
    h:j::History<P>,tape:Seq<C>,handed:bool)
    requires q.0.awaiting_receipt.contains_key(addressed::key(owner)),
    ensures ({
        let m=q.0.awaiting_receipt[addressed::key(owner)].record;
        let left=(state,(addressed::poll(q,owner,true).0,view(buf+m)));
        let right=(state,p::waiting(owner,q,buf,handed));
        let world=p::world(owner,cap,paused(net));
        &&& (j::run(world,env,host,left,h,tape)==j::run(world,env,host,right,h,tape))==
            (m.len()==0 || public_demand(owner,cap,net,env,host,right,h,tape)<=buf.len())
    }),
    decreases tape.len(),
{
    let m=q.0.awaiting_receipt[addressed::key(owner)].record;
    let world=p::world(owner,cap,paused(net));
    let l=(state,(addressed::poll(q,owner,true).0,view(buf+m)));
    let r=(state,p::waiting(owner,q,buf,handed));
    j::exact_first(world,world,env,host,l,r,h,tape,tape);
    if tape.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        let (ls,x)=j::advance(world,host,l,h,cmd,tape[0]);
        let (rs,y)=j::advance(world,host,r,h,cmd,tape[0]);
        one_read(owner,buf,m,cmd.0);
        let (lp,lr)=p::read(owner,view(buf+m),cmd.0);
        let (rp,rr)=p::read(owner,view(buf),cmd.0);
        assert(x.private==lr && y.private==rr);
        if x==y {
            let tail=tape.skip(1);let path=h.push(x);
            assert(rs.1==p::waiting(owner,q,rp.buffered,handed));
            assert(ls.1==(addressed::poll(q,owner,true).0,view(rp.buffered+m)));
            joint_interval(owner,cap,net,env,host,rs.0,q,rp.buffered,path,tail,handed);
            j::exact_first(world,world,env,host,ls,rs,path,tail,tail);
        }
    }
}
}

verus! {
// A connected ordinary anonymous pipe, observed through a reader descriptor.
// Count models a successful FIONREAD with a representable result. Ready
// models the POLLIN and POLLHUP bits of poll(POLLIN, 0).
pub enum Probe { Read(p::Request), Count(Address), Ready(Address) }
pub enum Observation { Read(Seq<j::PrivateReply>), Count(nat), Ready(bool,bool), Idle }
pub open spec fn probe(owner:Address,s:p::Pipe,r:Probe)->(p::Pipe,Observation) {
    match r {
        Probe::Read(req)=>{let (next,row)=p::read(owner,s,req);(next,Observation::Read(row))},
        Probe::Count(a) if a==owner=>(s,Observation::Count(s.buffered.len())),
        Probe::Ready(a) if a==owner=>(s,Observation::Ready(s.buffered.len()>0,s.closed)),
        _=>(s,Observation::Idle),
    }
}

pub open spec fn masked(owner:Address,buf:Seq<u8>,r:Probe)->bool {
    match r {
        Probe::Read(req)=>demand(owner,req)<=buf.len(),
        Probe::Count(a)=>a!=owner,
        Probe::Ready(a)=>a!=owner || buf.len()>0,
    }
}

pub type ProbePolicy=spec_fn(Seq<Observation>)->Option<Probe>;
pub open spec fn observations(owner:Address,buf:Seq<u8>,h:Seq<Observation>,b:nat,cmd:ProbePolicy)
    ->Seq<Observation> decreases b,
{
    if b==0 || cmd(h).is_none() {h} else {
        let (s,row)=probe(owner,view(buf),cmd(h).unwrap());
        observations(owner,s.buffered,h.push(row),(b-1) as nat,cmd)
    }
}

pub open spec fn all_masked(owner:Address,buf:Seq<u8>,h:Seq<Observation>,b:nat,cmd:ProbePolicy)
    ->bool decreases b,
{
    if b==0 || cmd(h).is_none() {true} else {
        let r=cmd(h).unwrap();
        let (s,row)=probe(owner,view(buf),r);
        masked(owner,buf,r) && all_masked(owner,s.buffered,h.push(row),(b-1) as nat,cmd)
    }
}

pub proof fn probe_interval(owner:Address,buf:Seq<u8>,m:Seq<u8>,h:Seq<Observation>,b:nat,cmd:ProbePolicy)
    ensures
        h.is_prefix_of(observations(owner,buf,h,b,cmd)),
        (observations(owner,buf+m,h,b,cmd)==observations(owner,buf,h,b,cmd))
            ==(m.len()==0 || all_masked(owner,buf,h,b,cmd)),
    decreases b,
{
    if b>0 && cmd(h).is_some() {
        let r=cmd(h).unwrap();
        let (l,x)=probe(owner,view(buf+m),r);
        let (s,y)=probe(owner,view(buf),r);
        if let Probe::Read(req)=r {one_read(owner,buf,m,req);}
        let fuel=(b-1) as nat;
        probe_interval(owner,s.buffered,m,h.push(y),fuel,cmd);
        if x!=y {
            probe_interval(owner,l.buffered,Seq::empty(),h.push(x),fuel,cmd);
            let left=observations(owner,buf+m,h,b,cmd);
            let right=observations(owner,buf,h,b,cmd);
            assert(h.push(x).is_prefix_of(left) && h.push(y).is_prefix_of(right));
            assert(h.push(x)[h.len() as int]==x && h.push(y)[h.len() as int]==y);
            assert(left[h.len() as int]!=right[h.len() as int]);
        } else {
            assert(l.buffered==s.buffered+m);
        }
    }
}
}
