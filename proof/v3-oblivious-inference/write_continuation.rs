//! Rejoin early and delayed authorized atomic writes inside the stopped joint game.
use crate::{addressed::{self,Address},experiment as e,joint as j,retained_pipe as p,write_skew as skew};
use vstd::{bytes,prelude::*};

verus! {

pub enum Phase<C,D> { During(C), Admit(C), After(D) }

// Only the addressed recipient gets the metadata. Counts use a Linux
// little-endian int. Readiness uses a byte for the two selected poll bits.
pub open spec fn report(owner:Address,obs:skew::Observation)->Seq<j::PrivateReply> {
    match obs {
        skew::Observation::Read(rows)=>rows,
        skew::Observation::Count(n)=>seq![addressed::reply(owner,bytes::spec_u32_to_le_bytes(n as u32))],
        skew::Observation::Ready(data,hup)=>seq![addressed::reply(owner,seq![
            ((if data {1int} else {0})+(if hup {16int} else {0})) as u8])],
        skew::Observation::Idle=>seq![],
    }
}

proof fn one_probe(owner:Address,buf:Seq<u8>,m:Seq<u8>,req:skew::Probe)
    requires buf.len()+m.len()<=i32::MAX,
    ensures ({
        let (l,x)=skew::probe(owner,skew::view(buf+m),req);
        let (r,y)=skew::probe(owner,skew::view(buf),req);
        let equal=report(owner,x)==report(owner,y);
        &&& equal==(m.len()==0 || skew::masked(owner,buf,req))
        &&& equal ==> l.buffered==r.buffered+m
        &&& r.buffered.len()<=buf.len()
    }),
{
    let (l,x)=skew::probe(owner,skew::view(buf+m),req);
    let (r,y)=skew::probe(owner,skew::view(buf),req);
    let equal=report(owner,x)==report(owner,y);
    if equal { assert(report(owner,x).len()>0 ==> report(owner,x)[0]==report(owner,y)[0]); }
    match req {
        skew::Probe::Read(read)=>skew::one_read(owner,buf,m,read),
        skew::Probe::Count(a) if a==owner=>{
            bytes::lemma_auto_spec_u32_to_from_le_bytes();
            let n=(buf+m).len() as u32;let k=buf.len() as u32;
            assert(bytes::spec_u32_to_le_bytes(n).len()==4 && bytes::spec_u32_to_le_bytes(k).len()==4);
            assert(bytes::spec_u32_from_le_bytes(bytes::spec_u32_to_le_bytes(n))==n);
            assert(bytes::spec_u32_from_le_bytes(bytes::spec_u32_to_le_bytes(k))==k);
            assert(n as nat==(buf+m).len() && k as nat==buf.len());
            assert(equal ==> n==k);
        },
        skew::Probe::Ready(a) if a==owner && buf.len()==0 && m.len()>0=>{
            assert(report(owner,x)[0]==addressed::reply(owner,seq![1u8]));
            assert(report(owner,y)[0]==addressed::reply(owner,seq![0u8]));
            assert(seq![1u8][0]!=seq![0u8][0]);
            assert(!equal);
        },
        _=>{},
    }
    if m.len()==0 {assert(buf+m =~= buf);}
    assert(equal==(m.len()==0 || skew::masked(owner,buf,req)));
    assert(equal ==> l.buffered==r.buffered+m);
    assert(r.buffered.len()<=buf.len());
}

pub open spec fn world<S,A,C,D,P>(owner:Address,cap:nat,net:skew::Public<S,A,C,P>,
    after:j::World<(S,p::State),D,P,skew::Probe,A>)->j::World<(S,p::State),Phase<C,D>,P,skew::Probe,A> {
    |state:(S,p::State),req:skew::Probe,action:A,phase:Phase<C,D>| match phase {
        Phase::During(c) | Phase::Admit(c)=>{
            let (s,public)=net(state.0,action,c);
            let admit=phase is Admit;
            let tick=p::Tick{writer_done:admit,grant:admit,close_writer:false};
            let (q,pipe)=p::advance(owner,state.1,tick,cap);
            let (next,obs)=skew::probe(owner,pipe,req);
            ((s,(q,next)),public,report(owner,obs))
        },
        Phase::After(c)=>after(state,req,action,c),
    }
}

pub open spec fn schedule<C,D>(gap:Seq<C>,admit:C,tail:Seq<D>)->Seq<Phase<C,D>> {
    gap.map_values(|c:C| Phase::During(c))+seq![Phase::Admit(admit)]
        +tail.map_values(|d:D| Phase::After(d))
}

// Evaluate the masking criterion down the later-write arm's actual path.
// The host receives public history; the environment also sees private replies.
pub open spec fn covered<S,A,C,D,P>(owner:Address,cap:nat,net:skew::Public<S,A,C,P>,
    after:j::World<(S,p::State),D,P,skew::Probe,A>,env:j::Env<P,skew::Probe>,host:j::Host<P,A>,
    state:(S,p::State),h:j::History<P>,gap:Seq<C>)->bool
    decreases gap.len(),
{
    if gap.len()==0 || env(h).is_none() {true} else {
        let cmd=env(h).unwrap();
        let (next,row)=j::advance(world(owner,cap,net,after),host,state,h,cmd,Phase::During(gap[0]));
        skew::masked(owner,state.1.1.buffered,cmd.0) &&
            covered(owner,cap,net,after,env,host,next,h.push(row),gap.skip(1))
    }
}

pub proof fn rejoin<S,A,C,D,P>(owner:Address,cap:nat,net:skew::Public<S,A,C,P>,
    after:j::World<(S,p::State),D,P,skew::Probe,A>,env:j::Env<P,skew::Probe>,host:j::Host<P,A>,
    s:S,q:e::State<()>,buf:Seq<u8>,handed:bool,h:j::History<P>,gap:Seq<C>,admit:C,tail:Seq<D>)
    requires q.0.awaiting_receipt.contains_key(addressed::key(owner)),
        buf.len()+q.0.awaiting_receipt[addressed::key(owner)].record.len()<=cap<=i32::MAX,
    ensures ({
        let m=q.0.awaiting_receipt[addressed::key(owner)].record;
        let early=(s,(addressed::poll(q,owner,true).0,skew::view(buf+m)));
        let late=(s,p::waiting(owner,q,buf,handed));
        let w=world(owner,cap,net,after);
        let tape=schedule(gap,admit,tail);
        (j::run(w,env,host,early,h,tape)==j::run(w,env,host,late,h,tape))==
            (m.len()==0 || covered(owner,cap,net,after,env,host,late,h,gap))
    }),
    decreases gap.len(),
{
    let m=q.0.awaiting_receipt[addressed::key(owner)].record;
    let early=(s,(addressed::poll(q,owner,true).0,skew::view(buf+m)));
    let late=(s,p::waiting(owner,q,buf,handed));
    let tape=schedule(gap,admit,tail);
    let w=world(owner,cap,net,after);
    j::exact_first(w,w,env,host,early,late,h,tape,tape);
    if let Some(cmd)=env(h) {
        let (ls,x)=j::advance(w,host,early,h,cmd,tape[0]);
        let (rs,y)=j::advance(w,host,late,h,cmd,tape[0]);
        if gap.len()==0 {
            assert(tape[0]==Phase::Admit(admit));
            p::backpressure(owner,q,buf,cap,handed,true,true,None);
            assert(p::advance(owner,late.1,p::Tick{writer_done:true,grant:true,close_writer:false},cap)==early.1);
            assert(ls==rs && x==y);
        } else {
            assert(tape[0]==Phase::During(gap[0]));
            assert(tape.skip(1) =~= schedule(gap.skip(1),admit,tail));
            one_probe(owner,buf,m,cmd.0);
            let (pipe,_)=skew::probe(owner,skew::view(buf),cmd.0);
            if x==y {
                assert(rs.1==p::waiting(owner,q,pipe.buffered,handed));
                assert(ls.1==(addressed::poll(q,owner,true).0,skew::view(pipe.buffered+m)));
                rejoin(owner,cap,net,after,env,host,rs.0,q,pipe.buffered,handed,h.push(y),
                    gap.skip(1),admit,tail);
                j::exact_first(w,w,env,host,ls,rs,h.push(y),tape.skip(1),tape.skip(1));
            }
        }
    }
}
}

use crate::release_probability as release;

verus! {
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(D)]
#[verifier::reject_recursive_types(P)]
pub struct Case<S,A,C,D,P> {
    pub owner:Address, pub cap:nat, pub net:skew::Public<S,A,C,P>,
    pub after:j::World<(S,p::State),D,P,skew::Probe,A>,
    pub env:j::Env<P,skew::Probe>, pub host:j::Host<P,A>, pub test:j::Test<P>,
    pub s:S, pub q:e::State<()>, pub buf:Seq<u8>, pub handed:bool, pub done:bool,
    pub h:j::History<P>, pub gap:Seq<C>, pub admit:C, pub tail:Seq<D>, pub mass:nat,
}

pub open spec fn qualified<S,A,C,D,P>(c:Case<S,A,C,D,P>)->bool {
    c.q.0.awaiting_receipt.contains_key(addressed::key(c.owner)) && c.buf.len()<=c.cap<=i32::MAX
}

pub open spec fn outcome<S,A,C,D,P>(c:Case<S,A,C,D,P>,grant:bool)->j::History<P> {
    let tick=p::Tick{writer_done:c.done,grant,close_writer:false};
    let next=p::advance(c.owner,p::waiting(c.owner,c.q,c.buf,c.handed),tick,c.cap);
    j::run(world(c.owner,c.cap,c.net,c.after),c.env,c.host,(c.s,next),c.h,schedule(c.gap,c.admit,c.tail))
}

pub open spec fn exposed<S,A,C,D,P>(c:Case<S,A,C,D,P>)->bool {
    let record=c.q.0.awaiting_receipt[addressed::key(c.owner)].record;
    let late=(c.s,p::waiting(c.owner,c.q,c.buf,c.handed || c.done));
    (c.handed || c.done) && record.len()>0 && c.buf.len()+record.len()<=c.cap &&
        !covered(c.owner,c.cap,c.net,c.after,c.env,c.host,late,c.h,c.gap)
}

pub proof fn full_history<S,A,C,D,P>(c:Case<S,A,C,D,P>)
    requires qualified(c),
    ensures (outcome(c,true)!=outcome(c,false))==exposed(c),
{
    release::release_ticket(c.owner,c.q,c.buf,c.cap,c.handed,c.done,0,1);
    release::release_ticket(c.owner,c.q,c.buf,c.cap,c.handed,c.done,1,1);
    let record=c.q.0.awaiting_receipt[addressed::key(c.owner)].record;
    if (c.handed || c.done) && c.buf.len()+record.len()<=c.cap {
        rejoin(c.owner,c.cap,c.net,c.after,c.env,c.host,c.s,c.q,c.buf,c.handed || c.done,c.h,
            c.gap,c.admit,c.tail);
    }
}

pub open spec fn votes<S,A,C,D,P>(c:Case<S,A,C,D,P>,n:nat,grant_mass:nat)->nat {
    release::count(n,grant_mass,|grant:bool| (c.test)(outcome(c,grant)))
}

pub type Cases<S,A,C,D,P> = Seq<(Case<S,A,C,D,P>,nat)>;
pub open spec fn weighted<X>(rows:Seq<(X,nat)>,score:spec_fn(X)->nat)->nat
    decreases rows.len(),
{
    if rows.len()==0 {0} else {rows[0].1*score(rows[0].0)+weighted(rows.drop_first(),score)}
}

// The real probability may depend on the setup. One public midpoint coin
// is used in every setup. Only reached, distinguishable schedules contribute.
pub proof fn exposure_bound<S,A,C,D,P>(rows:Cases<S,A,C,D,P>,low:nat,high:nat,n:nat)
    requires n>0, low<=high<=n,
        forall|i:int| 0<=i<rows.len() ==> {
            let c=(#[trigger] rows[i]).0;
            qualified(c) && low<=c.mass<=high
        },
    ensures ({
        let actual=weighted(rows,|c:Case<S,A,C,D,P>| votes(c,n,c.mass));
        let ideal=weighted(rows,|c:Case<S,A,C,D,P>| votes(c,2*n,low+high));
        let cost=weighted(rows,|c:Case<S,A,C,D,P>| if exposed(c) {(high-low) as nat} else {0nat});
        &&& 2*actual<=ideal+cost && ideal<=2*actual+cost
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let (c,w)=rows[0];
        full_history(c);
        let pick=|grant:bool| (c.test)(outcome(c,grant));
        release::midpoint_test(low,c.mass,high,n,pick);
        let x=votes(c,n,c.mass);
        let y=votes(c,2*n,low+high);
        let z=if exposed(c) {(high-low) as nat} else {0nat};
        assert(2*x<=y+z && y<=2*x+z);
        assert(2*(w*x)<=w*y+w*z && w*y<=2*(w*x)+w*z) by(nonlinear_arith)
            requires 2*x<=y+z, y<=2*x+z, w>=0;
        let rest=rows.drop_first();
        assert forall|i:int| 0<=i<rest.len() implies {
            let c=(#[trigger] rest[i]).0;
            qualified(c) && low<=c.mass<=high
        } by {assert(rest[i]==rows[i+1]);}
        exposure_bound(rest,low,high,n);
    }
}
}
