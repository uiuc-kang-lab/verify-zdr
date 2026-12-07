//! Exact delivery-ticket coverage inside the joint public/private game.
use crate::{addressed::{self,Address},addressed_delivery as d,delivery_window::{contains,Window},experiment as e,joint as j};
use vstd::prelude::*;

verus! {

// The transport receives the host action and this arm's coin. Its bool is
// protected readiness. The environment separately selects the private port.
pub type Transport<S,A,C,P> = spec_fn(S,A,C)->(S,P,bool);
pub type State<S> = (S,e::State<()>,nat);
pub open spec fn arm<S,A,C,P>(net:Transport<S,A,C,P>,owner:Address,ticket:Option<nat>)
    -> j::World<State<S>,C,P,Option<Address>,A>
{
    |st:State<S>,port:Option<Address>,action:A,coin:C| {
        let (next,public,ready)=net(st.0,action,coin);
        let (q,_,rows)=match port {
            None=>(st.1,(),seq![]),
            Some(a)=>match ticket {
                None=>addressed::poll(st.1,a,a==owner && ready),
                Some(k)=>{let x=d::scheduled(owner,(0,k))((st.1,st.2),ready,a,((),())); (x.0.0,(),x.2)}
            }
        };
        ((next,q,st.2+1),public,rows)
    }
}

pub open spec fn coverage<S,A,C,P>(owner:Address,ln:Transport<S,A,C,P>,rn:Transport<S,A,C,P>,
    env:j::Env<P,Option<Address>>,host:j::Host<P,A>,l:State<S>,r:State<S>,
    h:j::History<P>,lc:Seq<C>,rc:Seq<C>)->Window decreases lc.len(),
{
    if lc.len()==0 || rc.len()==0 || env(h).is_none() {
        Window{low:0,high:r.2+lc.len()+1}
    } else {
        let cmd=env(h).unwrap();
        let (next,x)=j::advance(arm(ln,owner,None),host,l,h,cmd,lc[0]);
        // Enabled and withheld are the only possible right transitions at
        // this round. Neither exposes the ticket to the transport backend.
        let (on,y)=j::advance(arm(rn,owner,Some(0)),host,r,h,cmd,rc[0]);
        let (off,z)=j::advance(arm(rn,owner,Some(r.2+1)),host,r,h,cmd,rc[0]);
        if x!=y && x!=z { Window{low:0,high:0} }
        else {
            let tail=coverage(owner,ln,rn,env,host,next,if x==y {on} else {off},
                              h.push(x),lc.skip(1),rc.skip(1));
            Window{
                low:if x!=y && tail.low<r.2+1 {r.2+1} else {tail.low},
                high:if x!=z && r.2+1<tail.high {r.2+1} else {tail.high},
            }
        }
    }
}

pub proof fn exact<S,A,C,P>(owner:Address,ln:Transport<S,A,C,P>,rn:Transport<S,A,C,P>,
    env:j::Env<P,Option<Address>>,host:j::Host<P,A>,l:State<S>,r:State<S>,
    h:j::History<P>,lc:Seq<C>,rc:Seq<C>,k:nat)
    requires lc.len()==rc.len(), k<=r.2+lc.len(),
    ensures contains(coverage(owner,ln,rn,env,host,l,r,h,lc,rc),k)==
        (j::run(arm(ln,owner,None),env,host,l,h,lc)==j::run(arm(rn,owner,Some(k)),env,host,r,h,rc)),
    decreases lc.len(),
{
    let left=arm(ln,owner,None);let right=arm(rn,owner,Some(k));
    j::exact_first(left,right,env,host,l,r,h,lc,rc);
    if lc.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        let (next,x)=j::advance(left,host,l,h,cmd,lc[0]);
        let (actual,row)=j::advance(right,host,r,h,cmd,rc[0]);
        let (on,y)=j::advance(arm(rn,owner,Some(0)),host,r,h,cmd,rc[0]);
        let (off,z)=j::advance(arm(rn,owner,Some(r.2+1)),host,r,h,cmd,rc[0]);
        assert((actual,row)==if k<=r.2 {(on,y)} else {(off,z)});
        if let Some(a)=cmd.0 {
            let ready=rn(r.0,host(j::host_history(h),cmd.1),rc[0]).2;
            d::authorization(owner,(0,0),(r.1,r.2),a,ready);
            d::authorization(owner,(0,r.2+1),(r.1,r.2),a,ready);
            assert(z.private.len()==0);
            assert(y.private.len()==0 ==> on.1==r.1);
        }
        assert(y==z ==> on==off);
        if x==row {
            let a=lc.skip(1);let b=rc.skip(1);let path=h.push(x);
            exact(owner,ln,rn,env,host,next,actual,path,a,b,k);
            j::exact_first(left,right,env,host,next,actual,path,a,b);
        }
    }
}
}

verus! {
// The first public return selects the addressed poll. Receiving the private
// reply makes the environment send a new public signal. A later public
// mismatch then eliminates even tickets that matched the private reply.
pub proof fn after_delivery(owner:Address,q:e::State<()>,different:bool)
    requires q.0.awaiting_receipt.contains_key(addressed::key(owner)),
    ensures ({
        let env:j::Env<u8,Option<Address>>=|h:j::History<u8>| {
            let poll=if h.len()==1 && h[0].public==7 {Some(owner)} else {None};
            Some((poll,if h.len()==2 && h[1].private.len()>0 {seq![1u8]} else {seq![]}))
        };
        let host:j::Host<u8,bool>=|_:j::HostHistory<u8>,signal:j::Bytes|signal.len()>0;
        let ln:Transport<(),bool,(),u8>=|_:(),signal:bool,_:()|((),if signal {9u8} else {7u8},true);
        let rn:Transport<(),bool,(),u8>=|_:(),signal:bool,_:()|((),if signal && different {8u8}
                                                                      else if signal {9u8} else {7u8},true);
        let v=coverage(owner,ln,rn,env,host,((),q,0),((),q,0),seq![],seq![(),(),()],seq![(),(),()]);
        &&& forall|k:nat| k<=3 ==> (#[trigger] contains(v,k))==(!different && k<=1)
    }),
{
    reveal_with_fuel(coverage,4);
}

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(P)]
pub struct Setup<S,A,C,P> {
    pub owner:Address,pub left:Transport<S,A,C,P>,pub right:Transport<S,A,C,P>,
    pub env:j::Env<P,Option<Address>>,pub host:j::Host<P,A>,pub test:j::Test<P>,
    pub ls:State<S>,pub rs:State<S>,pub lc:Seq<C>,pub rc:Seq<C>,
}

pub open spec fn window<S,A,C,P>(s:Setup<S,A,C,P>)->Window {
    coverage(s.owner,s.left,s.right,s.env,s.host,s.ls,s.rs,seq![],s.lc,s.rc)
}

pub open spec fn tested<S,A,C,P>(s:Setup<S,A,C,P>,k:nat,left:bool)->bool {
    if left {(s.test)(j::run(arm(s.left,s.owner,None),s.env,s.host,s.ls,seq![],s.lc))}
    else {(s.test)(j::run(arm(s.right,s.owner,Some(k)),s.env,s.host,s.rs,seq![],s.rc))}
}

pub open spec fn width(v:Window,n:nat)->nat {
    let top=if n<v.high {n} else {v.high};
    if v.low<top {(top-v.low) as nat} else {0}
}

pub proof fn stopped_test<S,A,C,P>(s:Setup<S,A,C,P>,n:nat)
    requires s.lc.len()==s.rc.len(),s.rs.2==0,n<=s.lc.len()+1,
    ensures ({
        let x=crate::delivery_window::tally(|k:nat|tested(s,k,true),n);
        let y=crate::delivery_window::tally(|k:nat|tested(s,k,false),n);
        let same=width(window(s),n);
        &&& x+same<=y+n && y+same<=x+n
    }),
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;
        stopped_test(s,k);
        exact(s.owner,s.left,s.right,s.env,s.host,s.ls,s.rs,seq![],s.lc,s.rc,k);
        assert(contains(window(s),k) ==> tested(s,k,true)==tested(s,k,false));
    }
}
}

verus! {
// Each row fixes the environment, test, coupled initial states and tapes
// before an independent ticket is sampled. Weights need not be uniform.
pub type Law<S,A,C,P> = Seq<(Setup<S,A,C,P>,nat)>;
pub open spec fn total<S,A,C,P>(rows:Law<S,A,C,P>,f:spec_fn(Setup<S,A,C,P>)->nat)->nat
    decreases rows.len(),
{
    if rows.len()==0 {0} else {rows[0].1*f(rows[0].0)+total(rows.drop_first(),f)}
}
pub open spec fn accepts<S,A,C,P>(s:Setup<S,A,C,P>,n:nat,left:bool)->nat {
    crate::delivery_window::tally(|k:nat|tested(s,k,left),n)
}
pub proof fn weighted_test<S,A,C,P>(rows:Law<S,A,C,P>,b:nat)
    requires forall|i:int| 0<=i<rows.len() ==> {
        let s=(#[trigger] rows[i]).0;
        s.lc.len()==b && s.rc.len()==b && s.rs.2==0
    },
    ensures ({
        let n=b+1;
        let x=total(rows,|s|accepts(s,n,true));
        let y=total(rows,|s|accepts(s,n,false));
        let matched=total(rows,|s|width(window(s),n));
        let all=total(rows,|_|n);
        &&& x+matched<=y+all && y+matched<=x+all
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let (s,weight)=rows[0]; let n=b+1;
        stopped_test(s,n);
        let x=accepts(s,n,true);let y=accepts(s,n,false);let m=width(window(s),n);
        assert(weight*x+weight*m<=weight*y+weight*n && weight*y+weight*m<=weight*x+weight*n)
            by(nonlinear_arith) requires x+m<=y+n,y+m<=x+n;
        let tail=rows.drop_first();
        assert forall|i:int| 0<=i<tail.len() implies {
            let v=(#[trigger] tail[i]).0;
            v.lc.len()==b && v.rc.len()==b && v.rs.2==0
        } by {assert(tail[i]==rows[i+1]);}
        weighted_test(tail,b);
    }
}
}

verus! {
// Counterfactual status polls along a fixed replay of public socket returns.
// The pipe is full at every return through EOF. At the next cut a positive
// private byte count establishes availability. Candidate writer readiness
// before EOF is arbitrary. P carries the complete common public observation.
pub struct Probe<P> { pub public:P,pub writer_ready:bool }
pub open spec fn probe_net<P>(last:nat,reference:bool)->Transport<nat,(),Probe<P>,P> {
    |i:nat,_:(),c:Probe<P>| (i+1,c.public,if reference {i==last} else {c.writer_ready})
}
pub open spec fn probe_window<P>(owner:Address,q:e::State<()>,i:nat,last:nat,
    h:j::History<P>,tape:Seq<Probe<P>>)->Window {
    coverage(owner,probe_net(last,true),probe_net(last,false),
        |_:j::History<P>|Some((Some(owner),seq![])),|_:j::HostHistory<P>,_:j::Bytes|(),
        (i,q,i),(i,q,i),h,tape,tape)
}
// The owner cannot observe private bytes while the pipe is full. Each
// earlier ideal poll that could deliver eliminates its own and all lower
// thresholds. A public gate may suppress any subset of these attempts.
pub open spec fn floor<P>(i:nat,tape:Seq<Probe<P>>)->nat decreases tape.len() {
    if tape.len()<=1 {0} else {
        let tail=floor(i+1,tape.skip(1));
        if tape[0].writer_ready && tail<i+1 {i+1} else {tail}
    }
}
pub proof fn full_pipe_cuts<P>(owner:Address,q:e::State<()>,i:nat,last:nat,
    h:j::History<P>,tape:Seq<Probe<P>>)
    requires q.0.awaiting_receipt.contains_key(addressed::key(owner)),
        i<=last, tape.len()+i==last+1,
        tape.last().writer_ready,

    ensures ({
        let v=probe_window(owner,q,i,last,h,tape);
        &&& v.high==last+1
        &&& v.low==floor(i,tape)
    }),
    decreases tape.len(),
{
    let env:j::Env<P,Option<Address>>=|_:j::History<P>|Some((Some(owner),seq![]));
    let host:j::Host<P,()>=|_:j::HostHistory<P>,_:j::Bytes|();
    let cmd=env(h).unwrap();
    let ln=probe_net(last,true);let rn=probe_net(last,false);
    let st=(i,q,i);
    let (next,x)=j::advance(arm(ln,owner,None),host,st,h,cmd,tape[0]);
    let (on,y)=j::advance(arm(rn,owner,Some(0)),host,st,h,cmd,tape[0]);
    let (off,z)=j::advance(arm(rn,owner,Some(i+1)),host,st,h,cmd,tape[0]);
    d::authorization(owner,(0,0),(q,i),owner,tape[0].writer_ready);
    d::authorization(owner,(0,i+1),(q,i),owner,tape[0].writer_ready);
    assert(z.private.len()==0);
    let rest=tape.skip(1);
    if i<last {
        assert(rest.last()==tape.last());
        assert(x==z && (x==y)==!tape[0].writer_ready);
        full_pipe_cuts(owner,q,i+1,last,h.push(x),rest);
    } else {
        assert(tape[0]==tape.last());
        assert(x==y && x!=z);
        assert(coverage(owner,ln,rn,env,host,next,on,h.push(x),rest,rest).high==last+2);
    }
}

pub proof fn eof_floor<P>(i:nat,tape:Seq<Probe<P>>)
    requires tape.len()>=2,tape[tape.len()-2].writer_ready,
    ensures floor(i,tape)==i+tape.len()-1,
    decreases tape.len(),
{
    let rest=tape.skip(1);
    if rest.len()>1 {assert(rest[rest.len()-2]==tape[tape.len()-2]); eof_floor(i+1,rest);}
    else { assert(tape[0].writer_ready); assert(floor(i+1,rest)==0); }
}

pub proof fn gated_floor<P>(i:nat,tape:Seq<Probe<P>>)
    requires forall|j:int| 0<=j<tape.len()-1 ==> !(#[trigger] tape[j]).writer_ready,
    ensures floor(i,tape)==0,
    decreases tape.len(),
{
    if tape.len()>1 {
        let rest=tape.skip(1);
        assert forall|j:int| 0<=j<rest.len()-1 implies !(#[trigger] rest[j]).writer_ready
            by {assert(rest[j]==tape[j+1]);}
        gated_floor(i+1,rest);
    }
}
}
