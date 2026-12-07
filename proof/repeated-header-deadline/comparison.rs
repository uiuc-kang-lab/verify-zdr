use vstd::prelude::*;
use crate::{online::*,experiment as ex,tail,joint as j,stopped_reading as reading,stopped_tester as tester};
verus! {
pub struct Menu{pub addr:j::Address,pub left:(u8,u8),pub right:(u8,u8),pub k:int}
/// All roles use the same environment's menu, stopping rule, public mark and
/// two phase callbacks. Only the functionality, machine and coins can change.
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(U)]
pub struct Protocol<P,U>{
    pub menu:spec_fn(nat,j::History<P>)->Menu,
    pub stop:spec_fn(nat,j::History<P>)->bool,
    pub mark:spec_fn(j::Address,j::HostHistory<P>)->bool,
    pub head_limit:spec_fn(nat,j::HostHistory<P>)->nat,
    pub rest_limit:spec_fn(nat,j::HostHistory<P>)->nat,
    pub head:spec_fn(nat,j::Address,(u8,u8))->j::Env<P,U>,
    pub rest:spec_fn(nat,j::Address,(u8,u8))->j::Env<P,U>,
}
pub type Coins<K,T>=spec_fn(nat)->(K,T);
pub type Draws<K,T>=spec_fn(nat,nat,bool)->(Coins<K,T>,Coins<K,T>);
pub open spec fn gated<P,U>(e:j::Env<P,U>,addr:j::Address,mark:spec_fn(j::Address,j::HostHistory<P>)->bool)->j::Env<P,U>{
    |h:j::History<P>| if mark(addr,j::host_history(h)){None}else{e(h)}
}
pub type St<S,P>=(S,j::History<P>);
pub open spec fn prepare<S,K,T,P,U,A>(w:j::World<S,(K,T),P,U,A>,host:j::Host<P,A>,p:Protocol<P,U>,s:St<S,P>,
    tape:Draws<K,T>,d:nat,i:nat,bit:bool)->Arm<K,T,P,U>{
    let v=(p.menu)(d,s.1);let xy=if bit{v.right}else{v.left};
    let e=gated((p.head)(d,v.addr,xy),v.addr,p.mark);let f=(p.rest)(d,v.addr,xy);let c=tape(d,i,bit);
    let before=Seq::new((p.head_limit)(d,j::host_history(s.1)),|i:int|(c.0)(i as nat));
    let mid=run_to(w,host,s,e,before);
    let after=Seq::new((p.rest_limit)(d,j::host_history(mid.1)),|i:int|(c.1)(i as nat));
    Arm{x:xy.0,y:xy.1,mark:(p.mark)(v.addr,j::host_history(mid.1)),
        head:Phase{env:e,tape:before},rest:Phase{env:f,tape:after}}
}
/// A published mark stops the phase at its first reached activation. The
/// future coin tape cannot choose how many activations have been observed.
pub proof fn before_first<S,C,P,U,A>(w:j::World<S,C,P,U,A>,host:j::Host<P,A>,s:St<S,P>,
    input:j::Env<P,U>,addr:j::Address,mark:spec_fn(j::Address,j::HostHistory<P>)->bool,t:Seq<C>)
    ensures ({
        let env=gated(input,addr,mark);let h=run_to(w,host,s,env,t).1;
        &&& s.1.is_prefix_of(h)
        &&& forall|i:int|s.1.len()<=i<h.len() ==> !mark(addr,j::host_history(#[trigger] h.take(i)))
    }),decreases t.len(),
{
    let env=gated(input,addr,mark);
    if t.len()>0 && env(s.1).is_some(){
        let a=j::advance(w,host,s.0,s.1,env(s.1).unwrap(),t[0]);
        let n=(a.0,s.1.push(a.1));
        before_first(w,host,n,input,addr,mark,t.skip(1));
        let h=run_to(w,host,n,env,t.skip(1)).1;
        assert forall|i:int|0<=i<s.1.len() implies #[trigger] h[i]==s.1[i] by{assert(h[i]==n.1[i]);}
        assert(h.take(s.1.len() as int) =~= s.1);
        assert forall|i:int|s.1.len()<=i<h.len() implies !mark(addr,j::host_history(#[trigger] h.take(i))) by{
            if i>s.1.len(){assert(i>=n.1.len());}
        }
    }
}
pub open spec fn phases<S,K,T,P,U,A>(w:j::World<S,(K,T),P,U,A>,host:j::Host<P,A>,s:St<S,P>,a:Arm<K,T,P,U>)
    ->(St<S,P>,St<S,P>){
    let cut=run_to(w,host,s,a.head.env,a.head.tape);
    (cut,run_to(w,host,cut,a.rest.env,a.rest.tape))
}
pub open spec fn previous<S,K,T,P,U,A>(w:j::World<S,(K,T),P,U,A>,host:j::Host<P,A>,p:Protocol<P,U>,seed:St<S,P>,
    tape:Draws<K,T>,d:nat,i:nat)->St<S,P> decreases d{
    if d==0{seed}else{
        let level=(d-1) as nat;let z=previous(w,host,p,seed,tape,level,i/2);
        phases(w,host,z,prepare(w,host,p,z,tape,level,i/2,i%2==1)).1
    }
}
pub open spec fn generated<S,K,T,P,U,A>(w:j::World<S,(K,T),P,U,A>,host:j::Host<P,A>,p:Protocol<P,U>,
    seed:St<S,P>,tape:Draws<K,T>)->ex::Plan<K,T,P,U>{
    |d:nat,i:nat|{
        let s=previous(w,host,p,seed,tape,d,i);let menu=(p.menu)(d,s.1);
        Trial{address:menu.addr,k:menu.k,stop:(p.stop)(d,s.1),
            left:prepare(w,host,p,s,tape,d,i,false),right:prepare(w,host,p,s,tape,d,i,true)}
    }
}
pub proof fn same_state<F,M,K,T,P,U,A,D,L>(m:Machine<F,M,K,T,P,U,A,D,L>,p:Protocol<P,U>,seed:Point<F,M,P>,
    tape:Draws<K,T>,d:nat,i:nat)
    ensures ex::start(m,seed,generated(world(m),m.host,p,seed,tape),d,i)==previous(world(m),m.host,p,seed,tape,d,i),
    decreases d,
{
    if d>0{
        same_state(m,p,seed,tape,(d-1) as nat,i/2);
        let plan=generated(world(m),m.host,p,seed,tape);
        let s=previous(world(m),m.host,p,seed,tape,(d-1) as nat,i/2);
        assert(ex::arm(plan((d-1) as nat,i/2),i%2==1)==prepare(world(m),m.host,p,s,tape,(d-1) as nat,i/2,i%2==1));
    }
}
pub open spec fn recorded<S,K,T,P,U,A>(w:j::World<S,(K,T),P,U,A>,host:j::Host<P,A>,s:St<S,P>,
    show:Show<P>,v:Trial<K,T,P,U>,b:bool)->bool{
    let a=ex::arm(v,b);let points=phases(w,host,s,a);
    let cut=directed(j::host_history(points.0.1),v.address,show);
    let word=directed(j::host_history(points.1.1),v.address,show);
    reading::vote(a.x,a.y,v.k,tester::at_cut(word,offset(cut,a.mark),v.k))
}
pub open spec fn scoring<S,K,T,P,U,A>(w:j::World<S,(K,T),P,U,A>,host:j::Host<P,A>,show:Show<P>,p:Protocol<P,U>,
    seed:St<S,P>,tape:Draws<K,T>)->tail::Policy {
    let plan=generated(w,host,p,seed,tape);
    tail::Policy{safe:|_:nat,_:nat|false,stop:|d:nat,i:nat|plan(d,i).stop,
        vote:|d:nat,i:nat,b:bool|recorded(w,host,previous(w,host,p,seed,tape,d,i),show,plan(d,i),b)}
}
pub proof fn same_scores(p:tail::Policy,v:tail::Policy,d:nat,i:nat,q:nat,m:nat)
    requires p.vote==v.vote,p.stop==v.stop,
    ensures tail::wins(p,d,i,q,m)==tail::wins(v,d,i,q,m),decreases q,
{
    if tail::live(p,d,i,q,m){
        same_scores(p,v,d+1,tail::child(i,false),(q-1) as nat,tail::need(m,(p.vote)(d,i,false)));
        same_scores(p,v,d+1,tail::child(i,true),(q-1) as nat,tail::need(m,(p.vote)(d,i,true)));
    }
}
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
pub struct Sample<S,K,T,P>{pub weight:nat,pub start:St<S,P>,pub draws:Draws<K,T>}
pub open spec fn outcome<S,K,T,P,U,A>(w:j::World<S,(K,T),P,U,A>,host:j::Host<P,A>,show:Show<P>,p:Protocol<P,U>,
    xs:Seq<Sample<S,K,T,P>>,q:nat,m:nat)->(nat,nat) decreases xs.len(){
    if xs.len()==0{(0,0)}else{
        let earlier=outcome(w,host,show,p,xs.drop_last(),q,m);let x=xs.last();
        let v=scoring(w,host,show,p,x.start,x.draws);
        (earlier.0+x.weight*tail::wins(v,0,0,q,m),earlier.1+x.weight*tail::power_two(q))
    }
}
pub open spec fn ideal_parts<F,M,K,T,P,U,A,D,L>(m:Machine<F,M,K,T,P,U,A,D,L>,p:Protocol<P,U>,xs:Seq<Sample<(F,M),K,T,P>>)
    ->Seq<ex::Part<F,M,K,T,P,U>>{
    xs.map(|_:int,x:Sample<(F,M),K,T,P>| ex::Part{weight:x.weight,initial:x.start,plan:generated(world(m),m.host,p,x.start,x.draws)})
}
pub proof fn actual<F,M,K,T,P,U,A,D,L>(machine:Machine<F,M,K,T,P,U,A,D,L>,p:Protocol<P,U>,xs:Seq<Sample<(F,M),K,T,P>>,
    q:nat,m:nat)
    ensures ({
        let n=ex::counts(machine,ideal_parts(machine,p,xs),q,m);
        outcome(world(machine),machine.host,machine.show,p,xs,q,m)==(n.yes,n.weight*tail::power_two(q))
    }),decreases xs.len(),
{
    if xs.len()>0{
        actual(machine,p,xs.drop_last(),q,m);
        let a=xs.last();let parts=ideal_parts(machine,p,xs);
        assert(parts.drop_last() =~= ideal_parts(machine,p,xs.drop_last()));
        let w=world(machine);let plan=generated(w,machine.host,p,a.start,a.draws);
        let l=ex::policy(machine,a.start,plan);let r=scoring(w,machine.host,machine.show,p,a.start,a.draws);
        assert forall|d:nat,i:nat,b:bool| #[trigger] (l.vote)(d,i,b)==(r.vote)(d,i,b) by{same_state(machine,p,a.start,a.draws,d,i);}
        assert(l.vote =~= r.vote);assert(l.stop =~= r.stop);same_scores(l,r,0,0,q,m);
        let prior=ex::counts(machine,parts.drop_last(),q,m).weight;let unit=tail::power_two(q);
        assert((prior+a.weight)*unit==prior*unit+a.weight*unit) by(nonlinear_arith);
    }
}
/// The same observer is evaluated in both original worlds. Mixture weights
/// can differ, and all unused private suffix bits remain in their denominators.
pub proof fn two_worlds<F,M,K,T,P,U,A,D,L,S,R,V>(machine:Machine<F,M,K,T,P,U,A,D,L>,p:Protocol<P,U>,
    device:j::World<S,(R,V),P,U,A>,rs:Seq<Sample<S,R,V,P>>,ideal:Seq<Sample<(F,M),K,T,P>>,q:nat,m:nat,e:nat,h:nat)
    requires h>0,
    ensures ({
        let a=outcome(device,machine.host,machine.show,p,rs,q,m);
        let b=outcome(world(machine),machine.host,machine.show,p,ideal,q,m);
        let n=ex::counts(machine,ideal_parts(machine,p,ideal),q,m);
        let cap=n.weight*tail::half_tail(q,m)+n.first_escape;
        &&& b.0<=cap && b.1==n.weight*tail::power_two(q)
        &&& a.0*b.1*h>a.1*(cap*h+e*b.1) ==> a.0*b.1*h>a.1*(b.0*h+e*b.1)
    }),
{
    actual(machine,p,ideal,q,m);ex::weighted(machine,ideal_parts(machine,p,ideal),q,m);
    let a=outcome(device,machine.host,machine.show,p,rs,q,m);
    let b=outcome(world(machine),machine.host,machine.show,p,ideal,q,m);
    let n=ex::counts(machine,ideal_parts(machine,p,ideal),q,m);let cap=n.weight*tail::half_tail(q,m)+n.first_escape;
    assert(a.1*(b.0*h+e*b.1)<=a.1*(cap*h+e*b.1)) by(nonlinear_arith) requires b.0<=cap;
}
}
