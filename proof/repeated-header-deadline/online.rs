use vstd::prelude::*;
use crate::{joint as j,stopped_reading as reading,stopped_tester as tester,stopped_cuts as cuts};

verus! {
pub type Bytes=Seq<u8>;
pub type View=crate::word_shape::View;
pub type Show<P>=spec_fn(P)->View;
pub type Point<F,M,P>=((F,M),j::History<P>);
#[verifier::reject_recursive_types(F)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(D)]
#[verifier::reject_recursive_types(L)]
pub struct Machine<F,M,K,T,P,U,A,D,L>{
    pub host:j::Host<P,A>,pub propose:j::Propose<M,A,T,D>,pub func:j::Functionality<F,U,A,D,K,L>,
    pub publish:j::Publish<M,A,D,L,T,P>,pub show:Show<P>,
}
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(U)]
pub struct Phase<K,T,P,U>{pub env:j::Env<P,U>,pub tape:Seq<(K,T)>}
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(U)]
pub struct Arm<K,T,P,U>{pub x:u8,pub y:u8,pub mark:bool,pub head:Phase<K,T,P,U>,pub rest:Phase<K,T,P,U>}
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(U)]
pub struct Trial<K,T,P,U>{pub address:j::Address,pub k:int,pub stop:bool,pub left:Arm<K,T,P,U>,pub right:Arm<K,T,P,U>}

pub open spec fn world<F,M,K,T,P,U,A,D,L>(m:Machine<F,M,K,T,P,U,A,D,L>)->j::World<(F,M),(K,T),P,U,A>{
    j::ideal(m.propose,m.func,m.publish)
}
pub open spec fn step<F,M,K,T,P,U,A,D,L>(m:Machine<F,M,K,T,P,U,A,D,L>,s:Point<F,M,P>,
    cmd:(U,Bytes),coins:(K,T))->Point<F,M,P>{
    let q=j::advance(world(m),m.host,s.0,s.1,cmd,coins);(q.0,s.1.push(q.1))
}
pub open spec fn run_to<S,C,P,U,A>(w:j::World<S,C,P,U,A>,host:j::Host<P,A>,s:(S,j::History<P>),
    env:j::Env<P,U>,t:Seq<C>)->(S,j::History<P>) decreases t.len(){
    if t.len()==0 || env(s.1).is_none(){s}else{
        let a=j::advance(w,host,s.0,s.1,env(s.1).unwrap(),t[0]);
        run_to(w,host,(a.0,s.1.push(a.1)),env,t.skip(1))
    }
}
pub proof fn original_run<S,C,P,U,A>(w:j::World<S,C,P,U,A>,host:j::Host<P,A>,s:(S,j::History<P>),
    env:j::Env<P,U>,t:Seq<C>)
    ensures run_to(w,host,s,env,t).1==j::run(w,env,host,s.0,s.1,t),decreases t.len(),
{
    if t.len()>0 && env(s.1).is_some(){
        let a=j::advance(w,host,s.0,s.1,env(s.1).unwrap(),t[0]);
        original_run(w,host,(a.0,s.1.push(a.1)),env,t.skip(1));
    }
}
pub open spec fn end<F,M,K,T,P,U,A,D,L>(m:Machine<F,M,K,T,P,U,A,D,L>,s:Point<F,M,P>,
    env:j::Env<P,U>,t:Seq<(K,T)>)->Point<F,M,P>{
    run_to(world(m),m.host,s,env,t)
}
pub proof fn original<F,M,K,T,P,U,A,D,L>(m:Machine<F,M,K,T,P,U,A,D,L>,s:Point<F,M,P>,env:j::Env<P,U>,t:Seq<(K,T)>)
    ensures end(m,s,env,t).1==j::run(world(m),env,m.host,s.0,s.1,t),s.1.is_prefix_of(end(m,s,env,t).1),
    decreases t.len(),
{
    if t.len()>0 && env(s.1).is_some(){
        let n=step(m,s,env(s.1).unwrap(),t[0]);original(m,n,env,t.skip(1));
        let h=end(m,n,env,t.skip(1)).1;
        assert forall|i:int|0<=i<s.1.len() implies #[trigger] h[i]==s.1[i] by{assert(n.1[i]==s.1[i]);}
    }
}
pub open spec fn release<F,M,K,T,P,U,A,D,L>(m:Machine<F,M,K,T,P,U,A,D,L>,s:Point<F,M,P>,cmd:(U,Bytes),c:(K,T))->L {
    let a=(m.host)(j::host_history(s.1),cmd.1);
    (m.func)(s.0.0,cmd.0,a,(m.propose)(s.0.1,a,c.1),c.0).1
}
/// Compare only actual inputs to the common public strategy. Private commands,
/// contents and replies may differ. No public outputs are assumed equal.
pub open spec fn shared<F,M,K,T,P,U,A,D,L>(m:Machine<F,M,K,T,P,U,A,D,L>,s:Point<F,M,P>,z:Point<F,M,P>,
    e:j::Env<P,U>,f:j::Env<P,U>,t:Seq<(K,T)>,u:Seq<(K,T)>)->bool decreases t.len(){
    if t.len()==0 || e(s.1).is_none(){u.len()==0 || f(z.1).is_none()}
    else if u.len()==0 || f(z.1).is_none(){false}
    else {
        let a=e(s.1).unwrap();let b=f(z.1).unwrap();
        &&& a.1==b.1 && t[0].1==u[0].1 && release(m,s,a,t[0])==release(m,z,b,u[0])
        &&& shared(m,step(m,s,a,t[0]),step(m,z,b,u[0]),e,f,t.skip(1),u.skip(1))
    }
}
pub proof fn stopped_inputs<F,M,K,T,P,U,A,D,L>(m:Machine<F,M,K,T,P,U,A,D,L>,s:Point<F,M,P>,z:Point<F,M,P>,
    e:j::Env<P,U>,f:j::Env<P,U>,t:Seq<(K,T)>,u:Seq<(K,T)>)
    requires s.0.1==z.0.1,j::host_history(s.1)==j::host_history(z.1),shared(m,s,z,e,f,t,u),
    ensures end(m,s,e,t).0.1==end(m,z,f,u).0.1,j::host_history(end(m,s,e,t).1)==j::host_history(end(m,z,f,u).1),
    decreases t.len(),
{
    if t.len()>0 && e(s.1).is_some(){
        let a=e(s.1).unwrap();let b=f(z.1).unwrap();
        let l=step(m,s,a,t[0]);let r=step(m,z,b,u[0]);
        assert(j::host_history(l.1) =~= j::host_history(s.1).push((a.1,l.1.last().public)));
        assert(j::host_history(r.1) =~= j::host_history(z.1).push((b.1,r.1.last().public)));
        stopped_inputs(m,l,r,e,f,t.skip(1),u.skip(1));
    }
}
pub open spec fn directed<P>(h:j::HostHistory<P>,addr:j::Address,show:Show<P>)->Bytes decreases h.len(){
    if h.len()==0{Seq::empty()}else{let v=show(h.last().1);
        directed(h.drop_last(),addr,show)+if v.0==addr{v.1}else{Seq::empty()}}
}
pub proof fn retained<P>(a:j::History<P>,b:j::History<P>,addr:j::Address,show:Show<P>)
    requires a.is_prefix_of(b),
    ensures directed(j::host_history(a),addr,show).is_prefix_of(directed(j::host_history(b),addr,show)),
    decreases b.len()-a.len(),
{
    if b.len()==a.len(){assert(a =~= b);}else{
        let c=b.drop_last();assert(a.is_prefix_of(c));retained(a,c,addr,show);
        assert(j::host_history(b).drop_last() =~= j::host_history(c));
        let x=directed(j::host_history(a),addr,show);let y=directed(j::host_history(c),addr,show);
        let z=directed(j::host_history(b),addr,show);
        assert forall|i:int|0<=i<x.len() implies #[trigger] z[i]==x[i] by{assert(z[i]==y[i]);}
    }
}
pub open spec fn run_phase<F,M,K,T,P,U,A,D,L>(m:Machine<F,M,K,T,P,U,A,D,L>,s:Point<F,M,P>,a:Phase<K,T,P,U>)->Point<F,M,P>{
    end(m,s,a.env,a.tape)
}
pub open spec fn finish<F,M,K,T,P,U,A,D,L>(m:Machine<F,M,K,T,P,U,A,D,L>,s:Point<F,M,P>,a:Arm<K,T,P,U>)->Point<F,M,P>{
    run_phase(m,run_phase(m,s,a.head),a.rest)
}
pub open spec fn offset(p:Bytes,mark:bool)->Option<usize>{
    if mark && p.len()<=usize::MAX{Some(p.len() as usize)}else{None}
}
pub open spec fn ballot<F,M,K,T,P,U,A,D,L>(m:Machine<F,M,K,T,P,U,A,D,L>,s:Point<F,M,P>,addr:j::Address,k:int,a:Arm<K,T,P,U>)->bool{
    let p=directed(j::host_history(run_phase(m,s,a.head).1),addr,m.show);
    let w=directed(j::host_history(finish(m,s,a).1),addr,m.show);
    reading::vote(a.x,a.y,k,tester::at_cut(w,offset(p,a.mark),k))
}
pub open spec fn clean<F,M,K,T,P,U,A,D,L>(m:Machine<F,M,K,T,P,U,A,D,L>,s:Point<F,M,P>,v:Trial<K,T,P,U>)->bool{
    let a=v.left;let b=v.right;
    !a.mark || !b.mark || (
       0<=v.k<=4 && a.x<32 && b.x<32
       && cuts::header(cuts::third(a.x,a.y)).take(v.k)!=cuts::header(cuts::third(b.x,b.y)).take(v.k)
       && shared(m,s,s,a.head.env,b.head.env,a.head.tape,b.head.tape))
}
pub proof fn reading_at(p:Bytes,w:Bytes,k:int)
    requires p.is_prefix_of(w),
    ensures tester::at_cut(w,offset(p,true),k).early==tester::at_cut(p,offset(p,true),k).early,
{
    if 88<=p.len()<=usize::MAX {
        assert(w.subrange(88,p.len() as int) =~= p.subrange(88,p.len() as int));
    }
}
pub proof fn exclusive<F,M,K,T,P,U,A,D,L>(m:Machine<F,M,K,T,P,U,A,D,L>,s:Point<F,M,P>,v:Trial<K,T,P,U>)
    requires clean(m,s,v),ensures !(ballot(m,s,v.address,v.k,v.left)&&ballot(m,s,v.address,v.k,v.right)),
{
    let a=v.left;let b=v.right;
    if a.mark && b.mark{
        stopped_inputs(m,s,s,a.head.env,b.head.env,a.head.tape,b.head.tape);
        let ca=run_phase(m,s,a.head);let cb=run_phase(m,s,b.head);
        let fa=finish(m,s,a);let fb=finish(m,s,b);
        original(m,ca,a.rest.env,a.rest.tape);original(m,cb,b.rest.env,b.rest.tape);
        retained(ca.1,fa.1,v.address,m.show);retained(cb.1,fb.1,v.address,m.show);
        let p=directed(j::host_history(ca.1),v.address,m.show);
        reading_at(p,directed(j::host_history(fa.1),v.address,m.show),v.k);
        reading_at(p,directed(j::host_history(fb.1),v.address,m.show),v.k);
    }
}
}
