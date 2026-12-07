//! Match one charged honest challenge and its surrounding callback work.
use vstd::prelude::*;
use roster::{noise,product::rows as r,traffic,two,workers as w};
use crate::{mixed::*,work::*};
verus! {
pub proof fn registered(c:Context,p:Program,i:nat)
    requires i<p.len(),
    ensures honest(c,p).len()==p.len(),
        honest(c,p)[i as int]==worker(c,p.take(i as int),p[i as int]),
    decreases p.len(),
{
    let prev=p.drop_last();
    if i+1==p.len(){
        assert(p.take(i as int) =~= prev);
        length(c,prev);
    }else{
        registered(c,prev,i);assert(prev.take(i as int) =~= p.take(i as int));
    }
}
proof fn length(c:Context,p:Program) ensures honest(c,p).len()==p.len() decreases p.len(){
    if p.len()>0{length(c,p.drop_last());}
}
pub open spec fn probes<N:noise::Primitives>(c:Context,p:Program,i:nat,rows:w::Rows,h:w::Views,vs:Seq<two::View>)->Trace
    decreases vs.len(){
    if vs.len()==0{seq![]}else{
        probes::<N>(c,p,i,rows,h,vs.drop_last())+induced::<N>(c,p,i+1,rows,h.push(vs.last())).1
    }
}
pub proof fn probe_cost<N:noise::Primitives>(c:Context,p:Program,i:nat,rows:w::Rows,h:w::Views,vs:Seq<two::View>,cap:Charge,vote:Charge)
    requires limited(c,cap,vote),i<p.len(),rows.len()==p.len(),h.len()==i,
    ensures within(charge(probes::<N>(c,p,i,rows,h,vs)),times(vs.len(),plus(times(steps(p,i+1)+slots(p)+c.tail,cap),vote))),
    decreases vs.len(),
{
    let each=plus(times(steps(p,i+1)+slots(p)+c.tail,cap),vote);
    if vs.len()>0{
        let pre=vs.drop_last();let v=vs.last();
        probe_cost::<N>(c,p,i,rows,h,pre,cap,vote);induced_work::<N>(c,p,i+1,rows,h.push(v),cap,vote);
        append(probes::<N>(c,p,i,rows,h,pre),induced::<N>(c,p,i+1,rows,h.push(v)).1);
        assert(times(vs.len(),each)==plus(times(pre.len(),each),each)) by(nonlinear_arith) requires vs.len()==pre.len()+1;
    }else{assert(times(0,each)==zero()) by(nonlinear_arith);}
}
pub open spec fn induced_test<N:noise::Primitives>(c:Context,p:Program,i:nat,rows:w::Rows,h:w::Views)->two::Observe{
    w::finish(pulled::<N>(c,p,i+1,rows),h)
}
pub proof fn original_price<N:noise::Primitives>(c:Context,p:Program,i:nat,rows:w::Rows,h:w::Views,vs:Seq<two::View>,cap:Charge,vote:Charge)
    requires fixed(c,p),limited(c,cap,vote),w::good::<N>(honest(c,p)),i<p.len(),rows.len()==p.len(),h.len()==i,
    ensures ({
        let wk=honest(c,p)[i as int];let t=induced_test::<N>(c,p,i,rows,h);
        let n=|b:bool|r::sum(wk.law,|j:nat|w::value(t(w::view::<N>(wk,h,j,b))));
        let setup=before(c,p.take(i as int),p[i as int],h).work;
        let each=plus(times(steps(p,i+1)+slots(p)+c.tail,cap),vote);
        &&& !c.corrupt.contains_key(p[i as int].id)
        &&& traffic::dist(two::scale()*n(false),two::scale()*n(true))<=w::price::<N>(wk,h,t)
        &&& forall|v:two::View| #[trigger] t(v)==induced::<N>(c,p,i+1,rows,h.push(v)).0
        &&& within(charge(setup+probes::<N>(c,p,i,rows,h,vs)),
                plus(times(slots(p.take(i as int))+p[i as int].before,cap),times(vs.len(),each)))
    }),
{
    registered(c,p,i);let wk=honest(c,p)[i as int];let t=induced_test::<N>(c,p,i,rows,h);
    assert(w::allowed::<N>(wk,h,t));w::one::<N>(wk,h,t);
    assert forall|v:two::View| #[trigger] t(v)==induced::<N>(c,p,i+1,rows,h.push(v)).0 by {
        induced_work::<N>(c,p,i+1,rows,h.push(v),cap,vote);
    }
    let a=p[i as int];let prev=p.take(i as int);let s=before(c,prev,a,h);
    replay_cost(c,prev,h,cap,vote);block_cost(c,replay(c,prev,h),a.before,cap,vote);
    probe_cost::<N>(c,p,i,rows,h,vs,cap,vote);append(s.work,probes::<N>(c,p,i,rows,h,vs));
    assert(times(slots(prev)+a.before,cap)==plus(times(slots(prev),cap),times(a.before,cap))) by(nonlinear_arith);
}

pub proof fn ceilings<N:noise::Primitives>(c:Context,p:Program,d:nat,caps:Seq<nat>)
    requires fixed(c,p),w::good::<N>(honest(c,p)),crate::prices::priced::<N>(honest(c,p),tester(c,p),d,caps),two::scale()>0,d>0,
    ensures caps.len()==p.len(),
        d*traffic::dist(count::<N>(c,p,false),count::<N>(c,p,true))<=roster::support::mass(honest(c,p))*crate::prices::total(caps),
{
    let ws=honest(c,p);let k=two::scale();let t=tester(c,p);
    let a=count::<N>(c,p,false);let b=count::<N>(c,p,true);
    let m=roster::support::mass(ws);let sum=crate::prices::total(caps);let fee=w::cost::<N>(ws,t);
    length(c,p);comparison::<N>(c,p);crate::prices::bound::<N>(ws,t,d,caps);
    if a>=b {assert(k*a>=k*b && k*a-k*b==k*(a-b)) by(nonlinear_arith) requires a>=b;}
    else {assert(k*b>=k*a && k*b-k*a==k*(b-a)) by(nonlinear_arith) requires a<b;}
    let delta=traffic::dist(a,b);
    assert(k*delta==traffic::dist(k*a,k*b));
    assert(d*delta<=m*sum) by(nonlinear_arith) requires k>0,k*delta<=fee,d*fee<=k*m*sum;
}
}
