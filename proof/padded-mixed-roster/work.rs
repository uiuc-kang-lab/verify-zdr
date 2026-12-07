//! Operation traces for evaluating the original hybrid's induced observer.
use vstd::prelude::*;
use roster::{noise,two,workers as w};
use crate::mixed::*;
verus! {
pub struct Charge {pub time:nat,pub queries:nat}
pub open spec fn zero()->Charge{Charge{time:0,queries:0}}
pub open spec fn plus(a:Charge,b:Charge)->Charge{Charge{time:a.time+b.time,queries:a.queries+b.queries}}
pub open spec fn times(k:nat,a:Charge)->Charge{Charge{time:k*a.time,queries:k*a.queries}}
pub open spec fn within(a:Charge,b:Charge)->bool{a.time<=b.time && a.queries<=b.queries}
pub open spec fn queries(t:Trace)->nat decreases t.len() {
    if t.len()==0{0}else{queries(t.drop_last())+if t.last() is Query{1nat}else{0nat}}
}
pub open spec fn charge(t:Trace)->Charge{Charge{time:t.len(),queries:queries(t)}}
pub proof fn append(a:Trace,b:Trace)
    ensures charge(a+b)==plus(charge(a),charge(b)),
    decreases b.len(),
{
    if b.len()>0{append(a,b.drop_last());assert((a+b).drop_last() =~= a+b.drop_last());}
    else{assert(a+b =~= a);}
}
pub open spec fn operations(c:Context,s:State)->Trace{
    let pick=(c.select)(s.public);
    match pick.0{
        Some(id) if c.corrupt.contains_key(id) && s.private.contains_key(id)=>{
            let p=c.corrupt[id];let own=s.private[id];let result=(p.authorize)(own,p.input,s.public);
            pick.1+result.1+(p.step)(own,p.input,result.0,s.public).work
        },
        _=>pick.1,
    }
}
pub proof fn turn_cost(c:Context,s:State)
    ensures turn(c,s).work==s.work+operations(c,s),
        charge(turn(c,s).work)==plus(charge(s.work),charge(operations(c,s))),
        turn(c,s).private.dom()==s.private.dom(),
        forall|id:nat|s.private.contains_key(id) && (c.select)(s.public).0!=Some(id)
            ==> #[trigger] turn(c,s).private[id]==s.private[id],
{
    assert(turn(c,s).work =~= s.work+operations(c,s));
    append(s.work,operations(c,s));
}
pub open spec fn limited(c:Context,cap:Charge,vote:Charge)->bool{
    &&& forall|s:State| #[trigger] within(charge(operations(c,s)),cap)
    &&& forall|s:State| #[trigger] within(charge((c.vote)(s.public,s.private).1),vote)
}
pub open spec fn slots(p:Program)->nat decreases p.len(){
    if p.len()==0{0}else{slots(p.drop_last())+p.last().before}
}
pub proof fn block_cost(c:Context,s:State,n:nat,cap:Charge,vote:Charge)
    requires limited(c,cap,vote),
    ensures within(charge(block(c,s,n).work),plus(charge(s.work),times(n,cap))),
    decreases n,
{
    if n>0{
        let k=(n-1) as nat;let prev=block(c,s,k);
        block_cost(c,s,k,cap,vote);turn_cost(c,prev);
        assert(within(charge(operations(c,prev)),cap));
        assert(n*cap.time==k*cap.time+cap.time && n*cap.queries==k*cap.queries+cap.queries) by(nonlinear_arith) requires n==k+1;
    }else{assert(times(0,cap)==zero()) by(nonlinear_arith);}
}
pub proof fn replay_cost(c:Context,p:Program,h:w::Views,cap:Charge,vote:Charge)
    requires limited(c,cap,vote),
    ensures within(charge(replay(c,p,h).work),times(slots(p),cap)),
    decreases p.len(),
{
    if p.len()>0{
        let prev=p.drop_last();let a=p.last();
        replay_cost(c,prev,h.drop_last(),cap,vote);
        block_cost(c,replay(c,prev,h.drop_last()),a.before,cap,vote);
        assert(times(slots(p),cap)==plus(times(slots(prev),cap),times(a.before,cap))) by(nonlinear_arith)
            requires slots(p)==slots(prev)+a.before;
    }else{assert(times(0,cap)==zero()) by(nonlinear_arith);}
}
pub open spec fn finish_trace(c:Context,p:Program,h:w::Views)->Trace{
    let s=after(c,p,h);s.work+(c.vote)(s.public,s.private).1
}
pub proof fn final_work(c:Context,p:Program,h:w::Views,cap:Charge,vote:Charge)
    requires limited(c,cap,vote),
    ensures within(charge(finish_trace(c,p,h)),plus(times(slots(p)+c.tail,cap),vote)),
{
    replay_cost(c,p,h,cap,vote);block_cost(c,replay(c,p,h),c.tail,cap,vote);
    let s=after(c,p,h);append(s.work,(c.vote)(s.public,s.private).1);
    assert(within(charge((c.vote)(s.public,s.private).1),vote));
    assert(times(slots(p)+c.tail,cap)==plus(times(slots(p),cap),times(c.tail,cap))) by(nonlinear_arith);
}

// Fix tickets for a suffix of original honest workers, as in workers::following.
// Its induced tester recomputes the prior corrupt state each time an honest
// policy is chosen; charge every such replay in addition to the final test.
pub open spec fn induced<N:noise::Primitives>(c:Context,p:Program,first:nat,rows:w::Rows,h:w::Views)
    ->(bool,Trace) decreases p.len()-first {
    if first>=p.len(){(tester(c,p)(h),finish_trace(c,p,h))}else{
        let a=p[first as int];let prev=p.take(first as int);let choice=before(c,prev,a,h);
        let wk=worker(c,prev,a);let v=w::view::<N>(wk,h,rows[first as int],false);
        let rest=induced::<N>(c,p,first+1,rows,h.push(v));
        (rest.0,choice.work+rest.1)
    }
}
pub open spec fn pulled<N:noise::Primitives>(c:Context,p:Program,i:nat,rows:w::Rows)->w::Test
    decreases p.len()-i {
    if i>=p.len(){tester(c,p)}else{
        w::following::<N>(pulled::<N>(c,p,i+1,rows),worker(c,p.take(i as int),p[i as int]),rows[i as int])
    }
}
pub open spec fn steps(p:Program,i:nat)->nat decreases p.len()-i{
    if i>=p.len(){0}else{slots(p.take(i as int))+p[i as int].before+steps(p,i+1)}
}
pub proof fn induced_work<N:noise::Primitives>(c:Context,p:Program,i:nat,rows:w::Rows,h:w::Views,cap:Charge,vote:Charge)
    requires limited(c,cap,vote),i<=p.len(),rows.len()==p.len(),h.len()==i,
    ensures induced::<N>(c,p,i,rows,h).0==pulled::<N>(c,p,i,rows)(h),
        within(charge(induced::<N>(c,p,i,rows,h).1),
            plus(times(steps(p,i)+slots(p)+c.tail,cap),vote)),
    decreases p.len()-i,
{
    if i==p.len(){final_work(c,p,h,cap,vote);}
    else{
        let a=p[i as int];let prev=p.take(i as int);let s=before(c,prev,a,h);
        replay_cost(c,prev,h,cap,vote);block_cost(c,replay(c,prev,h),a.before,cap,vote);
        let wk=worker(c,prev,a);let v=w::view::<N>(wk,h,rows[i as int],false);
        induced_work::<N>(c,p,i+1,rows,h.push(v),cap,vote);
        let rest=induced::<N>(c,p,i+1,rows,h.push(v));
        append(s.work,rest.1);
        let x=slots(prev);let y=a.before;let z=steps(p,i+1)+slots(p)+c.tail;
        assert(times(steps(p,i)+slots(p)+c.tail,cap)==plus(plus(times(x,cap),times(y,cap)),times(z,cap))) by(nonlinear_arith)
            requires steps(p,i)+slots(p)+c.tail==x+y+z;
    }
}
}
