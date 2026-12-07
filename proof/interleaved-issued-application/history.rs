use vstd::prelude::*;
use confined_boundary::{composition::Handler,effects::Hash,issued_worlds::{self as single,Run},
    noise_nk::Primitives,nitro_client::Initiator};
use confined_producer::{Producer,issued_model};
use crate::{dispatch::*,joint::{self as j,finite_oracle::{Law,weight,expectation}}};

verus! {

pub type Row<P,N,H> = j::Pair<Board,Board,Event<P,N,H>,Event<P,N,H>,Public,(),Action>;
pub open spec fn uncovered<P:Primitives,N:Initiator,H:Handler>(s:Board,t:Board,
    env:j::Env<Public,()>,host:j::Host<Public,Action>,h:j::History<Public>,
    lc:Seq<Event<P,N,H>>,rc:Seq<Event<P,N,H>>,compare:Compare<P,N,H>)->bool
    decreases lc.len(),
{
    if lc.len()==0 || rc.len()==0 || env(h).is_none() {false} else {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);
        if !relation(s,t) || !certified(s,t,a,lc[0],rc[0],compare){true}
        else {
            let w=world::<P,N,H>();
            let (p,row)=j::advance(w,host,s,h,cmd,lc[0]);
            let (q,_)=j::advance(w,host,t,h,cmd,rc[0]);
            uncovered(p,q,env,host,h.push(row),lc.skip(1),rc.skip(1),compare)
        }
    }
}
pub proof fn histories<P:Primitives,N:Initiator,H:Handler>(s:Board,t:Board,
    env:j::Env<Public,()>,host:j::Host<Public,Action>,h:j::History<Public>,
    lc:Seq<Event<P,N,H>>,rc:Seq<Event<P,N,H>>,compare:Compare<P,N,H>)
    requires lc.len()==rc.len(),
        forall|u:Run<P,N,H>,v:Run<P,N,H>| #[trigger] compare(u,v) ==> single::observation(u)==single::observation(v),
        !uncovered(s,t,env,host,h,lc,rc,compare),
    ensures j::run(world(),env,host,s,h,lc)==j::run(world(),env,host,t,h,rc),
    decreases lc.len(),
{
    if lc.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap(); let a=host(j::host_history(h),cmd.1);
        advance(s,t,a,lc[0],rc[0],compare);
        let w=world::<P,N,H>();let (p,row)=j::advance(w,host,s,h,cmd,lc[0]);
        let (q,other)=j::advance(w,host,t,h,cmd,rc[0]);
        assert(row==other);
        histories(p,q,env,host,h.push(row),lc.skip(1),rc.skip(1),compare);
    }
}
pub open spec fn bad<P:Primitives,N:Initiator,H:Handler>(p:Row<P,N,H>,compare:Compare<P,N,H>)->nat {
    if uncovered(p.left,p.right,p.env,p.host,Seq::empty(),j::ltrial(p).tape,j::rtrial(p).tape,compare){1}else{0}
}
pub proof fn population<P:Primitives,N:Initiator,H:Handler>(rows:Law<Row<P,N,H>>,compare:Compare<P,N,H>)
    requires forall|u:Run<P,N,H>,v:Run<P,N,H>| #[trigger] compare(u,v) ==> single::observation(u)==single::observation(v),
    ensures ({
        let w=world::<P,N,H>();
        let ls=j::pushforward(rows,|p|j::ltrial(p)); let rs=j::pushforward(rows,|p|j::rtrial(p));
        let a=expectation(ls,|t|j::bit(w,t)); let b=expectation(rs,|t|j::bit(w,t));
        let loss=expectation(rows,|p|bad(p,compare));
        &&& weight(ls)==weight(rows) && weight(rs)==weight(rows)
        &&& a<=b+loss && b<=a+loss && loss<=weight(rows)
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        population(rows.drop_last(),compare);
        let p=rows.last().0;let mass=rows.last().1;
        let l=j::ltrial(p);let r=j::rtrial(p);
        let w=world::<P,N,H>();let a=j::bit(w,l);let b=j::bit(w,r);
        if bad(p,compare)==0 {
            histories(p.left,p.right,p.env,p.host,Seq::empty(),l.tape,r.tape,compare);
            assert(a==b);
        }
        let x=j::pushforward(rows,|p|j::ltrial(p)); let y=j::pushforward(rows,|p|j::rtrial(p));
        assert(x.drop_last() =~= j::pushforward(rows.drop_last(),|p|j::ltrial(p)));
        assert(y.drop_last() =~= j::pushforward(rows.drop_last(),|p|j::rtrial(p)));
        assert(mass*a<=mass*b+mass*bad(p,compare) && mass*b<=mass*a+mass*bad(p,compare))
          by(nonlinear_arith) requires a<=1,b<=1,bad(p,compare)<=1,bad(p,compare)==0 ==> a==b;
    }
}
pub open spec fn model<'a,P:Primitives,N:Initiator,D:Hash,F:FnMut()->bool>()
    ->Compare<P,N,Producer<'a,F>> {
    |a,b| single::reached::<P,N,Producer<'a,F>,D>(a) && single::reached::<P,N,Producer<'a,F>,D>(b)
        && issued_model::same_model_case(a,b)
}
pub proof fn interleaved_model<'a,P:Primitives,N:Initiator,D:Hash,F:FnMut()->bool>(
    rows:Law<Row<P,N,Producer<'a,F>>>)
    ensures ({
        let w=world::<P,N,Producer<'a,F>>();
        let ls=j::pushforward(rows,|p|j::ltrial(p)); let rs=j::pushforward(rows,|p|j::rtrial(p));
        let a=expectation(ls,|t|j::bit(w,t)); let b=expectation(rs,|t|j::bit(w,t));
        let loss=expectation(rows,|p|bad(p,model::<P,N,D,F>()));
        &&& weight(ls)==weight(rows) && weight(rs)==weight(rows)
        &&& a<=b+loss && b<=a+loss && loss<=weight(rows)
    }),
{
    let compare=model::<P,N,D,F>();
    assert forall|a:Run<P,N,Producer<'a,F>>,b:Run<P,N,Producer<'a,F>>| #[trigger] compare(a,b)
        implies single::observation(a)==single::observation(b) by {
        issued_model::same_model_observation::<P,N,D,F>(a,b);
    }
    population(rows,compare);
}
}
