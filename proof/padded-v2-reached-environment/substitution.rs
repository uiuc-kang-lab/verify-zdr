//! Substitute private environment callbacks only at queries reached by a reference run.
use crate::{common, hybrid, ideal_sender as sender, machine as m, ordinary, raw_driver as raw,
    raw_history as hist};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub open spec fn shared<P:Primitives,G>(p:common::Source<P,G>,q:common::Source<P,G>) -> bool {
    &&& p.src == q.src
    &&& p.observer.host == q.observer.host
    &&& p.geometry == q.geometry
    &&& p.rejected_vote == q.rejected_vote
}

pub open spec fn consults<G>(s:common::App<G>) -> bool {
    s.problem.is_none() && s.tape.len()>0 && s.held.is_none()
}

pub open spec fn matched<P:Primitives,G>(p:common::Source<P,G>,q:common::Source<P,G>,s:common::App<G>) -> bool {
    consults(s) ==> (p.observer.env)(raw::full(s.history)) == (q.observer.env)(raw::full(s.history))
}

pub open spec fn scored<P:Primitives,G>(p:common::Source<P,G>,q:common::Source<P,G>,s:common::App<G>) -> bool {
    let l=s.src.app.actor.1;
    s.problem.is_none() ==> (p.observer.vote)(raw::full(s.history),l.saved,l.inbox)
                         == (q.observer.vote)(raw::full(s.history),l.saved,l.inbox)
}

pub proof fn closed_score<P:Primitives,G>(p:common::Source<P,G>,q:common::Source<P,G>,s:common::App<G>)
    requires shared(p,q), scored(p,q,s),
    ensures ordinary::vote(p,s) == ordinary::vote(q,s),
{}

pub proof fn consult_equal<P:Primitives,G>(p:common::Source<P,G>,q:common::Source<P,G>,s:common::App<G>)
    requires shared(p,q), matched(p,q,s),
    ensures ordinary::choice(p,s)==ordinary::choice(q,s),
            ordinary::command(p,s)==ordinary::command(q,s),
            consults(s) ==> hist::turn(raw::lift(p.observer),s.history)==hist::turn(raw::lift(q.observer),s.history),
{}

proof fn physical<D:Hash,P:Primitives,G>(p:common::Source<P,G>,q:common::Source<P,G>,s:common::App<G>,e:m::Event)
    requires shared(p,q), matched(p,q,s), consults(s),
    ensures ({
        let a=ordinary::unit::<D,_,_,_,_>(p,s,s.src,m::Command::Local);
        let b=ordinary::unit::<D,_,_,_,_>(q,s,s.src,m::Command::Local);
        let state=ordinary::raw(p,s,s.src);
        raw::accept(a,state,e)==raw::accept(b,state,e)
    }),
{
    hide(crate::dynamic::setup);
    hide(crate::interleaved::core);
    hide(raw::raw);
    hide(crate::timed::returned);
    hide(crate::timed::lift);
    consult_equal(p,q,s);
    let a=ordinary::unit::<D,_,_,_,_>(p,s,s.src,m::Command::Local);
    let b=ordinary::unit::<D,_,_,_,_>(q,s,s.src,m::Command::Local);
    let state=ordinary::raw(p,s,s.src);
    assert(raw::receive(a,state,e)==raw::receive(b,state,e));
}

proof fn take<D:Hash,P:Primitives,G>(p:common::Source<P,G>,q:common::Source<P,G>,s:common::App<G>,e:m::Event)
    requires shared(p,q), matched(p,q,s),
    ensures ordinary::take::<D,_,_,_,_>(p,s,e)==ordinary::take::<D,_,_,_,_>(q,s,e),
{
    hide(raw::accept);
    hide(crate::dynamic::task);
    hide(crate::dynamic::show);
    hide(crate::dynamic::setup);
    consult_equal(p,q,s);
    if consults(s) { physical::<D,_,_>(p,q,s,e); }
    match ordinary::choice(p,s) {
        Some((_,_,hist::Choice::Receive(_))) | Some((_,_,hist::Choice::Finish(_))) => { assert(consults(s)); },
        _=>{},
    }
}

pub proof fn source_step<D:Hash,P:Primitives,G>(p:common::Source<P,G>,q:common::Source<P,G>,
    channels:Seq<m::Channel>,st:m::State<common::App<G>>,cmd:m::Command)
    requires shared(p,q), matched(p,q,st.local),
    ensures m::step(channels,ordinary::driver::<D,_,_,_,_>(p),st,cmd)
         == m::step(channels,ordinary::driver::<D,_,_,_,_>(q),st,cmd),
{
    assert forall|e:m::Event| #[trigger] ordinary::take::<D,_,_,_,_>(p,st.local,e)
        == ordinary::take::<D,_,_,_,_>(q,st.local,e) by { take::<D,_,_>(p,q,st.local,e); }
}

pub proof fn candidate_step<S,D:Hash,P:Primitives,G>(a:common::Program<S,G>,seed:S,es:crate::emission::Epochs,
    p:common::Source<P,G>,q:common::Source<P,G>,s:common::State<G>)
    requires shared(p,q), matched(p,q,s.app),
    ensures common::step::<_,D,_,_>(a,seed,es,p,s)==common::step::<_,D,_,_>(a,seed,es,q,s),
{
    consult_equal(p,q,s.app);
    take::<D,_,_>(p,q,s.app,m::Event::Local);
}

// These are the inputs to the private environment, including the private
// terminal state. They never enter the public simulator's interface.
pub enum Query {
    Consult(raw::Full),
    Score(raw::Full, Map<nat,crate::joint::Bytes>, Map<nat,Seq<crate::joint::PrivateReply>>),
}

pub open spec fn agree<P:Primitives,G>(p:common::Source<P,G>, q:common::Source<P,G>, k:Query) -> bool {
    match k {
        Query::Consult(h) => (p.observer.env)(h)==(q.observer.env)(h),
        Query::Score(h,s,i) => (p.observer.vote)(h,s,i)==(q.observer.vote)(h,s,i),
    }
}

pub open spec fn prefix<G>(s:common::App<G>) -> Seq<Query> {
    if consults(s) {seq![Query::Consult(raw::full(s.history))]} else {seq![]}
}
pub open spec fn terminal<G>(s:common::App<G>) -> Seq<Query> {
    let l=s.src.app.actor.1;
    if s.problem.is_some() {seq![]} else {seq![Query::Score(raw::full(s.history),l.saved,l.inbox)]}
}
pub open spec fn covers<P:Primitives,G>(p:common::Source<P,G>,q:common::Source<P,G>,xs:Seq<Query>) -> bool {
    forall|k:Query| #[trigger] xs.contains(k) ==> agree(p,q,k)
}
proof fn divide<P:Primitives,G>(p:common::Source<P,G>,q:common::Source<P,G>,x:Seq<Query>,y:Seq<Query>)
    requires covers(p,q,x+y), ensures covers(p,q,x), covers(p,q,y),
{
    assert forall|k:Query| #[trigger] x.contains(k) implies agree(p,q,k) by {
        let i=x.index_of(k); assert((x+y)[i]==k); assert((x+y).contains(k));
    }
    assert forall|k:Query| #[trigger] y.contains(k) implies agree(p,q,k) by {
        let i=y.index_of(k); assert((x+y)[x.len()+i]==k); assert((x+y).contains(k));
    }
}
proof fn consulted<P:Primitives,G>(p:common::Source<P,G>,q:common::Source<P,G>,s:common::App<G>)
    requires covers(p,q,prefix(s)), ensures matched(p,q,s),
{ if consults(s) { let k=Query::Consult(raw::full(s.history)); assert(prefix(s)[0]==k); assert(prefix(s).contains(k)); } }
proof fn voted<P:Primitives,G>(p:common::Source<P,G>,q:common::Source<P,G>,s:common::App<G>)
    requires covers(p,q,terminal(s)), shared(p,q), ensures ordinary::vote(p,s)==ordinary::vote(q,s),
{
    if s.problem.is_none() { let l=s.src.app.actor.1;
        let k=Query::Score(raw::full(s.history),l.saved,l.inbox); assert(terminal(s)[0]==k); assert(terminal(s).contains(k));
    }
    closed_score(p,q,s);
}

pub open spec fn source_queries<D:Hash,P:Primitives,G>(cs:Seq<m::Channel>,p:common::Source<P,G>,
    st:m::State<common::App<G>>,fuel:nat) -> Seq<Query> decreases fuel,
{
    if fuel==0 {terminal(st.local)} else {
        let driver=ordinary::driver::<D,_,_,_,_>(p);
        prefix(st.local)+match (driver.choose)(st.local) {
            None=>terminal(st.local),
            Some(cmd)=>source_queries::<D,_,_>(cs,p,m::step(cs,driver,st,cmd),(fuel-1) as nat),
        }
    }
}

pub proof fn source_run<D:Hash,P:Primitives,G>(cs:Seq<m::Channel>,p:common::Source<P,G>,q:common::Source<P,G>,
    st:m::State<common::App<G>>,fuel:nat)
    requires shared(p,q),covers(p,q,source_queries::<D,_,_>(cs,p,st,fuel)),
    ensures ({
        let a=m::run(cs,ordinary::driver::<D,_,_,_,_>(p),st,fuel);
        let b=m::run(cs,ordinary::driver::<D,_,_,_,_>(q),st,fuel);
        &&& a==b && ordinary::vote(p,a)==ordinary::vote(q,b)
        &&& source_queries::<D,_,_>(cs,p,st,fuel).len()<=fuel+1
    }),decreases fuel,
{
    let d=ordinary::driver::<D,_,_,_,_>(p);
    if fuel==0 { voted(p,q,st.local); } else {
        if let Some(cmd)=(d.choose)(st.local) {
            let next=m::step(cs,d,st,cmd);
            divide(p,q,prefix(st.local),source_queries::<D,_,_>(cs,p,next,(fuel-1) as nat));
            consulted(p,q,st.local); consult_equal(p,q,st.local);
            source_step::<D,_,_>(p,q,cs,st,cmd);
            source_run::<D,_,_>(cs,p,q,next,(fuel-1) as nat);
        } else {
            divide(p,q,prefix(st.local),terminal(st.local)); consulted(p,q,st.local);
            consult_equal(p,q,st.local); voted(p,q,st.local);
        }
    }
}

pub open spec fn sim_queries<S,D:Hash,P:Primitives,G>(a:common::Program<S,G>,seed:S,es:crate::emission::Epochs,
    p:common::Source<P,G>, s:common::State<G>,fuel:nat) -> Seq<Query> decreases fuel,
{
    if fuel==0 {terminal(s.app)} else {
        prefix(s.app)+if ordinary::choice(p,s.app).is_none() {terminal(s.app)} else {
            sim_queries::<_,D,_,_>(a,seed,es,p,common::step::<_,D,_,_>(a,seed,es,p,s),(fuel-1) as nat)
        }
    }
}
pub proof fn sim_run<S,D:Hash,P:Primitives,G>(a:common::Program<S,G>,seed:S,es:crate::emission::Epochs,
    p:common::Source<P,G>,q:common::Source<P,G>,s:common::State<G>,fuel:nat)
    requires shared(p,q),covers(p,q,sim_queries::<_,D,_,_>(a,seed,es,p,s,fuel)),
    ensures ({
        let x=common::run::<_,D,_,_>(a,seed,es,p,s,fuel);
        let y=common::run::<_,D,_,_>(a,seed,es,q,s,fuel);
        &&& x==y && common::vote(p,x)==common::vote(q,y)
        &&& sim_queries::<_,D,_,_>(a,seed,es,p,s,fuel).len()<=fuel+1
    }),decreases fuel,
{
    if fuel==0 { voted(p,q,s.app); } else if ordinary::choice(p,s.app).is_none() {
        divide(p,q,prefix(s.app),terminal(s.app)); consulted(p,q,s.app);
        consult_equal(p,q,s.app); voted(p,q,s.app);
    } else {
        let next=common::step::<_,D,_,_>(a,seed,es,p,s);
        divide(p,q,prefix(s.app),sim_queries::<_,D,_,_>(a,seed,es,p,next,(fuel-1) as nat));
        consulted(p,q,s.app); consult_equal(p,q,s.app);
        candidate_step::<_,D,_,_>(a,seed,es,p,q,s);
        sim_run::<_,D,_,_>(a,seed,es,p,q,next,(fuel-1) as nat);
    }
}

pub enum Answer {
    Next(Option<(crate::joint::Bytes,crate::joint::Bytes)>,crate::mixed::Trace),
    End(bool,crate::mixed::Trace),
}

pub open spec fn answer(z:common::Environment,k:Query) -> Answer {
    match k {
        Query::Consult(h)=>{ let v=(z.env)(h); Answer::Next(v.0,v.1) },
        Query::Score(h,s,i)=>{ let v=(z.vote)(h,s,i); Answer::End(v.0,v.1) },
    }
}
pub type Table=Seq<(Query,Answer)>;

pub open spec fn record(z:common::Environment,keys:Seq<Query>) -> Table {
    keys.map_values(|k:Query| (k,answer(z,k)))
}
pub open spec fn lookup(rows:Table,k:Query) -> Option<Answer> decreases rows.len() {
    if rows.len()==0 {None} else if rows.last().0==k {Some(rows.last().1)}
    else {lookup(rows.drop_last(),k)}
}
pub open spec fn replay(rows:Table) -> common::Environment {
    common::Environment {
        env: |h| match lookup(rows,Query::Consult(h)) {
            Some(Answer::Next(v,trace)) => (v,trace), _ => (None,seq![]),
        },
        vote: |h,s,i| match lookup(rows,Query::Score(h,s,i)) {
            Some(Answer::End(v,trace)) => (v,trace), _ => (false,seq![]),
        },
    }
}

pub proof fn recorded(z:common::Environment,keys:Seq<Query>,k:Query)
    requires keys.contains(k),
    ensures lookup(record(z,keys),k)==Some(answer(z,k)),
    decreases keys.len(),
{
    let rows=record(z,keys);
    assert(keys.len()>0);
    assert(rows.last()==(keys.last(),answer(z,keys.last())));
    if keys.last()!=k {
        let i=keys.index_of(k);
        assert(i<keys.len()-1);
        assert(keys.drop_last()[i]==k);
        assert(keys.drop_last().contains(k));
        assert(rows.drop_last() =~= record(z,keys.drop_last()));
        recorded(z,keys.drop_last(),k);
    }
}

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(G)]
pub struct Trial<S,P:Primitives,G> {
    pub seed:S, pub setup:common::Setup<P,G>, pub channels:Seq<m::Channel>,
}

pub open spec fn queries<S,D:Hash,P:Primitives,G>(a:common::Program<S,G>,z:common::Environment,
    t:Trial<S,P,G>) -> Seq<Query> {
    let p=common::connect(a,t.seed,z,t.setup.service);
    let fresh=common::fresh(p,t.setup);
    source_queries::<D,_,_>(t.channels,p,m::initial(fresh.app,t.channels.len()),t.setup.fuel)
    +sim_queries::<_,D,_,_>(a,t.seed,sender::retained_epochs(t.channels),p,fresh,t.setup.fuel)
}

// Collect each positive occurrence's queries from the two original drivers.
// Zero-weight entries are irrelevant to a probabilistic comparison.
pub open spec fn append_occurrence(prior:Seq<Query>,keys:Seq<Query>,weight:nat) -> Seq<Query> {
    if weight==0 {prior} else {prior+keys}
}

pub proof fn positive_occurrence(prior:Seq<Query>,keys:Seq<Query>,weight:nat)
    requires weight>0, ensures append_occurrence(prior,keys,weight)==prior+keys,
{}

pub open spec fn corpus<S,D:Hash,P:Primitives,G>(a:common::Program<S,G>,z:common::Environment,
    rows:Seq<(Trial<S,P,G>,nat)>) -> Seq<Query> decreases rows.len(),
{
    if rows.len()==0 {seq![]} else {
        let prior=corpus::<_,D,_,_>(a,z,rows.drop_last());
        let last=rows.last();
        append_occurrence(prior,queries::<_,D,_,_>(a,z,last.0),last.1)
    }
}

pub proof fn includes<S,D:Hash,P:Primitives,G>(a:common::Program<S,G>,z:common::Environment,
    rows:Seq<(Trial<S,P,G>,nat)>,i:int,k:Query)
    requires 0<=i<rows.len(),rows[i].1>0,queries::<_,D,_,_>(a,z,rows[i].0).contains(k),
    ensures corpus::<_,D,_,_>(a,z,rows).contains(k),
    decreases rows.len(),
{
    let prior=rows.drop_last();
    let old=corpus::<_,D,_,_>(a,z,prior);
    let all=corpus::<_,D,_,_>(a,z,rows);
    if i==rows.len()-1 {
        assert(rows[i]==rows.last());
        let j=queries::<_,D,_,_>(a,z,rows[i].0).index_of(k);
        assert(all[old.len()+j]==k);
    } else {
        assert(prior[i]==rows[i]);
        includes::<_,D,_,_>(a,z,prior,i,k);
        assert(all[old.index_of(k)]==k);
    }
}

pub proof fn ballot_pair<A,S,D:Hash,P:Primitives,G>(
    install:common::Installation<A,S,G>,host:A,z:common::Environment,other:common::Environment,
    t:Trial<S,P,G>,
)
    requires ({
        let a=(install.code)(host);
        covers(common::connect(a,t.seed,z,t.setup.service),common::connect(a,t.seed,other,t.setup.service),
            queries::<_,D,_,_>(a,z,t))
    }),
    ensures ({
        let a=(install.code)(host);
        let p=common::connect(a,t.seed,z,t.setup.service);
        let q=common::connect(a,t.seed,other,t.setup.service);
        let eps=sender::retained_epochs(t.channels);
        &&& common::session::<_,_,D,_,_>(install,host,t.seed,t.setup,z,eps)
              ==common::session::<_,_,D,_,_>(install,host,t.seed,t.setup,other,eps)
        &&& hybrid::vote(t.channels,ordinary::driver::<D,_,_,_,_>(p),common::fresh(p,t.setup).app,t.setup.fuel)
              ==hybrid::vote(t.channels,ordinary::driver::<D,_,_,_,_>(q),common::fresh(q,t.setup).app,t.setup.fuel)
        &&& queries::<_,D,_,_>(a,z,t).len()<=2*(t.setup.fuel+1)
    }),
{
    let a=(install.code)(host);
    let p=common::connect(a,t.seed,z,t.setup.service);
    let q=common::connect(a,t.seed,other,t.setup.service);
    let eps=sender::retained_epochs(t.channels);
    let s=common::fresh(p,t.setup);
    let start=m::initial(s.app,t.channels.len());
    let n=t.setup.fuel;
    divide(p,q,source_queries::<D,_,_>(t.channels,p,start,n),sim_queries::<_,D,_,_>(a,t.seed,eps,p,s,n));
    source_run::<D,_,_>(t.channels,p,q,start,n);
    sim_run::<_,D,_,_>(a,t.seed,eps,p,q,s,n);
}

pub proof fn finite_representative<A,S,D:Hash,P:Primitives,G>(
    install:common::Installation<A,S,G>,host:A,z:common::Environment,rows:Seq<(Trial<S,P,G>,nat)>,i:int,
)
    requires 0<=i<rows.len(),rows[i].1>0,
    ensures ({
        let a=(install.code)(host);
        let t=rows[i].0;
        let other=replay(record(z,corpus::<_,D,_,_>(a,z,rows)));
        let p=common::connect(a,t.seed,z,t.setup.service);
        let q=common::connect(a,t.seed,other,t.setup.service);
        let eps=sender::retained_epochs(t.channels);
        &&& common::session::<_,_,D,_,_>(install,host,t.seed,t.setup,z,eps)
               ==common::session::<_,_,D,_,_>(install,host,t.seed,t.setup,other,eps)
        &&& hybrid::vote(t.channels,ordinary::driver::<D,_,_,_,_>(p),common::fresh(p,t.setup).app,t.setup.fuel)
               ==hybrid::vote(t.channels,ordinary::driver::<D,_,_,_,_>(q),common::fresh(q,t.setup).app,t.setup.fuel)
    }),
{
    let a=(install.code)(host);
    let t=rows[i].0;
    let keys=corpus::<_,D,_,_>(a,z,rows);
    let other=replay(record(z,keys));
    let p=common::connect(a,t.seed,z,t.setup.service);
    let q=common::connect(a,t.seed,other,t.setup.service);
    assert forall|k:Query| #[trigger] queries::<_,D,_,_>(a,z,t).contains(k) implies agree(p,q,k) by {
        includes::<_,D,_,_>(a,z,rows,i,k);
        recorded(z,keys,k);
        match k { Query::Consult(_)=>{}, Query::Score(_,_,_)=>{} }
    }
    ballot_pair::<_,_,D,_,_>(install,host,z,other,t);
}

pub type Row<S,P,G> = (Trial<S,P,G>,bool);

pub open spec fn candidate_covered<A,S,D:Hash,P:Primitives,G>(
    install:common::Installation<A,S,G>,host:A,z:common::Environment,other:common::Environment,t:Trial<S,P,G>,
) -> bool {
    let a=(install.code)(host);
    let p=common::connect(a,t.seed,z,t.setup.service);
    let q=common::connect(a,t.seed,other,t.setup.service);
    covers(p,q,sim_queries::<_,D,_,_>(a,t.seed,sender::retained_epochs(t.channels),p,common::fresh(p,t.setup),t.setup.fuel))
}

pub open spec fn stopped<A,S,D:Hash,P:Primitives,G>(
    install:common::Installation<A,S,G>,host:A,z:common::Environment,row:Row<S,P,G>,
) -> nat {
    let t=row.0;
    roster::workers::value(common::session::<_,_,D,_,_>(install,host,t.seed,t.setup,z,sender::retained_epochs(t.channels)))
}

pub open spec fn missed<S,P:Primitives,G>(row:Row<S,P,G>) -> nat { if row.1 {0} else {1} }

pub proof fn partial_candidate<A,S,D:Hash,P:Primitives,G>(
    install:common::Installation<A,S,G>,host:A,z:common::Environment,other:common::Environment,
    rows:crate::designation::Law<Row<S,P,G>>,
)
    requires forall|i:int| 0<=i<rows.len() && (#[trigger] rows[i]).1>0 && rows[i].0.1
            ==> candidate_covered::<_,_,D,_,_>(install,host,z,other,rows[i].0.0),
    ensures ({
        let a=crate::designation::sum(rows,|x:Row<S,P,G>| stopped::<_,_,D,_,_>(install,host,z,x));
        let b=crate::designation::sum(rows,|x:Row<S,P,G>| stopped::<_,_,D,_,_>(install,host,other,x));
        let loss=crate::designation::sum(rows,|x:Row<S,P,G>| missed(x));
        a<=b+loss && b<=a+loss
    }), decreases rows.len(),
{
    hide(common::run);
    hide(common::step);
    if rows.len()>0 {
        let before=rows.drop_last();
        assert forall|i:int| 0<=i<before.len() && (#[trigger] before[i]).1>0 && before[i].0.1
            implies candidate_covered::<_,_,D,_,_>(install,host,z,other,before[i].0.0) by { assert(before[i]==rows[i]); }
        partial_candidate::<_,_,D,_,_>(install,host,z,other,before);
        let (row,w)=rows.last();
        let a=(install.code)(host);
        let t=row.0;
        let p=common::connect(a,t.seed,z,t.setup.service);
        let q=common::connect(a,t.seed,other,t.setup.service);
        if w>0 && row.1 {
            assert(rows.last()==rows[rows.len()-1]);
            assert(candidate_covered::<_,_,D,_,_>(install,host,z,other,t));
            sim_run::<_,D,_,_>(a,t.seed,sender::retained_epochs(t.channels),p,q,common::fresh(p,t.setup),t.setup.fuel);
        }
        let av=stopped::<_,_,D,_,_>(install,host,z,row);
        let bv=stopped::<_,_,D,_,_>(install,host,other,row);
        let loss=missed(row);
        assert(w*av<=w*bv+w*loss && w*bv<=w*av+w*loss) by(nonlinear_arith)
            requires w==0 || (av<=bv+loss && bv<=av+loss);
    }
}

} // verus!
