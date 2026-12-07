// The source and ideal labels come directly from the reached restricted issuer.
pub mod issuance_coupling {
use super::*;
use super::issuance_law as law;
use super::issuer_overlap::project;
use confined_boundary::finite_oracle::{Law,weight};
use issuance_refinement::{self as ir,SetupPrefix,Return,VisibleEvent,VisibleOperation};
use multi_context::{self as mc,PublicAttempt};
use public_context::{Claim,Issuer};
use packet_environment::PacketPort;
verus! {

pub type QueryReturn=(Claim,Return);
pub type Log=Seq<QueryReturn>;
pub open spec fn emit(c:Claim,r:Return)->Seq<VisibleEvent> {
    let first=VisibleEvent{claim:c,op:VisibleOperation::Authorization(!(r is Denied))};
    match r {
        Return::Denied=>seq![first],
        Return::Missing=>seq![first,VisibleEvent{claim:c,op:VisibleOperation::Unavailable}],
        Return::Malformed=>seq![first,VisibleEvent{claim:c,op:VisibleOperation::Malformed}],
        Return::Evidence(d)=>seq![first,VisibleEvent{claim:c,op:VisibleOperation::Evidence(d)}],
    }
}
pub open spec fn flatten(bs:Log)->Seq<VisibleEvent> decreases bs.len() {
    if bs.len()==0 {Seq::empty()} else {flatten(bs.drop_last())+emit(bs.last().0,bs.last().1)}
}

// Left inverse on produced logs. Total on arbitrary visible sequences.
pub open spec fn read(es:Seq<VisibleEvent>)->Log decreases es.len() {
    if es.len()==0 {Seq::empty()} else {
        let last=es.last();
        match last.op {
            VisibleOperation::Authorization(_)=>read(es.drop_last()).push((last.claim,Return::Denied)),
            _=>{
                let r=match last.op {VisibleOperation::Evidence(d)=>Return::Evidence(d),
                    VisibleOperation::Malformed=>Return::Malformed,_=>Return::Missing};
                if es.len()<2 {Seq::empty()} else {read(es.drop_last().drop_last()).push((last.claim,r))}
            },
        }
    }
}
pub proof fn lossless(bs:Log)
    ensures read(flatten(bs))==bs,decreases bs.len(),
{
    if bs.len()>0 {
        let p=bs.drop_last(); let (c,r)=bs.last(); let es=flatten(bs);
        lossless(p);
        match r {
            Return::Denied=>{assert(es.drop_last() =~= flatten(p));},
            _=>{assert(es.drop_last().drop_last() =~= flatten(p));},
        }
        assert(p.push((c,r)) =~= bs);
    }
}
pub open spec fn extend(bs:Log,q:Option<Claim>,r:Return)->Log {
    match q {None=>bs,Some(c)=>bs.push((c,r))}
}
pub proof fn step(bs:Log,p:SetupPrefix,q:Option<Claim>,r:Return)
    ensures flatten(extend(bs,q,r))==flatten(bs)+ir::disclose()((),p,q,r,()).1,
{
    match q {
        None=>{assert(flatten(bs)+Seq::empty() =~= flatten(bs));},
        Some(c)=>{assert(bs.push((c,r)).drop_last() =~= bs);}
    }
}
pub open spec fn source<I:Issuer>(xs:Seq<PublicAttempt>)->Log decreases xs.len() {
    if xs.len()==0 {Seq::empty()} else {
        let a=xs.last();let p=ir::inputs(mc::mode(xs.len() as int-1),a);
        extend(source::<I>(xs.drop_last()),ir::directive::<I>()((),p,()),ir::returned(a))
    }
}
pub proof fn original<I:Issuer>(xs:Seq<PublicAttempt>)
    requires ir::legal_history::<I>(xs),
    ensures flatten(source::<I>(xs))==ir::history::<I>(xs),decreases xs.len(),
{
    if xs.len()>0 {
        let i=xs.len() as int-1;let a=xs.last();let m=mc::mode(i);
        let prev=xs.drop_last();let p=ir::inputs(m,a);let q=ir::directive::<I>()((),p,());
        assert forall|j:int|0<=j<prev.len() implies ir::legal_release::<I>(mc::mode(j),#[trigger] prev[j])
            by {assert(prev[j]==xs[j]);}
        original::<I>(prev);ir::cut::<I>(m,a);
        assert(ir::legal_release::<I>(m,a));
        step(source::<I>(prev),p,q,ir::returned(a));
        match a.result {
            mc::ResultCode::Denied=>{},mc::ResultCode::IssueFailed=>{},mc::ResultCode::BadEvidence=>{},_=>{}
        }
    }
}
// Obtain the source law label from the actual adaptive entry. The returned
// transcript is ordinary; the extra issuer label and both activity views erase.
pub fn observed<I:Issuer,P:PacketPort,S:mc::Policy>(policy:&S,provider:&mut I,
    book:&mut public_context::Challenges,d:&mut query_driver::Driver,q:&mut query_driver::PublicQueue,
    port:&mut packet_reduction::Sealed<P>,limit:usize)->(out:(mc::Transcript,Ghost<Log>))
    requires old(d).valid(),old(d).snapshot().accounts(old(q).calls@),
        old(q).calls@==public_context::named(old(port).invocations()),
        old(port).state().words.len()>=mc::reserve(limit as nat),
    ensures ir::legal_history::<I>(mc::public(out.0.attempts@)),
        out.1@==source::<I>(mc::public(out.0.attempts@)),
        ir::view(final(provider).activity())==ir::view(old(provider).activity())+flatten(out.1@),
{
    let t=mc::run(policy,provider,book,d,q,port,limit);
    let ghost xs=mc::public(t.attempts@);
    proof {original::<I>(xs);}
    (t,Ghost(source::<I>(xs)))
}
pub struct Trial<F,U,K>{
    pub initial:F, pub public:Seq<PublicAttempt>, pub private:Seq<U>, pub coins:Seq<K>,
}
pub type Provider<F,U,K> = Functionality<F,U,SetupPrefix,Option<Claim>,K,Return>;
pub open spec fn simulated<I:Issuer,F,U,K>(t:Trial<F,U,K>,f:Provider<F,U,K>,n:nat)->(F,Log)
    decreases n,
{
    if n==0 {(t.initial,Seq::empty())} else {
        let i=n as int-1;
        let (state,events)=simulated::<I,F,U,K>(t,f,i as nat);
        let p=ir::inputs(mc::mode(i),t.public[i]);let q=ir::directive::<I>()((),p,());
        let (next,result,_)=f(state,t.private[i],p,q,t.coins[i]);
        (next,extend(events,q,result))
    }
}
pub proof fn ideal_path<I:Issuer,F,U,K>(t:Trial<F,U,K>,f:Provider<F,U,K>,n:nat)
    requires n<=t.public.len(),n<=t.private.len(),n<=t.coins.len(),
    ensures ({
        let s=simulated::<I,F,U,K>(t,f,n);let p=ir::replay::<I,F,U,K>(t.initial,f,t.public,t.private,t.coins,n);
        s.0==p.0 && flatten(s.1)==p.1
    }),decreases n,
{
    if n>0 {
        let i=n as int-1;ideal_path::<I,F,U,K>(t,f,i as nat);
        let (s,bs)=simulated::<I,F,U,K>(t,f,i as nat);
        let p=ir::inputs(mc::mode(i),t.public[i]);let q=ir::directive::<I>()((),p,());
        step(bs,p,q,f(s,t.private[i],p,q,t.coins[i]).1);
    }
}

pub open spec fn clip(w:Log,k:nat)->Log {if w.len()<=k {w}else{w.take(k as int)}}
pub open spec fn prior(k:nat)->spec_fn(Log)->Log {|w:Log|clip(w,k)}
pub type Choice=(Log,Option<Claim>);
pub open spec fn next_query(k:nat)->spec_fn(Log)->Choice {
    |w:Log|(clip(w,k),if k<w.len(){Some(w[k as int].0)}else{None})
}
pub open spec fn forget_query()->spec_fn(Choice)->Log {|c:Choice|c.0}

pub proof fn nested(w:Log,k:nat)
    ensures next_query(k)(clip(w,k+1))==next_query(k)(w),
{
    if w.len()>k+1 {
        assert(clip(clip(w,k+1),k) =~= clip(w,k));
        assert(clip(w,k+1)[k as int]==w[k as int]);
    }
}

// A completed run cannot acquire a feedback charge. Its refined atom is
// already its own distinct stop cell in the earlier choice partition.
proof fn stopped_weight(a:Law<Log>,k:nat,done:Log)
    requires done.len()<=k,
    ensures confined_boundary::receipt_public_law::atom(project(a,prior(k+1)),done)==
        confined_boundary::receipt_public_law::atom(project(a,next_query(k)),(done,None)),
    decreases a.len(),
{
    let f=prior(k+1);let g=next_query(k);
    let key:Choice=(done,None);
    let lf=project(a,f);let rg=project(a,g);
    if a.len()>0 {
        let p=a.drop_last();let (w,n)=a.last();stopped_weight(p,k,done);
        if w.len()>k {assert(clip(w,k+1).len()==k+1);}
        assert((f(w)==done)==(g(w)==key));
        assert(lf.drop_last() =~= project(p,f));assert(rg.drop_last() =~= project(p,g));
        assert(lf.last()==(f(w),n));assert(rg.last()==(g(w),n));
        let af=confined_boundary::finite_oracle::atom(done);let ag=confined_boundary::finite_oracle::atom(key);
        assert(af(f(w))==ag(g(w)));
        assert(confined_boundary::finite_oracle::expectation(lf,af)==
            confined_boundary::finite_oracle::expectation(lf.drop_last(),af)+n*af(f(w)));
        assert(confined_boundary::finite_oracle::expectation(rg,ag)==
            confined_boundary::finite_oracle::expectation(rg.drop_last(),ag)+n*ag(g(w)));
    }
}
pub proof fn no_feedback_after_stop(a:Law<Log>,b:Law<Log>,k:nat,done:Log)
    requires done.len()<=k,
    ensures law::penalty(project(a,prior(k+1)),project(b,prior(k+1)),
        |w:Log|law::best(project(a,next_query(k)),project(b,next_query(k)))(next_query(k)(w)),done)==0,
{
    stopped_weight(a,k,done);stopped_weight(b,k,done);
    law::mapped(a,prior(k+1),|_:Log|false);law::mapped(b,prior(k+1),|_:Log|false);
    law::mapped(a,next_query(k),|_:Choice|false);law::mapped(b,next_query(k),|_:Choice|false);
}

pub open spec fn uses_rule(a:Law<Log>,k:nat,rule:spec_fn(Log)->Option<Claim>)->bool {
    forall|i:int|0<=i<a.len() ==> next_query(k)((#[trigger] a[i]).0).1==rule(clip(a[i].0,k))
}
pub proof fn public_choice(a:Law<Log>,b:Law<Log>,k:nat,rule:spec_fn(Log)->Option<Claim>)
    requires uses_rule(a,k,rule),uses_rule(b,k,rule),
    ensures law::increment(a,b,prior(k),next_query(k),forget_query())==0,
{
    let recover=|w:Log|(w,rule(w));
    law::refinement(a,b,next_query(k),prior(k),recover);
    law::refinement(a,b,prior(k),next_query(k),forget_query());
}

pub open spec fn charges(a:Law<Log>,b:Law<Log>,k:nat)->(nat,nat) decreases k {
    if k==0 {(0,0)} else {
        let i=(k-1) as nat;let (schedule,feedback)=charges(a,b,i);
        (schedule+law::increment(a,b,prior(i),next_query(i),forget_query()),
         feedback+law::increment(a,b,next_query(i),prior(k),next_query(i)))
    }
}
pub proof fn accounting(a:Law<Log>,b:Law<Log>,k:nat)
    ensures law::variation(project(a,prior(k)),project(b,prior(k)))==charges(a,b,k).0+charges(a,b,k).1,
    decreases k,
{
    if k==0 {
        let opt=law::best(project(a,prior(0)),project(b,prior(0)));let p=|w:Log|opt(prior(0)(w));
        assert forall|w:Log| #[trigger] clip(w,0)==Seq::<QueryReturn>::empty() by {
            assert(clip(w,0) =~= Seq::empty());
        }
        law::mapped(a,prior(0),opt);law::mapped(b,prior(0),opt);
        let ind=confined_boundary::receipt_public_law::indicator(p);
        let value=if opt(Seq::empty()){1nat}else{0nat};
        assert forall|w:Log| #[trigger] ind(w)==value by {assert(clip(w,0) =~= Seq::empty());}
        confined_boundary::finite_oracle::constant(a,ind,value);
        confined_boundary::finite_oracle::constant(b,ind,value);
        assert(law::count(project(a,prior(0)),opt)==weight(a)*value);
        assert(law::count(project(b,prior(0)),opt)==weight(b)*value);
        assert((weight(a)*value)*weight(b)==(weight(b)*value)*weight(a)) by(nonlinear_arith);
        assert(law::variation(project(a,prior(k)),project(b,prior(k)))==0);
    } else {
        let i=(k-1) as nat;
        accounting(a,b,i);
        law::refinement(a,b,prior(i),next_query(i),forget_query());
        assert forall|j:int|0<=j<a.len() implies next_query(i)((#[trigger] a[j]).0)==next_query(i)(clip(a[j].0,k))
            by {nested(a[j].0,i);}
        assert forall|j:int|0<=j<b.len() implies next_query(i)((#[trigger] b[j]).0)==next_query(i)(clip(b[j].0,k))
            by {nested(b[j].0,i);}
        law::refinement(a,b,next_query(i),prior(k),next_query(i));
        assert(charges(a,b,k)==(charges(a,b,i).0+law::increment(a,b,prior(i),next_query(i),forget_query()),
            charges(a,b,i).1+law::increment(a,b,next_query(i),prior(k),next_query(i))));
    }
}

pub open spec fn policy_at(policy:spec_fn(nat,Log)->Option<Claim>,i:nat)->spec_fn(Log)->Option<Claim> {
    |w:Log|policy(i,w)
}
// The same prefix rule is used on both complete populations at each depth.
pub open spec fn shared_through(a:Law<Log>,b:Law<Log>,k:nat,policy:spec_fn(nat,Log)->Option<Claim>)->bool
    decreases k,
{
    if k==0 {true} else {
        let i=(k-1) as nat;
        shared_through(a,b,i,policy) && uses_rule(a,i,policy_at(policy,i)) && uses_rule(b,i,policy_at(policy,i))
    }
}
pub proof fn only_feedback(a:Law<Log>,b:Law<Log>,k:nat,policy:spec_fn(nat,Log)->Option<Claim>)
    requires shared_through(a,b,k,policy),
    ensures charges(a,b,k).0==0,
    decreases k,
{
    if k>0 {
        let i=(k-1) as nat;
        only_feedback(a,b,i,policy);
        public_choice(a,b,i,policy_at(policy,i));
    }
}

pub open spec fn depth(xs:Law<Log>)->nat decreases xs.len() {
    if xs.len()==0{0}else{let n=depth(xs.drop_last());let m=xs.last().0.len();if n>m{n}else{m}}
}
pub proof fn finished(xs:Law<Log>,k:nat)
    requires depth(xs)<=k,
    ensures project(xs,prior(k))==xs,decreases xs.len(),
{
    if xs.len()>0 {
        finished(xs.drop_last(),k);
        assert(xs.drop_last().push(xs.last()) =~= xs);
    }
}
pub open spec fn horizon(a:Law<Log>,b:Law<Log>)->nat {if depth(a)>depth(b){depth(a)}else{depth(b)}}
pub proof fn exact(a:Law<Log>,b:Law<Log>)
    ensures law::variation(a,b)==charges(a,b,horizon(a,b)).0+charges(a,b,horizon(a,b)).1,
{
    let k=horizon(a,b);
    accounting(a,b,k);finished(a,k);finished(b,k);
}

pub open spec fn ideal_label<I:Issuer,F,U,K>(f:Provider<F,U,K>)->spec_fn(Trial<F,U,K>)->Log {
    |t:Trial<F,U,K>|simulated::<I,F,U,K>(t,f,t.public.len()).1
}
pub open spec fn application_score<I:Issuer,F,U,K>(actual:Law<Seq<PublicAttempt>>,sim:Law<Trial<F,U,K>>,
    f:Provider<F,U,K>,test:spec_fn(Seq<VisibleEvent>)->bool)->int {
    let l=law::count(actual,|x:Seq<PublicAttempt>|test(ir::history::<I>(x)));
    let r=law::count(sim,|t:Trial<F,U,K>|test(ir::replay::<I,F,U,K>(
        t.initial,f,t.public,t.private,t.coins,t.public.len()).1));
    (l*weight(sim)) as int-(r*weight(actual)) as int
}
pub open spec fn valid<I:Issuer,F,U,K>(actual:Law<Seq<PublicAttempt>>,sim:Law<Trial<F,U,K>>)->bool {
    &&& forall|i:int|0<=i<actual.len() ==> ir::legal_history::<I>((#[trigger] actual[i]).0)
    &&& forall|i:int|0<=i<sim.len() ==> ({
        let t=(#[trigger] sim[i]).0;t.public.len()<=t.private.len() && t.public.len()<=t.coins.len()})
}
pub proof fn observer<I:Issuer,F,U,K>(actual:Law<Seq<PublicAttempt>>,sim:Law<Trial<F,U,K>>,
    f:Provider<F,U,K>,test:spec_fn(Seq<VisibleEvent>)->bool)
    requires valid::<I,F,U,K>(actual,sim),
    ensures ({
        let a=project(actual,|x:Seq<PublicAttempt>|source::<I>(x));let b=project(sim,ideal_label::<I,F,U,K>(f));
        application_score::<I,F,U,K>(actual,sim,f,test)==law::score(a,b,|w:Log|test(flatten(w)))
    }),
{
    let src=|x:Seq<PublicAttempt>|source::<I>(x);let right=ideal_label::<I,F,U,K>(f);
    let pred=|w:Log|test(flatten(w));
    law::mapped(actual,src,pred);law::mapped(sim,right,pred);
    let s=|x:Seq<PublicAttempt>|test(ir::history::<I>(x));
    let t=|x:Trial<F,U,K>|test(ir::replay::<I,F,U,K>(x.initial,f,x.public,x.private,x.coins,x.public.len()).1);
    assert forall|i:int|0<=i<actual.len() implies s((#[trigger] actual[i]).0)==pred(src(actual[i].0))
        by {original::<I>(actual[i].0);}
    assert forall|i:int|0<=i<sim.len() implies t((#[trigger] sim[i]).0)==pred(right(sim[i].0))
        by {let v=sim[i].0;ideal_path::<I,F,U,K>(v,f,v.public.len());}
    law::equal_scores(actual,s,|x:Seq<PublicAttempt>|pred(src(x)));
    law::equal_scores(sim,t,|x:Trial<F,U,K>|pred(right(x)));
}
// Sharp for the normalized visible log even though the arms can use different
// public schedules, lengths, hidden states, weights and orderings of draws.
pub proof fn application<I:Issuer,F,U,K>(actual:Law<Seq<PublicAttempt>>,sim:Law<Trial<F,U,K>>,
    f:Provider<F,U,K>,test:spec_fn(Seq<VisibleEvent>)->bool)
    requires valid::<I,F,U,K>(actual,sim),
    ensures ({
        let a=project(actual,|x:Seq<PublicAttempt>|source::<I>(x));let b=project(sim,ideal_label::<I,F,U,K>(f));
        let (choices,returns)=charges(a,b,horizon(a,b));let bound=(choices+returns) as int;
        let witness=|es:Seq<VisibleEvent>|law::best(a,b)(read(es));
        &&& -bound<=application_score::<I,F,U,K>(actual,sim,f,test)<=bound
        &&& application_score::<I,F,U,K>(actual,sim,f,witness)==bound
        &&& bound+weight(issuer_overlap::certificate(a,b,weight(a),a))==weight(actual)*weight(sim)
    }),
{
    let src=|x:Seq<PublicAttempt>|source::<I>(x);let right=ideal_label::<I,F,U,K>(f);
    let a=project(actual,src);let b=project(sim,right);
    let witness=|es:Seq<VisibleEvent>|law::best(a,b)(read(es));
    observer::<I,F,U,K>(actual,sim,f,test);observer::<I,F,U,K>(actual,sim,f,witness);
    law::both(a,b,|bs:Log|test(flatten(bs)));exact(a,b);law::covered_mass(a,b);
    assert forall|bs:Log|witness(#[trigger] flatten(bs))==law::best(a,b)(bs) by {lossless(bs);}
    assert((|bs:Log|witness(flatten(bs))) =~= law::best(a,b));
    law::mapped(actual,src,|_:Log|false);law::mapped(sim,right,|_:Log|false);
}

} // verus!
}
