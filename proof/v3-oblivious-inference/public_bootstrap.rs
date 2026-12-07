//! Compose the stopped application game with a public, causally selected pre-input transcript.
use super::*;
use vstd::prelude::*;

verus! {
pub struct Row<P> {pub visible:P,pub retired:nat}
pub struct Prefix<P> {pub rows:Seq<Row<P>>,pub retired:nat}
pub open spec fn empty<P>()->Prefix<P> {Prefix{rows:seq![],retired:0}}
pub type Next<P,C>=spec_fn(Prefix<P>,C)->Row<P>;
pub type Stop<P>=spec_fn(Prefix<P>)->bool;

// Public randomness and information available so far determine each observation
// and the decision to stop. There is no argument for the pending private action.
pub open spec fn sample<P,C>(next:Next<P,C>,stop:Stop<P>,s:Prefix<P>,tape:Seq<C>)->Prefix<P>
    decreases tape.len(),
{
    if tape.len()==0 || stop(s) {s} else {
        let r=next(s,tape[0]);
        sample(next,stop,Prefix{rows:s.rows.push(r),retired:s.retired+r.retired},tape.skip(1))
    }
}
pub proof fn stopped_prefix<P,C>(next:Next<P,C>,stop:Stop<P>,s:Prefix<P>,past:Seq<C>,future:Seq<C>)
    requires stop(sample(next,stop,s,past)),
    ensures sample(next,stop,s,past+future)==sample(next,stop,s,past),
    decreases past.len(),
{
    if past.len()>0 && !stop(s) {
        let row=next(s,past[0]);let after=Prefix{rows:s.rows.push(row),retired:s.retired+row.retired};
        assert((past+future).skip(1) =~= past.skip(1)+future);
        stopped_prefix(next,stop,after,past.skip(1),future);
    }
}

pub open spec fn total<P>(rows:Seq<Row<P>>)->nat decreases rows.len() {
    if rows.len()==0 {0} else {total(rows.drop_last())+rows.last().retired}
}
pub proof fn prefix_counter<P,C>(next:Next<P,C>,stop:Stop<P>,s:Prefix<P>,tape:Seq<C>)
    requires s.retired==total(s.rows),
    ensures ({
        let end=sample(next,stop,s,tape);
        &&& end.retired==total(end.rows)
        &&& end.rows.len()>=s.rows.len()
    }),
    decreases tape.len(),
{
    if tape.len()>0 && !stop(s) {
        let r=next(s,tape[0]);
        let after=Prefix{rows:s.rows.push(r),retired:s.retired+r.retired};
        let end=sample(next,stop,s,tape);
        assert(after.rows.drop_last() =~= s.rows);
        assert(after.rows.last()==r);
        prefix_counter(next,stop,after,tape.skip(1));
        assert(end==sample(next,stop,after,tape.skip(1)));
    }
}

// For each prefix select arbitrary experiment/strategy coins, protected state
// and adaptive environment, host and test. They may all retain the complete
// public prefix in their closures. Only the continuation can select a private action.
pub type Continuation<P,R,A>=spec_fn(Prefix<P>)->prob::Law<game::Trial<R,A>>;
pub open spec fn branch<P,M,R,A,T,L>(z:game::Model<M,R,A,T>,initial:(M,L),
    seeds:spec_fn(nat)->T,step:Step<L,A>,cost:Charge<game::State<M,R>,(bool,T),game::Request,A,L>,
    cont:Continuation<P,R,A>,p:Prefix<P>)->(nat,nat,nat) {
    let score=|e|super::application_trial(z,initial.0,seeds,step,cost,Ledger{local:initial.1,work:p.retired},e);
    (prob::expectation(cont(p),|e|score(e).0),prob::expectation(cont(p),|e|score(e).1),
     prob::expectation(cont(p),|e|score(e).2))
}
// A controller may terminate the public experiment before submitting any
// action. It may still accept/display a prefix-only test of the entire startup.
pub open spec fn aborted<P>(p:Prefix<P>,test:spec_fn(Prefix<P>)->bool,denom:nat)->(nat,nat,nat) {
    let yes=if test(p) {denom} else {0nat}; (yes,yes,0nat)
}
pub proof fn conditional<P,M,R,A,T,L>(z:game::Model<M,R,A,T>,initial:(M,L),seeds:spec_fn(nat)->T,
    step:Step<L,A>,cost:Charge<game::State<M,R>,(bool,T),game::Request,A,L>,cont:Continuation<P,R,A>,p:Prefix<P>)
    ensures ({
        let v=branch(z,initial,seeds,step,cost,cont,p);
        &&& v.0<=v.1+v.2 && v.1<=v.0+v.2
        &&& v.2==0 ==> v.0==v.1
    }),
{
    super::advantage(z,initial.0,seeds,step,cost,Ledger{local:initial.1,work:p.retired},cont(p));
}
pub struct Seed<C,H> {pub tape:Seq<C>,pub leftover:H}

proof fn mass<C>(law:prob::Law<C>,denom:nat,n:spec_fn(C)->nat)
    requires forall|i:int| 0<=i<law.len() ==> n(#[trigger] law[i].0)==denom,
    ensures prob::expectation(law,n)==prob::weight(law)*denom,
    decreases law.len(),
{
    if law.len()>0 {
        assert(law.last()==law[law.len()-1]);
        assert(n(law.last().0)==denom);
        assert forall|i:int| 0<=i<law.drop_last().len() implies n(#[trigger] law.drop_last()[i].0)==denom by {
            assert(law.drop_last()[i]==law[i]);
        }
        mass(law.drop_last(),denom,n);
        assert((prob::weight(law.drop_last())+law.last().1)*denom==
               prob::weight(law.drop_last())*denom+law.last().1*denom) by (nonlinear_arith);
        assert(prob::expectation(law,n)==prob::expectation(law.drop_last(),n)+law.last().1*n(law.last().0));
    } else {assert(prob::weight(law)*denom==0) by(nonlinear_arith) requires prob::weight(law)==0;}
}

pub proof fn mixture<P,C,H,M,R,A,T,L>(law:prob::Law<Seed<C,H>>,denom:nat,next:Next<P,C>,stop:Stop<P>,
    go:spec_fn(Prefix<P>)->bool,prefix_test:spec_fn(Prefix<P>)->bool,
    z:game::Model<M,R,A,T>,init:spec_fn(Prefix<P>,H)->(M,L),seeds:spec_fn(nat)->T,step:Step<L,A>,
    cost:Charge<game::State<M,R>,(bool,T),game::Request,A,L>,cont:Continuation<P,R,A>)
    requires prob::weight(law)>0,denom>0,
        forall|i:int| 0<=i<law.len() ==> stop(sample(next,stop,empty(),(#[trigger] law[i]).0.tape)),
        forall|i:int| 0<=i<law.len() ==> ({
            let p=sample(next,stop,empty(),(#[trigger] law[i]).0.tape);
            go(p) ==> prob::weight(cont(p))==denom
        }),
    ensures ({
        let boot=|s:Seed<C,H>|sample(next,stop,empty(),s.tape);
        let scores=|s:Seed<C,H>|{
            let p=boot(s);
            if go(p) {branch(z,init(p,s.leftover),seeds,step,cost,cont,p)}
            else {aborted(p,prefix_test,denom)}
        };
        let actual=prob::expectation(law,|s|scores(s).0);
        let ideal=prob::expectation(law,|s|scores(s).1);
        let failed=prob::expectation(law,|s|scores(s).2);
        &&& actual<=ideal+failed && ideal<=actual+failed
        &&& failed==0 ==> actual==ideal
        &&& prob::expectation(law,|s|if go(boot(s)) {prob::weight(cont(boot(s)))} else {denom})
            ==prob::weight(law)*denom
    }),
{
    let boot=|s:Seed<C,H>|sample(next,stop,empty(),s.tape);
    let scores=|s:Seed<C,H>|{
        let p=boot(s);
        if go(p) {branch(z,init(p,s.leftover),seeds,step,cost,cont,p)}
        else {aborted(p,prefix_test,denom)}
    };
    assert forall|s:Seed<C,H>| ({
        let v=#[trigger] scores(s); v.0<=v.1+v.2 && v.1<=v.0+v.2
    }) by {
        let p=boot(s);
        if go(p) {conditional(z,init(p,s.leftover),seeds,step,cost,cont,p);}
    }
    super::sum(law,scores);
    mass(law,denom,|s|if go(boot(s)) {prob::weight(cont(boot(s)))} else {denom});
}

// Work by already-launched processes after the boundary stays in the current
// observation, including the receipt stamp. Only its pre-boundary work is prepaid.
pub proof fn residual<P,L,A>(p:Prefix<P>,prior:nat,local:L,step:Step<L,A>,a:A,raw:game::Public)
    ensures ({
        let now=step(local,a,raw).1;
        let out=account(step,Ledger{local,work:p.retired+prior},a,raw);
        &&& out.0.work==p.retired+prior+now && out.1.0.0==raw.0.0+p.retired+prior+now
        &&& raw.1 matches Some(t) ==> out.1.1==Some(t+p.retired+prior+now)
        &&& raw.1==Some(raw.0.0) ==> out.1.1==Some(out.1.0.0)
    }),
{}

// The common marginal can be sampled independently in two deployments. On
// their product law each projection gives the same unnormalized test score.
pub open spec fn left_draw<P>()->prob::Choice<Prefix<P>,Prefix<P>,Prefix<P>> {
    prob::Choice::Leaf(|p|p)
}
pub open spec fn right_draw<P>()->prob::Choice<Prefix<P>,Prefix<P>,Prefix<P>> {
    prob::Choice::Signature(|p|p)
}
pub proof fn independent_marginals<P>(law:prob::Law<Prefix<P>>,test:spec_fn(Prefix<P>)->nat)
    ensures prob::paired(law,law,left_draw(),test)==prob::paired(law,law,right_draw(),test),
        prob::paired(law,law,left_draw(),test)==prob::weight(law)*prob::expectation(law,test),
{
    let left=left_draw::<P>();let right=right_draw::<P>();
    prob::one_step(law,law,left,test);
    prob::one_step(law,law,right,test);
    if let prob::Choice::Leaf(f)=left {
        let g=|x:Prefix<P>|test(f(x));
        assert forall|x:Prefix<P>| #[trigger] g(x)==test(x) by {}
        prob::agree(law,g,test);
    }
    if let prob::Choice::Signature(f)=right {
        let g=|x:Prefix<P>|test(f(x));
        assert forall|x:Prefix<P>| #[trigger] g(x)==test(x) by {}
        prob::agree(law,g,test);
    }
}

// Even a genuinely public bootstrap can predict a subsequent *chosen* input.
// Conditioning on that later selection does not preserve its original marginal.
pub proof fn adaptive_selection()
    ensures ({
        let law:prob::Law<bool>=seq![(false,1nat),(true,1nat)];
        let public_work=|coin:bool|if coin {11nat} else {7nat};
        let chosen=|coin:bool|public_work(coin)==11;
        &&& prob::weight(law)==2
        &&& prob::expectation(law,|c|if chosen(c) {1nat} else {0nat})==1
        &&& prob::expectation(law,|c|if chosen(c) {public_work(c)} else {0nat})==11
        &&& prob::expectation(law,|c|if !chosen(c) {public_work(c)} else {0nat})==7
    }),
{
    reveal_with_fuel(prob::weight,3);
    reveal_with_fuel(prob::expectation,3);
    let law:prob::Law<bool>=seq![(false,1nat),(true,1nat)];
    assert(law.last()==(true,1nat));
    assert(law.drop_last() =~= seq![(false,1nat)]);
    assert(law.drop_last().last()==(false,1nat));
    assert(law.drop_last().drop_last().len()==0);
}

// A qualification run draws its fixture only at a reached input opening.
// Materialize the selected arms, retaining the full setup draw (which can
// contain hidden surviving state). Setup aborts expose no fixture selection.
pub open spec fn opening_trials<X>(xs:prob::Law<X>,opens:spec_fn(X)->bool)
    ->prob::Law<(X,Option<bool>)> decreases xs.len(),
{
    if xs.len()==0 {seq![]} else {
        let prior=opening_trials(xs.drop_last(),opens);let (x,w)=xs.last();
        if opens(x) {prior.push(((x,Some(false)),w)).push(((x,Some(true)),w))}
        else {prior.push(((x,None),2*w))}
    }
}
pub open spec fn selected_test<X>(which:Option<bool>,test:spec_fn(X)->nat)->spec_fn((X,Option<bool>))->nat {
    |v:(X,Option<bool>)|if v.1==which {test(v.0)} else {0nat}
}
proof fn appended<X>(xs:prob::Law<X>,x:X,w:nat,test:spec_fn(X)->nat)
    ensures prob::expectation(xs.push((x,w)),test)==prob::expectation(xs,test)+w*test(x),
{
    assert(xs.push((x,w)).drop_last() =~= xs);
    assert(xs.push((x,w)).last()==(x,w));
}
pub proof fn fresh_opening<X>(xs:prob::Law<X>,opens:spec_fn(X)->bool,test:spec_fn(X)->nat)
    ensures ({
        let trials=opening_trials(xs,opens);
        let reached=prob::expectation(xs,|x|if opens(x) {test(x)} else {0nat});
        &&& prob::expectation(trials,selected_test(Some(false),test))==reached
        &&& prob::expectation(trials,selected_test(Some(true),test))==reached
        &&& prob::expectation(trials,selected_test(None,test))==
            2*prob::expectation(xs,|x|if opens(x) {0nat} else {test(x)})
    }),
    decreases xs.len(),
{
    if xs.len()>0 {
        let base=xs.drop_last();let (x,w)=xs.last();let prev=opening_trials(base,opens);
        assert(xs =~= base.push((x,w)));
        appended(base,x,w,|x:X|if opens(x) {test(x)} else {0nat});
        appended(base,x,w,|x:X|if opens(x) {0nat} else {test(x)});
        fresh_opening(base,opens,test);
        let left=selected_test(Some(false),test);let right=selected_test(Some(true),test);
        let abort=selected_test(None,test);
        if opens(x) {
            let a=(x,Some(false));let b=(x,Some(true));let next=prev.push((a,w));
            appended(prev,a,w,left);appended(next,b,w,left);
            appended(prev,a,w,right);appended(next,b,w,right);
            appended(prev,a,w,abort);appended(next,b,w,abort);
        } else {
            let a=(x,None);appended(prev,a,2*w,left);appended(prev,a,2*w,right);appended(prev,a,2*w,abort);
            assert((2*w)*test(x)==2*(w*test(x))) by(nonlinear_arith);
        }
    }
}

// Quantify a physical selector that may depend on surviving setup state.
// Counts have denominator 2*d per setup draw, including pre-opening aborts.
pub open spec fn draw_vote<X>(x:X,opens:spec_fn(X)->bool,d:nat,q:nat,
    test:spec_fn(X,Option<bool>)->bool)->nat {
    if !opens(x) {if test(x,None) {2*d} else {0nat}} else {
        (if test(x,Some(true)) {q} else {0nat})+
        (if test(x,Some(false)) {(2*d-q) as nat} else {0nat})
    }
}
pub open spec fn draw_bias<X>(x:X,opens:spec_fn(X)->bool,d:nat,q:nat)->nat {
    if !opens(x) {0nat} else if q>=d {(q-d) as nat} else {(d-q) as nat}
}
pub proof fn selector_loss<X>(xs:prob::Law<X>,opens:spec_fn(X)->bool,d:nat,
    yes:spec_fn(X)->nat,test:spec_fn(X,Option<bool>)->bool)
    requires forall|i:int| 0<=i<xs.len() && opens((#[trigger] xs[i]).0) ==> yes(xs[i].0)<=2*d,
    ensures ({
        let actual=prob::expectation(xs,|x|draw_vote(x,opens,d,yes(x),test));
        let ideal=prob::expectation(xs,|x|draw_vote(x,opens,d,d,test));
        let bias=prob::expectation(xs,|x|draw_bias(x,opens,d,yes(x)));
        &&& actual<=ideal+bias && ideal<=actual+bias
    }),
    decreases xs.len(),
{
    if xs.len()>0 {
        let pre=xs.drop_last();let (x,w)=xs.last();let q=yes(x);
        assert(xs.last()==xs[xs.len()-1]);
        assert forall|i:int| 0<=i<pre.len() && opens((#[trigger] pre[i]).0) implies yes(pre[i].0)<=2*d
            by {assert(pre[i]==xs[i]);}
        selector_loss(pre,opens,d,yes,test);
        let a=draw_vote(x,opens,d,q,test);let b=draw_vote(x,opens,d,d,test);let e=draw_bias(x,opens,d,q);
        assert(a<=b+e && b<=a+e);
        assert(w*a<=w*b+w*e && w*b<=w*a+w*e) by(nonlinear_arith)
            requires a<=b+e,b<=a+e;
    }
}

// Equal pooled frequencies cannot justify a secret-dependent prefix law:
// at a distinct observed total a prefix-only distinguisher wins even if the
// subsequent application takes no step.
pub open spec fn matches_count<P>(count:nat)->spec_fn(Prefix<P>)->nat {
    |p:Prefix<P>|if p.retired==count {1nat} else {0nat}
}
proof fn unit_vote<X>(x:X,test:spec_fn(X)->nat)
    ensures prob::expectation(seq![(x,1nat)],test)==test(x),
{
    let d=seq![(x,1nat)];
    assert(d.last()==(x,1nat));
    assert(d.drop_last().len()==0);
    assert(prob::expectation(d.drop_last(),test)==0);
    assert(prob::expectation(d,test)==prob::expectation(d.drop_last(),test)+d.last().1*test(d.last().0));
}
pub proof fn distinct_point_masses<P>(left:Prefix<P>,right:Prefix<P>)
    requires left.retired!=right.retired,
    ensures prob::expectation(seq![(left,1nat)],matches_count(left.retired))==1,
            prob::expectation(seq![(right,1nat)],matches_count(left.retired))==0,
{
    unit_vote(left,matches_count(left.retired));
    unit_vote(right,matches_count(left.retired));
}
}
