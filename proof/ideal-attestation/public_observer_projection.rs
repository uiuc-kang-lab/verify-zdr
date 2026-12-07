// A projection of one execution preserves the conditional suffix interactions of a lifted viewer.
pub mod public_observer_projection {
use super::*;
use causal_coin_tree::{Tape,fair,fair_support};
use device_prefix::Own;
use device_prefix::endpoints::{End,Prefix};
use measured_application::{Viewer,Transcript,accept,experiment,record};
use trial_sampling::{Sampling,Horizon,sample,tickets,ticket_sum};
use confined_boundary::receipt_channel_hybrid::guess;
verus! {
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(I)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(C)]
pub struct Column<S,V,I,R,C> {
    pub prefix:Prefix<S,V,I>, pub own:Own<S,I,V>, pub sampler:Sampling<End<S,V>,R,C>,
}
pub type View<V,W>=spec_fn(Seq<V>)->Seq<W>;
pub type Place<S,T,V>=spec_fn(End<S,V>)->T;
pub open spec fn endpoint<S,T,V,W>(q:View<V,W>,place:Place<S,T,V>,e:End<S,V>)->End<T,W> {
    (place(e),q(e.1))
}
pub open spec fn show<V,W,P>(q:View<V,W>,t:Transcript<V,P>)->Transcript<W,P> {(q(t.0),t.1)}
pub open spec fn pull<V,W,P,U,A>(q:View<V,W>,v:Viewer<W,P,U,A>)->Viewer<V,P,U,A> {
    Viewer{env:|prefix:Seq<V>,h:History<P>|(v.env)(q(prefix),h),
        host:|prefix:Seq<V>,h:HostHistory<P>,signal:Bytes|(v.host)(q(prefix),h,signal),
        test:|prefix:Seq<V>,h:History<P>|(v.test)(q(prefix),h)}
}
// Only the already disclosed part of a policy seed may select the public projection or viewer.
pub proof fn disclosure<K,Z,V,W,P,U,A>(public:spec_fn(K)->Z,select:spec_fn(Z)->View<V,W>,
    viewer:spec_fn(Z)->Viewer<W,P,U,A>,ka:K,kb:K,xa:Seq<V>,xb:Seq<V>,h:History<P>,hh:HostHistory<P>,signal:Bytes)
    requires public(ka)==public(kb),select(public(ka))(xa)==select(public(kb))(xb),
    ensures ({let a=pull(select(public(ka)),viewer(public(ka)));let b=pull(select(public(kb)),viewer(public(kb)));
        &&& (a.env)(xa,h)==(b.env)(xb,h) && (a.host)(xa,hh,signal)==(b.host)(xb,hh,signal)
        &&& (a.test)(xa,h)==(b.test)(xb,h)}),
{}
// Equality of finite measures after projection; split, reordered or zero-weight rows are allowed.
pub open spec fn image<X,Y>(xs:Law<X>,ys:Law<Y>,q:spec_fn(X)->Y)->bool {
    forall|f:spec_fn(Y)->nat| #[trigger] expectation(ys,f)==expectation(xs,|x:X|f(q(x)))
}
pub proof fn exported<X,Y>(xs:Law<X>,q:spec_fn(X)->Y)
    ensures image(xs,pushforward(xs,q),q),
{assert forall|f:spec_fn(Y)->nat| #[trigger] expectation(pushforward(xs,q),f)==expectation(xs,|x:X|f(q(x))) by {weighted_push(xs,q,f);}}

pub open spec fn resumes<S,T,V,W,I,J,R,C>(a:Column<S,V,I,R,C>,b:Column<T,W,J,R,C>,
    q:View<V,W>,place:Place<S,T,V>,h:Horizon,e:End<S,V>)->bool {
    let z=endpoint(q,place,e);
    &&& (a.prefix.handoff)(e.1)==(b.prefix.handoff)(z.1)
    &&& (a.prefix.handoff)(e.1) ==> (
        (a.sampler.initial)(e)==(b.sampler.initial)(z)
        && forall|i:int,raw:Tape|0<=i<h.rounds && raw.len()==h.bits() ==>
            #[trigger] (a.sampler.draw)(e,i,raw.take((i+1)*h.bits_per_round as int))
            ==(b.sampler.draw)(z,i,raw.take((i+1)*h.bits_per_round as int)))
}
pub open spec fn aligned<S,T,V,W,I,J,R,C>(a:Column<S,V,I,R,C>,b:Column<T,W,J,R,C>,
    q:View<V,W>,place:Place<S,T,V>,h:Horizon)->bool {
    let xs=a.prefix.actual(a.own);let ys=b.prefix.actual(b.own);
    &&& image(xs,ys,|e:End<S,V>|endpoint(q,place,e))
    &&& forall|i:int|0<=i<xs.len() && (#[trigger] xs[i]).1>0 ==> resumes(a,b,q,place,h,xs[i].0)
}
pub proof fn same_ticket<S,T,V,W,I,J,R,C,P,U,A>(a:Column<S,V,I,R,C>,b:Column<T,W,J,R,C>,
    world:World<R,C,P,U,A>,q:View<V,W>,place:Place<S,T,V>,v:Viewer<W,P,U,A>,h:Horizon,e:End<S,V>,raw:Tape)
    requires resumes(a,b,q,place,h,e),raw.len()==h.bits(),
    ensures show(q,record(a.prefix,world,a.sampler,pull(q,v),h,(e,raw)))
        ==record(b.prefix,world,b.sampler,v,h,(endpoint(q,place,e),raw)),
{
    let z=endpoint(q,place,e);let rv=pull(q,v);
    if (a.prefix.handoff)(e.1) {
        let x=rv.bind()(e);let y=v.bind()(z);
        assert(x.env =~= y.env);assert(x.host =~= y.host);assert(x.test =~= y.test);
        let left=sample(a.sampler,rv.bind(),h,e,raw);let right=sample(b.sampler,v.bind(),h,z,raw);
        assert(left.tape =~= right.tape) by {
            assert forall|i:int|0<=i<left.tape.len() implies #[trigger]left.tape[i]==right.tape[i] by {
                assert((a.sampler.draw)(e,i,raw.take((i+1)*h.bits_per_round as int))
                    ==(b.sampler.draw)(z,i,raw.take((i+1)*h.bits_per_round as int)));
            }
        }
        assert(left==right);
    }
}
proof fn agree_rows<X>(rows:Law<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat)
    requires forall|i:int|0<=i<rows.len() && (#[trigger] rows[i]).1>0 ==> f(rows[i].0)==g(rows[i].0),
    ensures expectation(rows,f)==expectation(rows,g),decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.drop_last();
        assert forall|i:int|0<=i<p.len() && (#[trigger] p[i]).1>0 implies f(p[i].0)==g(p[i].0) by {assert(p[i]==rows[i]);}
        agree_rows(p,f,g);let (x,w)=rows.last();assert(rows[rows.len()-1]==rows.last());
        if w==0{assert(w*f(x)==0 && w*g(x)==0) by(nonlinear_arith) requires w==0;}
    }
}
pub proof fn test_on_arm<S,T,V,W,I,J,R,C,P,U,A>(a:Column<S,V,I,R,C>,b:Column<T,W,J,R,C>,
    world:World<R,C,P,U,A>,q:View<V,W>,place:Place<S,T,V>,v:Viewer<W,P,U,A>,h:Horizon,test:spec_fn(Transcript<W,P>)->nat)
    requires aligned(a,b,q,place,h),
    ensures ({let rich=experiment(a.prefix,a.own,world,a.sampler,pull(q,v),h);
        let coarse=experiment(b.prefix,b.own,world,b.sampler,v,h);
        expectation(coarse,test)==expectation(rich,|t:Transcript<V,P>|test(show(q,t)))}),
{
    let xs=a.prefix.actual(a.own);let ys=b.prefix.actual(b.own);let bits=fair(h.bits());
    let project=|e:End<S,V>|endpoint(q,place,e);
    let xr=|z:(End<S,V>,Tape)|record(a.prefix,world,a.sampler,pull(q,v),h,z);
    let yr=|z:(End<T,W>,Tape)|record(b.prefix,world,b.sampler,v,h,z);
    let rich=|t:Transcript<V,P>|test(show(q,t));
    let f=|z:(End<S,V>,Tape)|rich(xr(z));let g=|z:(End<T,W>,Tape)|test(yr(z));
    let left=|e:End<S,V>|expectation(bits,|raw:Tape|f((e,raw)));
    let right=|z:End<T,W>|expectation(bits,|raw:Tape|g((z,raw)));
    weighted_push(tickets(xs,h.bits()),xr,rich);weighted_push(tickets(ys,h.bits()),yr,test);
    ticket_sum(xs,h.bits(),f);ticket_sum(ys,h.bits(),g);fair_support(h.bits());
    assert forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 implies left(xs[i].0)==right(project(xs[i].0)) by {
        let e=xs[i].0;let z=project(e);
        let ff=|raw:Tape|f((e,raw));let gg=|raw:Tape|g((z,raw));
        assert forall|j:int|0<=j<bits.len() && (#[trigger]bits[j]).1>0 implies ff(bits[j].0)==gg(bits[j].0) by {
            same_ticket(a,b,world,q,place,v,h,e,bits[j].0);
        }
        agree_rows(bits,ff,gg);
    }
    agree_rows(xs,left,|e:End<S,V>|right(project(e)));
    assert(expectation(ys,right)==expectation(xs,|e:End<S,V>|right(project(e))));
}
pub proof fn arm<S,T,V,W,I,J,R,C,P,U,A>(a:Column<S,V,I,R,C>,b:Column<T,W,J,R,C>,
    world:World<R,C,P,U,A>,q:View<V,W>,place:Place<S,T,V>,v:Viewer<W,P,U,A>,h:Horizon)
    requires aligned(a,b,q,place,h),
    ensures ({let rich=experiment(a.prefix,a.own,world,a.sampler,pull(q,v),h);
        let coarse=experiment(b.prefix,b.own,world,b.sampler,v,h);
        &&& image(rich,coarse,|t:Transcript<V,P>|show(q,t))
        &&& weight(rich)==weight(coarse) && accept(pull(q,v),rich)==accept(v,coarse)}),
{
    let rich=experiment(a.prefix,a.own,world,a.sampler,pull(q,v),h);let coarse=experiment(b.prefix,b.own,world,b.sampler,v,h);
    assert forall|f:spec_fn(Transcript<W,P>)->nat| #[trigger]expectation(coarse,f)==expectation(rich,|t:Transcript<V,P>|f(show(q,t))) by {
        test_on_arm(a,b,world,q,place,v,h,f);
    }
    let project=|t:Transcript<V,P>|show(q,t);
    assert forall|f:spec_fn(Transcript<W,P>)->nat| #[trigger] expectation(coarse,f)==expectation(rich,|t:Transcript<V,P>|f(project(t))) by {
        test_on_arm(a,b,world,q,place,v,h,f);
        assert((|t:Transcript<V,P>|f(project(t))) =~= (|t:Transcript<V,P>|f(show(q,t))));
    }
    assert(image(rich,coarse,project));
    let one=|_:Transcript<W,P>|1nat;test_on_arm(a,b,world,q,place,v,h,one);
    finite_oracle::constant(coarse,one,1);finite_oracle::constant(rich,|t:Transcript<V,P>|one(show(q,t)),1);
    let yes=|t:Transcript<W,P>|if (v.test)(t.0,t.1){1nat}else{0nat};test_on_arm(a,b,world,q,place,v,h,yes);
    assert((|t:Transcript<V,P>|yes(show(q,t))) =~= (|t:Transcript<V,P>|if (pull(q,v).test)(t.0,t.1){1nat}else{0nat}));
    assert(weight(rich)==weight(coarse));assert(accept(v,coarse)==accept(pull(q,v),rich));
}
// With a single executed prefix there is no second setup law to relate.
// Derive the coarse law directly by reading that very run's completed transcript.
pub open spec fn direct<S,V,W,I,R,C,P,U,A>(a:Column<S,V,I,R,C>,world:World<R,C,P,U,A>,
    q:View<V,W>,v:Viewer<W,P,U,A>,h:Horizon)->Law<Transcript<W,P>> {
    pushforward(tickets(a.prefix.actual(a.own),h.bits()),|z:(End<S,V>,Tape)|
        show(q,record(a.prefix,world,a.sampler,pull(q,v),h,z)))
}
proof fn compose<X,Y,Z>(xs:Law<X>,f:spec_fn(X)->Y,g:spec_fn(Y)->Z)
    ensures pushforward(pushforward(xs,f),g)==pushforward(xs,|x:X|g(f(x))),decreases xs.len(),
{
    if xs.len()>0 {let p=xs.drop_last();compose(p,f,g);
        assert(pushforward(xs,f).drop_last() =~= pushforward(p,f));
        assert(pushforward(xs,f).last()==(f(xs.last().0),xs.last().1));
        assert(pushforward(xs,f).len()>0);
    }else{assert(pushforward(xs,f).len()==0);}
}
pub proof fn one_run<S,V,W,I,R,C,P,U,A>(a:Column<S,V,I,R,C>,world:World<R,C,P,U,A>,
    q:View<V,W>,v:Viewer<W,P,U,A>,h:Horizon)
    ensures ({let rich=experiment(a.prefix,a.own,world,a.sampler,pull(q,v),h);let coarse=direct(a,world,q,v,h);
        &&& coarse==pushforward(rich,|t:Transcript<V,P>|show(q,t))
        &&& weight(coarse)==weight(rich) && accept(v,coarse)==accept(pull(q,v),rich)}),
{
    let lift=pull(q,v);let make=|z:(End<S,V>,Tape)|record(a.prefix,world,a.sampler,lift,h,z);
    let project=|t:Transcript<V,P>|show(q,t);
    compose(tickets(a.prefix.actual(a.own),h.bits()),make,project);
    let rich=experiment(a.prefix,a.own,world,a.sampler,lift,h);let coarse=direct(a,world,q,v,h);
    let make_project=|z:(End<S,V>,Tape)|show(q,record(a.prefix,world,a.sampler,lift,h,z));
    assert((|z:(End<S,V>,Tape)|project(make(z))) =~= make_project);
    assert(coarse==pushforward(rich,project));
    let yes=|t:Transcript<W,P>|if (v.test)(t.0,t.1){1nat}else{0nat};
    weighted_push(rich,project,yes);
    assert((|t:Transcript<V,P>|yes(project(t))) =~= (|t:Transcript<V,P>|if (lift.test)(t.0,t.1){1nat}else{0nat}));
    assert(weight(coarse)==weight(rich));assert(accept(v,coarse)==accept(lift,rich));
}
pub proof fn application<S,T,V,W,I,J,L,R,C,D,P,U,A>(
    al:Column<S,V,I,L,C>,bl:Column<T,W,J,L,C>,ar:Column<S,V,I,R,D>,br:Column<T,W,J,R,D>,
    wl:World<L,C,P,U,A>,wr:World<R,D,P,U,A>,q:View<V,W>,pl:Place<S,T,V>,pr:Place<S,T,V>,
    v:Viewer<W,P,U,A>,h:Horizon,w:nat,c:nat)
    requires aligned(al,bl,q,pl,h),aligned(ar,br,q,pr,h),
        ({let lift=pull(q,v);let l=experiment(al.prefix,al.own,wl,al.sampler,lift,h);
          let r=experiment(ar.prefix,ar.own,wr,ar.sampler,lift,h);let x=accept(lift,l);let y=accept(lift,r);
          &&& weight(l)==w && weight(r)==w && x<=w && y<=w && x<=y+c && y<=x+c}),
    ensures ({let l=experiment(bl.prefix,bl.own,wl,bl.sampler,v,h);let r=experiment(br.prefix,br.own,wr,br.sampler,v,h);
        let x=accept(v,l);let y=accept(v,r);&&& weight(l)==w && weight(r)==w && x<=w && y<=w
        &&& x<=y+c && y<=x+c && guess(x,y,w)<=w+c && guess(y,x,w)<=w+c}),
{
    arm(al,bl,wl,q,pl,v,h);arm(ar,br,wr,q,pr,v,h);
}
}
}
