// Appended to the full joint header/callback experiment, with its actual source trials and guessing convention.
pub mod prefix_application {
use super::*;
use application_prefix::{Word,Tree,TestCut,valid,credited,compare};
use stopped_public_law::{yes,bounds,Feed,Prelude};
use stopped_public_observer::{cut,Rule,Cut};
use trial_sampling::{Horizon,trials};
use joint_bound::Plan;
use header_round::Visible;
use confined_boundary::receipt_channel_hybrid::guess;
verus! {
pub open spec fn words<V,S,C,P,U,A,E>(world:World<S,C,P,U,A>,ts:Law<Trial<S,C,P,U,A>>,
      pre:Seq<V>,out:Prelude<V,E>,feed:Feed<V,P,E>)->Law<Word<E>>{
    pushforward(ts,|t:Trial<S,C,P,U,A>|stopped_public_law::host_stream(
        (pre,run(world,t.env,t.host,t.state,Seq::empty(),t.tape)),out,feed))
}
pub open spec fn observer<K,V,P,E>(s:K,rule:Rule<K,E>,pre:Seq<V>,out:Prelude<V,E>,feed:Feed<V,P,E>,
      f:TestCut<E>)->Test<P>{
    |h:History<P>|f(cut(s,rule,stopped_public_law::host_stream((pre,h),out,feed)))
}
pub open spec fn shared<S,C,P,U,A>(ts:Law<Trial<S,C,P,U,A>>,env:Env<P,U>,host:Host<P,A>)->bool {
    forall|i:int|0<=i<ts.len() && (#[trigger]ts[i]).1>0 ==> ts[i].0.env==env && ts[i].0.host==host
}
// The same earlier private history selects the same environment submission. The host sees
// only public history and the explicit signal. No paired trace or future draw is an input.
pub open spec fn one_strategy<L,C,R,T,P,U,A>(ls:Law<Trial<L,C,P,U,A>>,rs:Law<Trial<R,T,P,U,A>>)->bool{
    forall|i:int,j:int|0<=i<ls.len() && 0<=j<rs.len() && (#[trigger]ls[i]).1>0 && (#[trigger]rs[j]).1>0 ==> {
        &&& ls[i].0.host==rs[j].0.host && ls[i].0.env==rs[j].0.env
    }
}
pub proof fn same_choice<L,C,R,T,P,U,A>(l:Trial<L,C,P,U,A>,r:Trial<R,T,P,U,A>,x:History<P>,y:History<P>,signal:Bytes)
    requires l.host==r.host,l.env==r.env,host_history(x)==host_history(y),
    ensures (l.host)(host_history(x),signal)==(r.host)(host_history(y),signal),
            x==y ==> (l.env)(x)==(r.env)(y),
{}
pub open spec fn selected<S,C,P,U,A>(ts:Law<Trial<S,C,P,U,A>>,f:Test<P>)->bool {
    forall|i:int|0<=i<ts.len() && (#[trigger]ts[i]).1>0 ==> ts[i].0.test==f
}
pub open spec fn votes<K,E>(xs:Law<Word<E>>,s:K,rule:Rule<K,E>,f:TestCut<E>)->nat{
    yes(pushforward(xs,|x:Word<E>|cut(s,rule,x)),f)
}
pub proof fn matches_test<K,V,S,C,P,U,A,E>(world:World<S,C,P,U,A>,ts:Law<Trial<S,C,P,U,A>>,
    s:K,rule:Rule<K,E>,pre:Seq<V>,out:Prelude<V,E>,feed:Feed<V,P,E>,f:TestCut<E>)
    requires selected(ts,observer(s,rule,pre,out,feed,f)),
    ensures weight(words(world,ts,pre,out,feed))==weight(ts),
            votes(words(world,ts,pre,out,feed),s,rule,f)==shared_bit::accepts(world,ts),
{
    let public=|t:Trial<S,C,P,U,A>|stopped_public_law::host_stream((pre,run(world,t.env,t.host,t.state,Seq::empty(),t.tape)),out,feed);
    let see=|x:Word<E>|cut(s,rule,x);
    let pick=|x:Word<E>|f(see(x));
    stopped_public_law::test(ts,public,pick);
    stopped_public_law::test(words(world,ts,pre,out,feed),see,f);
    let pass=|t:Trial<S,C,P,U,A>|pick(public(t));
    let vote=|t:Trial<S,C,P,U,A>|if pass(t){1nat}else{0nat};
    let ordinary=|t:Trial<S,C,P,U,A>|bit(world,t);
    assert forall|i:int|0<=i<ts.len() && ts[i].1>0 implies #[trigger]vote(ts[i].0)==ordinary(ts[i].0) by {
        assert(ts[i].0.test==observer(s,rule,pre,out,feed,f));
    }
    positive(ts,vote,ordinary);
    assert(yes(ts,pass)==expectation(ts,vote));
}
proof fn positive<T>(xs:Law<T>,f:spec_fn(T)->nat,g:spec_fn(T)->nat)
    requires forall|i:int|0<=i<xs.len() && xs[i].1>0 ==> #[trigger]f(xs[i].0)==g(xs[i].0),
    ensures expectation(xs,f)==expectation(xs,g), decreases xs.len(),
{
    if xs.len()>0 {let p=xs.drop_last();assert(xs.last()==xs[xs.len()-1]);
        assert forall|i:int|0<=i<p.len() && p[i].1>0 implies #[trigger]f(p[i].0)==g(p[i].0) by {assert(p[i]==xs[i]);}
        positive(p,f,g);if xs.last().1>0{assert(f(xs.last().0)==g(xs.last().0));}
    }
}
pub open spec fn lost<K,E>(tree:Tree<E>,s:K,rule:Rule<K,E>,w:nat,n:nat)->nat {
    (w-credited(tree,s,rule,Seq::empty(),w,n,|_:Cut<E>|true)) as nat
}
pub open spec fn cert<K,E>(tree:Tree<E>,active:Law<Word<E>>,base:Law<Word<E>>,s:K,rule:Rule<K,E>,n:nat)->bool {
    weight(active)==weight(base) && valid(tree,active,base,s,rule,Seq::empty(),weight(active),n)
}
pub proof fn application<Z,S,R,C,T,M,U,A,D,B,Q,G,K,O,F,Key,V,E,SL,CL,SR,CR>(
    left:Plan<Z,S,(M,G),C,(D,K),F,U,A>,right:Plan<Z,R,(M,G),T,(D,K),F,U,A>,
    prepare:shared_bit::Prepare<M,U,A,D,B,Q>,finish:shared_bit::Finish<B,O,M,Visible<F>>,
    real_oracle:shared_bit::Oracle<G,Q,K,O>,dummy_oracle:shared_bit::Oracle<G,Q,K,O>,
    setup:Law<Z>,n:nat,eps:nat,
    active_l:World<SL,CL,Visible<F>,U,A>,active_r:World<SR,CR,Visible<F>,U,A>,
    ls:Law<Trial<SL,CL,Visible<F>,U,A>>,rs:Law<Trial<SR,CR,Visible<F>,U,A>>,
    env:Env<Visible<F>,U>,host:Host<Visible<F>,A>,s:Key,rule:Rule<Key,E>,
    pre:Seq<V>,out:Prelude<V,E>,feed:Feed<V,Visible<F>,E>,f:TestCut<E>,tl:Tree<E>,tr:Tree<E>,depth:nat)
    requires weight(setup)>0,
        left.arm.width==right.arm.width,left.arm.observer==right.arm.observer,left.arm.game==right.arm.game,
        left.arm.right==shared_bit::driver(prepare,finish,real_oracle),right.arm.right==shared_bit::driver(prepare,finish,dummy_oracle),
        forall|k:nat| k<n ==> #[trigger]left.ready(setup,k),
        forall|k:nat| k<n ==> #[trigger]right.ready(setup,k),
        ({
            let a=left.arm;let common=trials(a.game,a.observer,Horizon{rounds:n,bits_per_round:a.width},setup);
            let x=shared_bit::accepts(a.right,common);let y=shared_bit::accepts(right.arm.right,common);let w=weight(common);
            &&& guess(x,y,w)<=guess(y,x,w)+2*eps && guess(y,x,w)<=guess(x,y,w)+2*eps
        }),
        shared(ls,env,host),shared(rs,env,host),
        ({
            let a=left.arm;let b=right.arm;let h=Horizon{rounds:n,bits_per_round:a.width};
            let live=trials(a.source,a.observer,h,setup);let ideal=trials(b.source,b.observer,h,setup);
            let vote=observer(s,rule,pre,out,feed,f);
            &&& shared(live,env,host) && shared(ideal,env,host)
            &&& selected(live,vote) && selected(ideal,vote)
            &&& cert(tl,words(active_l,ls,pre,out,feed),words(a.left,live,pre,out,feed),s,rule,depth)
            &&& cert(tr,words(active_r,rs,pre,out,feed),words(b.left,ideal,pre,out,feed),s,rule,depth)
        }),
    ensures ({
        let l=words(active_l,ls,pre,out,feed);let r=words(active_r,rs,pre,out,feed);let w=weight(l);
        let x=votes(l,s,rule,f);let y=votes(r,s,rule,f);
        let cost=lost(tl,s,rule,w,depth)+left.limit(setup,n)+eps+right.limit(setup,n)+lost(tr,s,rule,w,depth);
        &&& one_strategy(ls,rs)
        &&& weight(r)==w && w==weight(setup)*finite_oracle::power(2,n*left.arm.width) && w>0
        &&& bounds(x,y,w,cost) && guess(x,y,w)<=w+cost && guess(y,x,w)<=w+cost
    }),
{
    joint_bound::application(left,right,prepare,finish,real_oracle,dummy_oracle,setup,n,eps);
    let a=left.arm;let b=right.arm;let h=Horizon{rounds:n,bits_per_round:a.width};
    let live=trials(a.source,a.observer,h,setup);let ideal=trials(b.source,b.observer,h,setup);
    let l=words(active_l,ls,pre,out,feed);let r=words(active_r,rs,pre,out,feed);
    let bl=words(a.left,live,pre,out,feed);let br=words(b.left,ideal,pre,out,feed);
    matches_test(a.left,live,s,rule,pre,out,feed,f);matches_test(b.left,ideal,s,rule,pre,out,feed,f);
    compare(tl,l,bl,s,rule,depth,f);compare(tr,r,br,s,rule,depth,f);
}
}
}
