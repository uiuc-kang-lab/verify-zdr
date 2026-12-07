// Checked in the full #425 crate. Both root certificates below are constructed from rows.
pub mod branching_application {
use super::*;
use application_prefix::{TestCut,branching::{allocation,enough,shared_next}};
use branching_root::at_depth;
use stopped_public_observer::Rule;
use stopped_public_law::{Prelude,Feed,bounds};
use trial_sampling::{trials,Horizon};use header_round::Visible;
use joint_bound::Plan;use confined_boundary::receipt_channel_hybrid::guess;
use prefix_application::{shared,selected,one_strategy,words,observer,votes};
verus! {
pub proof fn complete<Z,S,R,C,T,M,U,A,D,B,Q,G,K,O,F,Key,V,E,SL,CL,SR,CR>(
    left:Plan<Z,S,(M,G),C,(D,K),F,U,A>,right:Plan<Z,R,(M,G),T,(D,K),F,U,A>,
    prepare:shared_bit::Prepare<M,U,A,D,B,Q>,finish:shared_bit::Finish<B,O,M,Visible<F>>,
    real_oracle:shared_bit::Oracle<G,Q,K,O>,dummy_oracle:shared_bit::Oracle<G,Q,K,O>,
    setup:Law<Z>,n:nat,eps:nat,
    active_l:World<SL,CL,Visible<F>,U,A>,active_r:World<SR,CR,Visible<F>,U,A>,
    ls:Law<Trial<SL,CL,Visible<F>,U,A>>,rs:Law<Trial<SR,CR,Visible<F>,U,A>>,
    env:Env<Visible<F>,U>,host:Host<Visible<F>,A>,s:Key,rule:Rule<Key,E>,
    pre:Seq<V>,out:Prelude<V,E>,feed:Feed<V,Visible<F>,E>,f:TestCut<E>,depth:nat)
    requires weight(setup)>0,
        left.arm.width==right.arm.width,left.arm.observer==right.arm.observer,left.arm.game==right.arm.game,
        left.arm.right==shared_bit::driver(prepare,finish,real_oracle),right.arm.right==shared_bit::driver(prepare,finish,dummy_oracle),
        forall|k:nat|k<n ==> #[trigger]left.ready(setup,k), forall|k:nat|k<n ==> #[trigger]right.ready(setup,k),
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
            let l=words(active_l,ls,pre,out,feed);let r=words(active_r,rs,pre,out,feed);
            let lb=words(a.left,live,pre,out,feed);let rb=words(b.left,ideal,pre,out,feed);let empty=Seq::empty();
            &&& shared(live,env,host) && shared(ideal,env,host) && selected(live,vote) && selected(ideal,vote)
            &&& weight(l)==weight(lb) && weight(r)==weight(rb) && enough(l,empty,depth) && enough(r,empty,depth)
            &&& shared_next(l,lb,s,rule,empty,depth) && shared_next(r,rb,s,rule,empty,depth)
        }),
    ensures ({
        let l=words(active_l,ls,pre,out,feed);let r=words(active_r,rs,pre,out,feed);let w=weight(l);
        let x=votes(l,s,rule,f);let y=votes(r,s,rule,f);let cost=left.limit(setup,n)+eps+right.limit(setup,n);
        &&& one_strategy(ls,rs) && weight(r)==w && w==weight(setup)*finite_oracle::power(2,n*left.arm.width) && w>0
        &&& bounds(x,y,w,cost) && guess(x,y,w)<=w+cost && guess(y,x,w)<=w+cost
    }),
{
    let a=left.arm;let b=right.arm;let h=Horizon{rounds:n,bits_per_round:a.width};
    let live=trials(a.source,a.observer,h,setup);let ideal=trials(b.source,b.observer,h,setup);
    let l=words(active_l,ls,pre,out,feed);let r=words(active_r,rs,pre,out,feed);
    at_depth(l,words(a.left,live,pre,out,feed),s,rule,f,depth);
    at_depth(r,words(b.left,ideal,pre,out,feed),s,rule,f,depth);
    prefix_application::application(left,right,prepare,finish,real_oracle,dummy_oracle,setup,n,eps,active_l,active_r,
        ls,rs,env,host,s,rule,pre,out,feed,f,allocation(l,1),allocation(r,1),depth);
}
}
}
