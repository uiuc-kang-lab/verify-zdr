pub mod closed_public_example {
use super::*;
use device_prefix::{self as dev,endpoints::{End,Prefix},Own,Row};
use measured_history_overlap as cells;
use measured_application::{Viewer,experiment,accept};
use trial_sampling::{Horizon,Sampling};
use closed_public_application as bound;
verus! {
// Three closed tickets and one open ticket. Every pair has unequal protected state.
pub open spec fn kernel()->dev::Kernel<bool,(),bool>{
    |_:bool,_:()|seq![(((false,false),(true,false)),3nat),(((false,true),(true,true)),1nat)]
}
pub open spec fn own(left:bool)->Own<bool,(),bool>{
    |_:bool,_:()|seq![((!left,false),3nat),((!left,true),1nat)]
}
pub open spec fn prefix()->Prefix<bool,bool,()>{
    Prefix{kernel:kernel(),starts:seq![((false,Seq::<bool>::empty()),1nat)],policy:|_:Seq<bool>|Some(()),
        width:4,steps:1,handoff:|h:Seq<bool>|h==seq![true]}
}
proof fn two<X>(x:X,y:X,f:spec_fn(X)->nat)
    ensures expectation(seq![(x,3nat),(y,1nat)],f)==3*f(x)+f(y),
{
    let d=seq![(x,3nat),(y,1nat)];assert(d.drop_last() =~= seq![(x,3nat)]);
    reveal_with_fuel(expectation,3);
}
proof fn one<X>(x:X,f:spec_fn(X)->nat)
    ensures expectation(seq![(x,1nat)],f)==f(x),
{
    let rows=seq![(x,1nat)];assert(rows.len()==1 && rows.last()==(x,1nat));assert(rows.drop_last().len()==0);
    reveal_with_fuel(expectation,2);
}
proof fn marginal(left:bool)
    ensures dev::projects(kernel(),own(left),left),
{
    assert forall|s:bool,u:(),f:spec_fn((bool,bool))->nat|
        #[trigger]expectation(own(left)(s,u),f)==expectation(kernel()(s,u),|r:Row<bool,bool>|f(dev::column(r,left))) by{
        two((!left,false),(!left,true),f);
        two(((false,false),(true,false)),((false,true),(true,true)),|r:Row<bool,bool>|f(dev::column(r,left)));
    }
}
proof fn distribution(left:bool,event:bool)
    ensures cells::count(prefix().actual(own(left)),seq![event])==if event{1nat}else{3nat},
{
    let p=prefix();let f=|e:End<bool,bool>|if e.1==seq![event]{1nat}else{0nat};
    let measure=dev::evaluated(own(left),p.policy,|s:bool,h:Seq<bool>|f((s,h)),4,1);
    p.actual_value(own(left),f);
    let empty=Seq::<bool>::empty();one((false,empty),|e:End<bool,bool>|measure(e.0,e.1));
    reveal_with_fuel(dev::evaluated,2);
    let leaf=dev::evaluated(own(left),p.policy,|s:bool,h:Seq<bool>|f((s,h)),4,0);
    let vote=|a:(bool,bool)|leaf(a.0,empty.push(a.1));two((!left,false),(!left,true),vote);
    assert(empty.push(false) =~= seq![false]);assert(empty.push(true) =~= seq![true]);
    assert(seq![false][0]==false && seq![true][0]==true);
    assert(seq![false]!=seq![true]);assert(leaf(!left,empty.push(false))==f((!left,empty.push(false))));
    assert(leaf(!left,empty.push(true))==f((!left,empty.push(true))));
    if event {
        assert(seq![event] =~= seq![true]);assert(vote((!left,false))==0 && vote((!left,true))==1);
    }else{
        assert(seq![event] =~= seq![false]);assert(vote((!left,false))==1 && vote((!left,true))==0);
    }
}
pub proof fn four_tickets<X,Y,C,D,P,U,A>(v:Viewer<bool,P,U,A>,wl:World<X,C,P,U,A>,wr:World<Y,D,P,U,A>,
    sl:Sampling<End<bool,bool>,X,C>,sr:Sampling<End<bool,bool>,Y,D>,h:Horizon)
    ensures ({
        let p=prefix();let l=experiment(p,own(true),wl,sl,v,h);let r=experiment(p,own(false),wr,sr,v,h);
        let q=finite_oracle::power(2,h.bits());let a=accept(v,l);let b=accept(v,r);
        &&& p.bad()==4 && weight(p.setup())==0 && p.stopped()==0
        &&& cells::count(p.actual(own(true)),seq![true])==1 && cells::count(p.actual(own(false)),seq![true])==1
        &&& cells::count(p.actual(own(true)),seq![false])==3 && cells::count(p.actual(own(false)),seq![false])==3
        &&& weight(l)==4*q && weight(r)==4*q && a<=b+q && b<=a+q
    }),
{
    let p=prefix();let empty=Seq::<bool>::empty();
    let x=((false,false),(true,false));let y=((false,true),(true,true));
    let rows=kernel()(false,());assert(rows.drop_last() =~= seq![(x,3nat)]);reveal_with_fuel(weight,3);
    assert(dev::normalized(kernel(),4));marginal(true);marginal(false);
    let bad=dev::first_difference(p.kernel,p.policy,p.width,p.steps);
    one((false,empty),|e:End<bool,bool>|bad(e.0,e.1));
    reveal_with_fuel(dev::first_difference,2);
    let rest=dev::first_difference(p.kernel,p.policy,p.width,0);
    let cost=|r:Row<bool,bool>|if r.0==r.1{rest(r.0.0,empty.push(r.0.1))}else{finite_oracle::power(4,0)};
    two(x,y,cost);assert(p.bad()==4);
    assert(p.starts.len()==1 && p.starts.last().1==1 && p.starts.drop_last().len()==0);
    assert(weight(p.starts.drop_last())==0);
    assert(weight(p.starts)==weight(p.starts.drop_last())+p.starts.last().1);
    assert(weight(p.starts)==1);
    assert(p.width==4 && p.steps==1);
    assert(finite_oracle::power(4,0)==1);
    assert(finite_oracle::power(4,1)==4*finite_oracle::power(4,0));
    assert(finite_oracle::power(4,1)==4);
    assert(p.total()==weight(p.starts)*finite_oracle::power(p.width,p.steps));
    assert(finite_oracle::power(p.width,p.steps)==4);
    assert(p.total()==4) by(nonlinear_arith) requires
        p.total()==weight(p.starts)*finite_oracle::power(p.width,p.steps),
        weight(p.starts)==1,finite_oracle::power(p.width,p.steps)==4;

    cells::measured(p,own(true),own(false));
    distribution(true,false);distribution(false,false);distribution(true,true);distribution(false,true);
    let key=seq![false];let keys=seq![key];
    assert(keys.no_duplicates());assert(keys.drop_last() =~= Seq::<Seq<bool>>::empty());
    assert(keys.len()==1 && keys.last()==key && keys.drop_last().len()==0);
    assert(seq![false][0]==false && seq![true][0]==true && seq![false]!=seq![true]);
    assert(!(p.handoff)(key));reveal_with_fuel(cells::overlap,2);
    assert(cells::overlap(p.actual(own(true)),p.actual(own(false)),keys,|k:Seq<bool>|!(p.handoff)(k))==3);
    bound::listed(p,own(true),own(false),v,wl,wr,sl,sr,h,keys);
    let q=finite_oracle::power(2,h.bits());let l=experiment(p,own(true),wl,sl,v,h);let r=experiment(p,own(false),wr,sr,v,h);
    assert(bound::guarantee(accept(v,l),accept(v,r),weight(l),4,3,q));
    assert(weight(p.setup())==0 && p.stopped()==0);
    let d=(4nat-3nat) as nat;assert(d==1);assert(d*q==q) by(nonlinear_arith) requires d==1;
    let a=accept(v,l);let b=accept(v,r);
    assert(a<=b+d*q && b<=a+d*q);assert(a<=b+q && b<=a+q);
    assert(weight(l)==4*q && weight(r)==weight(l));
    assert(cells::count(p.actual(own(true)),seq![true])==1 && cells::count(p.actual(own(false)),seq![true])==1);
    assert(cells::count(p.actual(own(true)),seq![false])==3 && cells::count(p.actual(own(false)),seq![false])==3);
}
}
}
