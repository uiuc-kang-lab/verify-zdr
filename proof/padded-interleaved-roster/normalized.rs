//! From primitive ceilings for the induced testers to a normalized application advantage.
use vstd::prelude::*;
use crate::{hybrid as h,machine as m,prices,tester as t};
use roster::{noise,product::rows as r,support,traffic,two,workers as w};
verus! {
pub open spec fn priced<P:noise::Primitives,S>(s:h::Roster,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat,
    denominator:nat,caps:Seq<nat>)->bool decreases s.len(),
{
    caps.len()==s.len() && (s.len()==0 || {
        let pre=s.drop_last();let last=s.last();
        &&& forall|j:nat|#[trigger] h::active(last.start.law,j) ==> priced::<P,S>(pre,
            seq![t::channel::<P>(last,j,false)]+after,z,initial,fuel,denominator,caps.drop_last())
        &&& forall|u:w::Rows|#[trigger] h::supported(pre,u) ==> {
            let x=h::outside(h::channels::<P>(pre,u,true),after);
            denominator*two::fee::<P>(last.start,t::policy(last,x,z,initial,fuel))
                <=two::scale()*support::worker_mass(last.start.law)*caps.last()
        }
    })
}
pub proof fn cost<P:noise::Primitives,S>(s:h::Roster,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat,d:nat,caps:Seq<nat>)
    requires priced::<P,S>(s,after,z,initial,fuel,d,caps),
    ensures d*h::cost::<P,S>(s,after,z,initial,fuel)<=two::scale()*support::mass(h::laws(s))*prices::total(caps),
    decreases s.len(),
{
    hide(two::scale);hide(two::fee);hide(r::sum);hide(w::integrate);
    if s.len()>0 {
        let pre=s.drop_last();let last=s.last();let p=last.start.law;
        let k=two::scale();let old=support::mass(h::laws(pre));let mass=support::worker_mass(p);
        let prior=k*old*prices::total(caps.drop_last());let current=k*mass*caps.last();
        let earlier=|j:nat|h::cost::<P,S>(pre,seq![t::channel::<P>(last,j,false)]+after,z,initial,fuel);
        let fee=|u:w::Rows|two::fee::<P>(last.start,t::policy(last,h::outside(h::channels::<P>(pre,u,true),after),z,initial,fuel));
        assert forall|j:nat|h::active(p,j) implies traffic::dist(d*#[trigger] earlier(j),d*0nat)<=prior by {
            cost::<P,S>(pre,seq![t::channel::<P>(last,j,false)]+after,z,initial,fuel,d,caps.drop_last());
        }
        assert forall|u:w::Rows|h::supported(pre,u) implies traffic::dist(d*#[trigger] fee(u),d*0nat)<=current by {
            assert(d*fee(u)<=current);
        }
        h::collect(p,earlier,|_:nat|0nat,|_:nat|prior,d);
        h::gather(pre,fee,|_:w::Rows|0nat,|_:w::Rows|current,d);
        support::constant_row(p,0);support::constant_row(p,prior);
        support::constant(h::laws(pre),0);support::constant(h::laws(pre),current);
        let a=r::sum(p,earlier);let b=w::integrate(h::laws(pre),fee);
        assert(d*a<=mass*prior);assert(d*b<=old*current);
        let prev=h::costs::<P,S>(pre,z,initial,fuel);
        assert(earlier =~= (|j:nat|prev(seq![t::channel::<P>(last,j,false)]+after)));
        assert(fee =~= (|u:w::Rows|two::fee::<P>(last.start,t::policy(last,h::outside(h::channels::<P>(pre,u,true),after),z,initial,fuel))));
        assert(h::costs::<P,S>(s,z,initial,fuel)(after)==a+b);
        assert(h::cost::<P,S>(s,after,z,initial,fuel)==a+b);
        assert(h::laws(s).drop_last() =~= h::laws(pre));assert(support::mass(h::laws(s))==old*mass);
        assert(d*(a+b)<=k*(old*mass)*(prices::total(caps.drop_last())+caps.last())) by(nonlinear_arith)
            requires d*a<=mass*(k*old*prices::total(caps.drop_last())),d*b<=old*(k*mass*caps.last());
    }
}
pub proof fn comparison<P:noise::Primitives,S>(s:h::Roster,z:m::Driver<S>,initial:S,fuel:nat,d:nat,caps:Seq<nat>)
    requires d>0,two::scale()>0,h::valid::<P,S>(s,seq![],z,initial,fuel),priced::<P,S>(s,seq![],z,initial,fuel,d,caps),
    ensures d*traffic::dist(h::score::<P,S>(s,seq![],z,initial,fuel,true),h::score::<P,S>(s,seq![],z,initial,fuel,false))
        <= support::mass(h::laws(s))*prices::total(caps),
{
    hide(h::score);hide(h::cost);hide(two::scale);hide(support::mass);hide(prices::total);
    h::comparison::<P,S>(s,seq![],z,initial,fuel);cost::<P,S>(s,seq![],z,initial,fuel,d,caps);
    let a=h::score::<P,S>(s,seq![],z,initial,fuel,true);let b=h::score::<P,S>(s,seq![],z,initial,fuel,false);
    let k=two::scale();let fee=h::cost::<P,S>(s,seq![],z,initial,fuel);
    let m=support::mass(h::laws(s));let cap=prices::total(caps);
    assert(k*traffic::dist(a,b)==traffic::dist(k*a,k*b)) by(nonlinear_arith)
        requires k>0,traffic::dist(a,b)==if a>b{(a-b) as nat}else{(b-a) as nat},
            traffic::dist(k*a,k*b)==if k*a>k*b{(k*a-k*b) as nat}else{(k*b-k*a) as nat};
    assert(d*traffic::dist(a,b)<=m*cap) by(nonlinear_arith) requires k>0,d>0,k*traffic::dist(a,b)<=fee,d*fee<=k*m*cap;
}
}
