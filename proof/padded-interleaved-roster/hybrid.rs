//! One interleaved scheduler and a hybrid over independent, weighted enrollment rows.
use vstd::prelude::*;
use crate::{machine as m,tester as t};
use roster::{noise,probability::Population,product::rows as r,split_law,two,traffic,workers as w};
verus! {

pub type Roster=Seq<t::Worker>;
pub open spec fn carrier(a:t::Worker)->w::Worker{
    w::Worker{law:a.start.law,choose:|_:w::Views|two::Following{callers:a.start.callers,policies:a.policy}}
}
pub open spec fn laws(s:Roster)->w::Workers decreases s.len(){
    if s.len()==0{seq![]}else{laws(s.drop_last()).push(carrier(s.last()))}
}
pub open spec fn channels<P:noise::Primitives>(s:Roster,u:w::Rows,real_arm:bool)->Seq<m::Channel> decreases s.len(){
    if s.len()==0{seq![]}else{channels::<P>(s.drop_last(),u.drop_last(),real_arm).push(t::channel::<P>(s.last(),u.last(),real_arm))}
}
pub open spec fn outside(before:Seq<m::Channel>,after:Seq<m::Channel>)->m::Outside{
    m::Outside{other:before+after,focus:before.len()}
}
pub open spec fn vote<S>(cs:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat)->nat{
    w::value((z.vote)(m::run(cs,z,m::initial(initial,cs.len()),fuel)))
}
pub open spec fn score<P:noise::Primitives,S>(s:Roster,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat,bit:bool)->nat {
    w::integrate(laws(s),|u:w::Rows|vote(channels::<P>(s,u,bit)+after,z,initial,fuel))
}
pub open spec fn active(p:Population,j:nat)->bool{j<r::size(p) && r::weight(p,j)>0}
pub open spec fn supported(s:Roster,u:w::Rows)->bool decreases s.len(){
    u.len()==s.len() && (s.len()==0 || (active(s.last().start.law,u.last()) && supported(s.drop_last(),u.drop_last())))
}

pub open spec fn valid<P:noise::Primitives,S>(s:Roster,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat)->bool
    decreases s.len(){
    s.len()==0 || {
        let pre=s.drop_last();let last=s.last();
        &&& forall|u:w::Rows|#[trigger] supported(pre,u) ==> {
            let x=outside(channels::<P>(pre,u,true),after);
            two::valid::<P>(last.start,t::policy(last,x,z,initial,fuel))
        }
        &&& forall|j:nat|#[trigger] active(last.start.law,j) ==> valid::<P,S>(pre,seq![t::channel::<P>(last,j,false)]+after,z,initial,fuel)
    }
}
pub type Costs=spec_fn(Seq<m::Channel>)->nat;
pub open spec fn costs<P:noise::Primitives,S>(s:Roster,z:m::Driver<S>,initial:S,fuel:nat)->Costs decreases s.len(){
    if s.len()==0{|_:Seq<m::Channel>|0nat}else{
        let pre=s.drop_last();let last=s.last();let previous=costs::<P,S>(pre,z,initial,fuel);
        |after:Seq<m::Channel>|r::sum(last.start.law,|j:nat|previous(seq![t::channel::<P>(last,j,false)]+after))
           +w::integrate(laws(pre),|u:w::Rows|two::fee::<P>(last.start,t::policy(last,outside(channels::<P>(pre,u,true),after),z,initial,fuel)))
    }
}
pub open spec fn cost<P:noise::Primitives,S>(s:Roster,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat)->nat{
    costs::<P,S>(s,z,initial,fuel)(after)
}
proof fn sum_ext(p:Population,a:spec_fn(nat)->nat,b:spec_fn(nat)->nat)
    requires forall|j:nat|#[trigger] active(p,j) ==> a(j)==b(j),
    ensures r::sum(p,a)==r::sum(p,b),
{
    let x=r::terms(p,a);let y=r::terms(p,b);
    assert forall|j:nat|j<r::size(p) implies #[trigger] x(j)==y(j) by{
        if r::weight(p,j)>0{assert(active(p,j));}else{assert(0*a(j)==0 && 0*b(j)==0) by(nonlinear_arith);}
    }
    split_law::ext(r::size(p),x,y);
}
pub proof fn collect(p:Population,a:spec_fn(nat)->nat,b:spec_fn(nat)->nat,q:spec_fn(nat)->nat,k:nat)
    requires forall|j:nat|active(p,j) ==> traffic::dist(k*a(j),k*b(j))<=#[trigger] q(j),
    ensures traffic::dist(k*r::sum(p,a),k*r::sum(p,b))<=r::sum(p,q),
{
    let x=|j:nat|if active(p,j){a(j)}else{0nat};let y=|j:nat|if active(p,j){b(j)}else{0nat};
    let z=|j:nat|if active(p,j){q(j)}else{0nat};
    assert forall|j:nat|j<r::size(p) implies traffic::dist(k*x(j),k*y(j))<=#[trigger] z(j) by{if active(p,j){assert(traffic::dist(k*a(j),k*b(j))<=q(j));}}
    r::collect(p,x,y,z,k);sum_ext(p,a,x);sum_ext(p,b,y);sum_ext(p,q,z);
}
pub proof fn gather(s:Roster,a:w::Values,b:w::Values,q:w::Values,k:nat)
    requires forall|u:w::Rows|supported(s,u) ==> traffic::dist(k*a(u),k*b(u))<=#[trigger] q(u),
    ensures traffic::dist(k*w::integrate(laws(s),a),k*w::integrate(laws(s),b))<=w::integrate(laws(s),q),
    decreases s.len(),
{
    if s.len()>0{
        let pre=s.drop_last();let last=s.last();let worker=carrier(last);let ws=laws(s);
        assert(ws.drop_last() =~= laws(pre));
        assert forall|u:w::Rows|supported(pre,u) implies traffic::dist(k*w::fold(worker,a)(u),k*w::fold(worker,b)(u))<=#[trigger] w::fold(worker,q)(u) by{
            let x=|j:nat|a(u.push(j));let y=|j:nat|b(u.push(j));let f=|j:nat|q(u.push(j));
            assert forall|j:nat|active(last.start.law,j) implies traffic::dist(k*x(j),k*y(j))<=#[trigger] f(j) by{
                assert(u.push(j).drop_last() =~= u);assert(supported(s,u.push(j)));assert(traffic::dist(k*a(u.push(j)),k*b(u.push(j)))<=q(u.push(j)));
            }
            collect(last.start.law,x,y,f,k);
        }
        gather(pre,w::fold(worker,a),w::fold(worker,b),w::fold(worker,q),k);
        w::unfold(ws,a);w::unfold(ws,b);w::unfold(ws,q);
    }else{assert(supported(s,seq![]));assert(traffic::dist(k*a(seq![]),k*b(seq![]))<=q(seq![]));}
}
pub open spec fn point<P:noise::Primitives,S>(pre:Roster,last:t::Worker,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,
    fuel:nat,u:w::Rows,j:nat,left:bool,one:bool)->nat {
    vote(channels::<P>(pre,u,left).push(t::channel::<P>(last,j,one))+after,z,initial,fuel)
}
pub open spec fn middle<P:noise::Primitives,S>(pre:Roster,last:t::Worker,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,
    fuel:nat,left:bool,one:bool)->nat{
    w::integrate(laws(pre),|u:w::Rows|r::sum(last.start.law,|j:nat|point::<P,S>(pre,last,after,z,initial,fuel,u,j,left,one)))
}
proof fn extend<P:noise::Primitives,S>(s:Roster,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat,bit:bool)
    requires s.len()>0,
    ensures score::<P,S>(s,after,z,initial,fuel,bit)==middle::<P,S>(s.drop_last(),s.last(),after,z,initial,fuel,bit,bit),
{
    hide(r::sum);hide(vote);hide(t::channel);
    let pre=s.drop_last();let last=s.last();let ws=laws(s);let f=|u:w::Rows|vote(channels::<P>(s,u,bit)+after,z,initial,fuel);
    assert(ws.drop_last() =~= laws(pre));w::unfold(ws,f);
    let g=|u:w::Rows|r::sum(last.start.law,|j:nat|point::<P,S>(pre,last,after,z,initial,fuel,u,j,bit,bit));
    assert(w::fold(carrier(last),f) =~= g) by{
        assert forall|u:w::Rows| #[trigger] w::fold(carrier(last),f)(u)==g(u) by{
            assert((|j:nat|f(u.push(j))) =~= (|j:nat|point::<P,S>(pre,last,after,z,initial,fuel,u,j,bit,bit))) by{
                assert forall|j:nat|f(u.push(j))==#[trigger] point::<P,S>(pre,last,after,z,initial,fuel,u,j,bit,bit) by{assert(u.push(j).drop_last() =~= u);}
            }
        }
    }
}
proof fn commute<P:noise::Primitives,S>(pre:Roster,last:t::Worker,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,
    fuel:nat,bit:bool)
    ensures middle::<P,S>(pre,last,after,z,initial,fuel,bit,false)==r::sum(last.start.law,
        |j:nat|score::<P,S>(pre,seq![t::channel::<P>(last,j,false)]+after,z,initial,fuel,bit)),
{
    hide(r::sum);hide(w::integrate);hide(vote);hide(t::channel);
    let ws=laws(pre);let box0=|u:w::Rows,j:nat|point::<P,S>(pre,last,after,z,initial,fuel,u,j,bit,false);
    w::integrals::commute(ws,carrier(last),box0);
    let a=|u:w::Rows|r::sum(last.start.law,|j:nat|point::<P,S>(pre,last,after,z,initial,fuel,u,j,bit,false));
    assert(a =~= (|u:w::Rows|r::sum(last.start.law,|j:nat|box0(u,j)))) by{
        assert forall|u:w::Rows|#[trigger] a(u)==r::sum(last.start.law,|j:nat|box0(u,j)) by{
            assert((|j:nat|box0(u,j)) =~= (|j:nat|point::<P,S>(pre,last,after,z,initial,fuel,u,j,bit,false)));
        }
    }
    let b=|j:nat|w::integrate(ws,|u:w::Rows|box0(u,j));
    assert(b =~= (|j:nat|score::<P,S>(pre,seq![t::channel::<P>(last,j,false)]+after,z,initial,fuel,bit))) by{
        assert forall|j:nat|#[trigger] b(j)==score::<P,S>(pre,seq![t::channel::<P>(last,j,false)]+after,z,initial,fuel,bit) by{
            let c=t::channel::<P>(last,j,false);
            assert((|u:w::Rows|box0(u,j)) =~= (|u:w::Rows|vote(channels::<P>(pre,u,bit)+(seq![c]+after),z,initial,fuel))) by{
                assert forall|u:w::Rows|#[trigger] box0(u,j)==vote(channels::<P>(pre,u,bit)+(seq![c]+after),z,initial,fuel) by {
                    let cs=channels::<P>(pre,u,bit);assert(cs.push(c)+after =~= cs+(seq![c]+after));
                }
            }
        }
    }
}
proof fn challenge<P:noise::Primitives,S>(pre:Roster,last:t::Worker,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,
    fuel:nat,u:w::Rows)
    requires two::valid::<P>(last.start,t::policy(last,outside(channels::<P>(pre,u,true),after),z,initial,fuel)),
    ensures ({
        let col=|bit:bool|r::sum(last.start.law,|j:nat|point::<P,S>(pre,last,after,z,initial,fuel,u,j,true,bit));
        traffic::dist(two::scale()*col(false),two::scale()*col(true))<=two::fee::<P>(last.start,
            t::policy(last,outside(channels::<P>(pre,u,true),after),z,initial,fuel))
    }),
{
    hide(t::channel);hide(t::policy);hide(two::valid);hide(two::scale);hide(two::fee);hide(channels);hide(r::sum);hide(m::run);
    let before=channels::<P>(pre,u,true);let x=outside(before,after);
    t::single::<P,S>(last,x,z,initial,fuel);
    let left=|bit:bool|r::sum(last.start.law,|j:nat|point::<P,S>(pre,last,after,z,initial,fuel,u,j,true,bit));
    let right=|bit:bool|r::sum(last.start.law,|j:nat|if t::direct::<P,S>(last,x,z,initial,fuel,j,bit){1nat}else{0nat});
    assert forall|bit:bool|#[trigger] left(bit)==right(bit) by{
        let f=|j:nat|point::<P,S>(pre,last,after,z,initial,fuel,u,j,true,bit);
        let g=|j:nat|if t::direct::<P,S>(last,x,z,initial,fuel,j,bit){1nat}else{0nat};
        assert(f =~= g) by {
            assert forall|j:nat|#[trigger] f(j)==g(j) by{
                let c=t::channel::<P>(last,j,bit);assert(x.other.take(x.focus as int) =~= before);assert(x.other.skip(x.focus as int) =~= after);
                assert(m::insert(x,c) =~= before.push(c)+after);
            }
        }
    }
}
pub proof fn comparison<P:noise::Primitives,S>(s:Roster,after:Seq<m::Channel>,z:m::Driver<S>,initial:S,fuel:nat)
    requires valid::<P,S>(s,after,z,initial,fuel),
    ensures traffic::dist(two::scale()*score::<P,S>(s,after,z,initial,fuel,false),two::scale()*score::<P,S>(s,after,z,initial,fuel,true))
        <=cost::<P,S>(s,after,z,initial,fuel),
    decreases s.len(),
{
    hide(t::channel);hide(t::policy);hide(two::fee);hide(two::valid);hide(two::scale);hide(channels);hide(vote);
    if s.len()==0{
        assert(channels::<P>(s,seq![],false)==channels::<P>(s,seq![],true)) by{reveal(channels);}
        assert(laws(s).len()==0);
        assert(score::<P,S>(s,after,z,initial,fuel,false)==score::<P,S>(s,after,z,initial,fuel,true));
        assert(cost::<P,S>(s,after,z,initial,fuel)==0);
    }
    else{
        let pre=s.drop_last();let last=s.last();let k=two::scale();let p=last.start.law;
        let eval=|j:nat,bit:bool|score::<P,S>(pre,seq![t::channel::<P>(last,j,false)]+after,z,initial,fuel,bit);
        let prv=|j:nat|cost::<P,S>(pre,seq![t::channel::<P>(last,j,false)]+after,z,initial,fuel);
        assert forall|j:nat|active(p,j) implies traffic::dist(k*eval(j,false),k*eval(j,true))<=#[trigger] prv(j) by{
            assert(valid::<P,S>(pre,seq![t::channel::<P>(last,j,false)]+after,z,initial,fuel));
            comparison::<P,S>(pre,seq![t::channel::<P>(last,j,false)]+after,z,initial,fuel);
        }
        collect(p,|j:nat|eval(j,false),|j:nat|eval(j,true),prv,k);
        commute::<P,S>(pre,last,after,z,initial,fuel,false);commute::<P,S>(pre,last,after,z,initial,fuel,true);
        let col=|u:w::Rows,bit:bool|r::sum(p,|j:nat|point::<P,S>(pre,last,after,z,initial,fuel,u,j,true,bit));
        let fee=|u:w::Rows|two::fee::<P>(last.start,t::policy(last,outside(channels::<P>(pre,u,true),after),z,initial,fuel));
        assert forall|u:w::Rows|supported(pre,u) implies traffic::dist(k*col(u,false),k*col(u,true))<=#[trigger] fee(u) by{
            challenge::<P,S>(pre,last,after,z,initial,fuel,u);
        }
        gather(pre,|u:w::Rows|col(u,false),|u:w::Rows|col(u,true),fee,k);
        extend::<P,S>(s,after,z,initial,fuel,false);extend::<P,S>(s,after,z,initial,fuel,true);
        let low=k*score::<P,S>(s,after,z,initial,fuel,false);let high=k*score::<P,S>(s,after,z,initial,fuel,true);
        let mid=k*middle::<P,S>(pre,last,after,z,initial,fuel,true,false);
        assert forall|bit:bool|#[trigger] middle::<P,S>(pre,last,after,z,initial,fuel,bit,false)==r::sum(p,|j:nat|eval(j,bit)) by{
            assert((|j:nat|eval(j,bit)) =~= (|j:nat|score::<P,S>(pre,seq![t::channel::<P>(last,j,false)]+after,z,initial,fuel,bit)));
            commute::<P,S>(pre,last,after,z,initial,fuel,bit);
        }
        assert forall|bit:bool|#[trigger] middle::<P,S>(pre,last,after,z,initial,fuel,true,bit)==w::integrate(laws(pre),|u:w::Rows|col(u,bit)) by{
            assert((|u:w::Rows|col(u,bit)) =~= (|u:w::Rows|r::sum(p,|j:nat|point::<P,S>(pre,last,after,z,initial,fuel,u,j,true,bit))));
        }
        assert(traffic::dist(low,mid)<=r::sum(p,prv));assert(traffic::dist(mid,high)<=w::integrate(laws(pre),fee));
        assert(traffic::dist(low,high)<=r::sum(p,prv)+w::integrate(laws(pre),fee));
        assert(prv =~= (|j:nat|cost::<P,S>(pre,seq![t::channel::<P>(last,j,false)]+after,z,initial,fuel)));
        assert(fee =~= (|u:w::Rows|two::fee::<P>(last.start,t::policy(last,outside(channels::<P>(pre,u,true),after),z,initial,fuel))));
        let previous=costs::<P,S>(pre,z,initial,fuel);
        assert((|j:nat|previous(seq![t::channel::<P>(last,j,false)]+after)) =~= prv);
        assert(costs::<P,S>(s,z,initial,fuel)(after)==r::sum(p,prv)+w::integrate(laws(pre),fee));
        assert(traffic::dist(low,high)<=cost::<P,S>(s,after,z,initial,fuel));
    }
}
}
