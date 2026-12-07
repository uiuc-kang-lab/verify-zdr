//! Normalize the existing hybrid price on the testers induced by one final observer.
use vstd::prelude::*;
use roster::{finite,noise,probability::Population,product::rows as r,support,two,workers as w};
verus! {
pub open spec fn active(p:Population,j:nat)->bool { j<r::size(p) && r::weight(p,j)>0 }
pub open spec fn supported(ws:w::Workers,u:w::Rows)->bool decreases ws.len() {
    ws.len()==u.len() && (ws.len()==0 ||
        (active(ws.last().law,u.last()) && supported(ws.drop_last(),u.drop_last())))
}
pub open spec fn total(caps:Seq<nat>)->nat decreases caps.len() {
    if caps.len()==0 {0} else {total(caps.drop_last())+caps.last()}
}

// Only future tickets with positive weight induce a reduction on the earlier roster.
pub open spec fn priced<P:noise::Primitives>(ws:w::Workers,test:w::Test,den:nat,caps:Seq<nat>)->bool
    decreases ws.len(),
{
    ws.len()==caps.len() && (ws.len()==0 || {
        let p=ws.drop_last();let worker=ws.last();
        &&& forall|j:nat| #[trigger] active(worker.law,j) ==> priced::<P>(p,w::following::<P>(test,worker,j),den,caps.drop_last())
        &&& forall|u:w::Rows| #[trigger] supported(p,u) ==> {
            let h=w::views::<P>(p,u,true);
            den* w::price::<P>(worker,h,w::finish(test,h)) <=
                two::scale()*support::worker_mass(worker.law)*caps.last()
        }
    })
}
proof fn scaled(n:nat,p:Population,f:spec_fn(nat)->nat,d:nat,c:nat)
    requires n<=r::size(p),forall|j:nat|active(p,j) ==> d* #[trigger] f(j)<=c,
    ensures d*finite::sum(n,r::terms(p,f))<=finite::sum(n,r::terms(p,|_:nat|c)),
    decreases n,
{
    if n>0 {
        let j=(n-1) as nat;scaled(j,p,f,d,c);
        let w=r::weight(p,j);let x=f(j);
        assert(d*(w*x)<=w*c) by(nonlinear_arith) requires w==0 || d*x<=c;
        let a=finite::sum(j,r::terms(p,f));let b=finite::sum(j,r::terms(p,|_:nat|c));
        assert(finite::sum(n,r::terms(p,f))==a+w*x);
        assert(finite::sum(n,r::terms(p,|_:nat|c))==b+w*c);
        assert(d*(a+w*x)<=b+w*c) by(nonlinear_arith) requires d*a<=b,d*(w*x)<=w*c;
    } else {assert(finite::sum(n,r::terms(p,f))==0);assert(d*0==0) by(nonlinear_arith);}
}
proof fn row(p:Population,f:spec_fn(nat)->nat,d:nat,c:nat)
    requires forall|j:nat|active(p,j) ==> d* #[trigger] f(j)<=c,
    ensures d*r::sum(p,f)<=support::worker_mass(p)*c,
{ scaled(r::size(p),p,f,d,c);support::constant_row(p,c); }
proof fn integral(ws:w::Workers,f:w::Values,d:nat,c:nat)
    requires forall|u:w::Rows|supported(ws,u) ==> d* #[trigger] f(u)<=c,
    ensures d*w::integrate(ws,f)<=support::mass(ws)*c,
    decreases ws.len(),
{
    if ws.len()>0 {
        let worker=ws.last();let p=ws.drop_last();let m=support::worker_mass(worker.law);
        let folded=w::fold(worker,f);
        assert forall|u:w::Rows|supported(p,u) implies d* #[trigger] folded(u)<=m*c by {
            let g=|j:nat|f(u.push(j));
            assert forall|j:nat|active(worker.law,j) implies d* #[trigger] g(j)<=c by {
                assert(u.push(j).drop_last() =~= u);assert(supported(ws,u.push(j)));
            }
            row(worker.law,g,d,c);
        }
        integral(p,folded,d,m*c);w::unfold(ws,f);
        assert(support::mass(ws)*c==support::mass(p)*(m*c)) by(nonlinear_arith)
            requires support::mass(ws)==support::mass(p)*m;
    } else {
        assert(supported(ws,seq![]));assert(d*f(seq![])<=c);assert(w::integrate(ws,f)==f(seq![]));
        assert(support::mass(ws)==1);assert(1*c==c) by(nonlinear_arith);
    }
}

pub proof fn bound<P:noise::Primitives>(ws:w::Workers,test:w::Test,d:nat,caps:Seq<nat>)
    requires priced::<P>(ws,test,d,caps),
    ensures d*w::cost::<P>(ws,test)<=two::scale()*support::mass(ws)*total(caps),
    decreases ws.len(),
{
    hide(w::price);hide(w::views);hide(w::following);hide(two::scale);
    if ws.len()>0 {
        let p=ws.drop_last();let worker=ws.last();let m=support::worker_mass(worker.law);
        let before=caps.drop_last();let old=support::mass(p);let k=two::scale();
        let prev=|j:nat|w::cost::<P>(p,w::following::<P>(test,worker,j));
        assert forall|j:nat| active(worker.law,j) implies #[trigger] priced::<P>(p,w::following::<P>(test,worker,j),d,before) by {reveal(priced);}
        assert forall|j:nat|active(worker.law,j) implies d* #[trigger] prev(j)<=k*old*total(before) by {
            bound::<P>(p,w::following::<P>(test,worker,j),d,before);
        }
        row(worker.law,prev,d,k*old*total(before));
        let last=|u:w::Rows|{let h=w::views::<P>(p,u,true);w::price::<P>(worker,h,w::finish(test,h))};
        assert forall|u:w::Rows|supported(p,u) implies d* #[trigger] last(u)<=k*m*caps.last() by {}
        integral(p,last,d,k*m*caps.last());
        let a=r::sum(worker.law,prev);let b=w::integrate(p,last);
        let raw=|j:nat| w::prices::<P>(p)(w::following::<P>(test,worker,j));
        assert(raw =~= prev);
        assert(last =~= (|u:w::Rows|w::price::<P>(worker,w::views::<P>(p,u,true),w::finish(test,w::views::<P>(p,u,true)))));
        assert(w::prices::<P>(ws)(test)==r::sum(worker.law,raw)+w::integrate(p,last));
        assert(w::cost::<P>(ws,test)==a+b);
        assert(support::mass(ws)==old*m);
        assert(total(caps)==total(before)+caps.last());
        assert(d*(a+b)<=k*(old*m)*(total(before)+caps.last())) by(nonlinear_arith)
            requires d*a<=m*(k*old*total(before)), d*b<=old*(k*m*caps.last());
    } else {
        assert(w::cost::<P>(ws,test)==0);assert(d*0==0) by(nonlinear_arith);
    }
}
}
