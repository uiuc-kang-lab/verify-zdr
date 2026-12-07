//! Acceptance probability from weighted stopped histories with hidden local returns.
use vstd::prelude::*;
use roster::{noise,support,traffic,two,workers as w};
use crate::{device_rows as dev,hybrid as h,normalized,overlap as z,prices,
            receipt_laws as rc,timed_issuer as t};
verus! {

pub struct Row<T> { pub history:T, pub cuts:Seq<rc::Cut>, pub weight:nat }
pub type Labels = Seq<rc::Status>;
pub type Vote<T> = spec_fn(rc::Atom<T>)->bool;

// A witness chooses one entire vector per row, preserving address correlations.
pub open spec fn compatible<T>(r:Row<T>,v:Labels,joint:spec_fn(T,Labels)->bool)->bool {
    rc::feasible(r.cuts,v) && joint(r.history,v)
}
pub open spec fn can<T>(r:Row<T>,joint:spec_fn(T,Labels)->bool,f:Vote<T>,b:bool)->bool {
    exists|v:Labels| #[trigger] compatible(r,v,joint) && f((r.history,v))==b
}
pub open spec fn bound<T>(rs:Seq<Row<T>>,joint:spec_fn(T,Labels)->bool,f:Vote<T>,upper:bool)->nat
    decreases rs.len(),
{
    if rs.len()==0 {0} else {
        let r=rs.last();
        bound(rs.drop_last(),joint,f,upper)+if can(r,joint,f,upper)==upper {r.weight}else{0}
    }
}
pub open spec fn votes<T>(rs:Seq<Row<T>>,labels:Seq<Labels>,f:Vote<T>)->nat decreases rs.len() {
    if rs.len()==0 {0} else {
        let r=rs.last();votes(rs.drop_last(),labels.drop_last(),f)
            +if f((r.history,labels.last())) {r.weight}else{0}
    }
}
pub open spec fn refines<T>(rs:Seq<Row<T>>,vs:Seq<Labels>,joint:spec_fn(T,Labels)->bool)->bool {
    rs.len()==vs.len() && forall|i:int| 0<=i<rs.len() ==> compatible(#[trigger] rs[i],vs[i],joint)
}
pub proof fn envelope<T>(rs:Seq<Row<T>>,vs:Seq<Labels>,joint:spec_fn(T,Labels)->bool,f:Vote<T>)
    requires refines(rs,vs,joint),
    ensures bound(rs,joint,f,false)<=votes(rs,vs,f)<=bound(rs,joint,f,true),
    decreases rs.len(),
{
    if rs.len()>0 {
        let p=rs.drop_last();let u=vs.drop_last();
        assert forall|i:int| 0<=i<p.len() implies compatible(#[trigger] p[i],u[i],joint) by {
            assert(p[i]==rs[i] && u[i]==vs[i]);
        }
        envelope(p,u,joint,f);
        let r=rs.last();assert(compatible(r,vs.last(),joint));
        assert(can(r,joint,f,f((r.history,vs.last()))));
    }
}
pub open spec fn inhabited<T>(r:Row<T>,joint:spec_fn(T,Labels)->bool)->bool {
    exists|v:Labels| #[trigger] compatible(r,v,joint)
}
pub proof fn extreme<T>(rs:Seq<Row<T>>,joint:spec_fn(T,Labels)->bool,f:Vote<T>,upper:bool)
    ->(vs:Seq<Labels>)
    requires forall|i:int| 0<=i<rs.len() ==> inhabited(#[trigger] rs[i],joint),
    ensures refines(rs,vs,joint),votes(rs,vs,f)==bound(rs,joint,f,upper),
    decreases rs.len(),
{
    if rs.len()==0 {seq![]} else {
        let p=rs.drop_last();let r=rs.last();
        assert forall|i:int| 0<=i<p.len() implies inhabited(#[trigger] p[i],joint) by {
            assert(p[i]==rs[i]);
        }
        let u=extreme(p,joint,f,upper);
        let v=if can(r,joint,f,upper) {
            choose|v:Labels| #[trigger] compatible(r,v,joint) && f((r.history,v))==upper
        } else {
            assert(inhabited(rs[rs.len()-1],joint));
            choose|v:Labels| compatible(r,v,joint)
        };
        let result=u.push(v);
        assert forall|i:int| 0<=i<rs.len() implies compatible(#[trigger] rs[i],result[i],joint) by {
            if i<p.len() {assert(p[i]==rs[i] && u[i]==result[i]);}
        }
        assert(result.drop_last() =~= u);
        result
    }
}

pub proof fn public_vote<T>(rs:Seq<Row<T>>,vs:Seq<Labels>,joint:spec_fn(T,Labels)->bool,g:spec_fn(T)->bool)
    requires refines(rs,vs,joint),
    ensures ({
        let f=|k:rc::Atom<T>|g(k.0);
        bound(rs,joint,f,false)==votes(rs,vs,f)==bound(rs,joint,f,true)
    }),decreases rs.len(),
{
    if rs.len()>0 {
        let r=rs.last();let f=|k:rc::Atom<T>|g(k.0);
        let p=rs.drop_last();let u=vs.drop_last();
        assert forall|i:int| 0<=i<p.len() implies compatible(#[trigger] p[i],u[i],joint) by {
            assert(p[i]==rs[i] && u[i]==vs[i]);
        }
        public_vote(p,u,joint,g);
        assert(compatible(r,vs.last(),joint));
        assert(can(r,joint,f,g(r.history)));
        assert(!can(r,joint,f,!g(r.history)));
    }
}

// Project a routed execution without retaining its consumed bytes or local return.
pub open spec fn observed<T>(ts:Seq<rc::Trial<T>>,cuts:rc::Cuts<T>)->Seq<Row<T>> {
    Seq::new(ts.len(),|i:int|Row{history:ts[i].history,cuts:cuts(ts[i].history),weight:ts[i].weight})
}
pub proof fn projection<T>(ts:Seq<rc::Trial<T>>,cuts:rc::Cuts<T>)
    requires forall|i:int| 0<=i<ts.len() ==> rc::routed(#[trigger] ts[i],cuts),
    ensures refines(observed(ts,cuts),Seq::new(ts.len(),|i:int|rc::atom(ts[i],cuts).1),|_:T,_:Labels|true),
{
    let rows=observed(ts,cuts);let vs=Seq::new(ts.len(),|i:int|rc::atom(ts[i],cuts).1);
    assert forall|i:int| 0<=i<rows.len() implies compatible(#[trigger] rows[i],vs[i],|_:T,_:Labels|true) by {
        rc::routed_support(ts[i],cuts);
    }
}

pub open spec fn mass<T>(rs:Seq<Row<T>>)->nat decreases rs.len() {
    if rs.len()==0 {0} else {mass(rs.drop_last())+rs.last().weight}
}
pub open spec fn model<P:noise::Primitives,A,S>(s:dev::Sources,a:A,p:z::Policy<S>,tape:z::Tape<S>,
    start:z::Joint<S>,n:nat,actual:bool)->nat {
    dev::integrate(s,|u:w::Rows|h::vote(h::channels::<P>(dev::roster(s),u,actual)+seq![],
        z::driver(a,!actual,p,tape),start,n))
}
pub open spec fn residual(low:int,high:int,reference:int)->nat {
    if high-reference>reference-low {(high-reference) as nat} else {(reference-low) as nat}
}

pub proof fn application<P:noise::Primitives,A,S,T>(s:dev::Sources,a:A,p:z::Policy<S>,l:z::Tape<S>,r:z::Tape<S>,
    start:z::Joint<S>,n:nat,d:nat,caps:Seq<nat>,proj:spec_fn(S,t::TimedHistory)->rc::Atom<T>,f:Vote<T>,
    actual:Seq<Row<T>>,ideal:Seq<Row<T>>,rv:Seq<Labels>,iv:Seq<Labels>,joint:spec_fn(T,Labels)->bool,
    kr:nat,ki:nat,km:nat)
    requires start.issuer.rows.len()==start.issuer.grants.len(),d>0,two::scale()>0,
        forall|v:S| t::supported(#[trigger] l(v)), forall|v:S| t::supported(#[trigger] r(v)),
        forall|v:S,j:t::TimedHistory| (p.vote)(v,j)==f(#[trigger] proj(v,j)),
        h::valid::<P,_>(dev::roster(s),seq![],z::driver(a,true,p,r),start,n),
        normalized::priced::<P,_>(dev::roster(s),seq![],z::driver(a,true,p,r),start,n,d,caps),
        refines(actual,rv,joint),refines(ideal,iv,joint),
        0<kr*mass(actual)==ki*mass(ideal)==km*dev::integrate(s,|_:w::Rows|1nat),
    ensures ({
        let mr=model::<P,_,_>(s,a,p,l,start,n,true);let mi=model::<P,_,_>(s,a,p,r,start,n,false);
        let fee=residual(kr*bound(actual,joint,f,false)-ki*bound(ideal,joint,f,true),
                         kr*bound(actual,joint,f,true)-ki*bound(ideal,joint,f,false),km*mr-km*mi);
        let risk=dev::integrate(s,|u:w::Rows|z::risk(a,p,h::channels::<P>(dev::roster(s),u,true)+seq![],start,n,l,r));
        let price=dev::factor(s)*(support::mass(h::laws(dev::roster(s)))*prices::total(caps));
        d*traffic::dist(kr*votes(actual,rv,f),ki*votes(ideal,iv,f))<=d*fee+km*(d*risk+price)
    }),
{
    envelope(actual,rv,joint,f);envelope(ideal,iv,joint,f);
    let mr=model::<P,_,_>(s,a,p,l,start,n,true);let mi=model::<P,_,_>(s,a,p,r,start,n,false);
    let v=kr*votes(actual,rv,f);let u=ki*votes(ideal,iv,f);
    let lo=kr*bound(actual,joint,f,false)-ki*bound(ideal,joint,f,true);
    let hi=kr*bound(actual,joint,f,true)-ki*bound(ideal,joint,f,false);
    let fee=residual(lo,hi,km*mr-km*mi);
    assert(lo<=v-u<=hi) by(nonlinear_arith) requires
        bound(actual,joint,f,false)<=votes(actual,rv,f)<=bound(actual,joint,f,true),
        bound(ideal,joint,f,false)<=votes(ideal,iv,f)<=bound(ideal,joint,f,true),
        v==kr*votes(actual,rv,f),u==ki*votes(ideal,iv,f),
        lo==kr*bound(actual,joint,f,false)-ki*bound(ideal,joint,f,true),
        hi==kr*bound(actual,joint,f,true)-ki*bound(ideal,joint,f,false);
    let diff=km*mr-km*mi;
    assert(-fee<=v-u-diff<=fee);
    assert(-(km*traffic::dist(mr,mi))<=diff<=km*traffic::dist(mr,mi)) by(nonlinear_arith)
        requires diff==km*mr-km*mi,traffic::dist(mr,mi)==if mr>mi {(mr-mi) as nat}else{(mi-mr) as nat};
    assert(traffic::dist(v,u)<=fee+km*traffic::dist(mr,mi));
    dev::application::<P,_,_>(s,a,p,l,r,start,n,d,caps);
    let risk=dev::integrate(s,|u:w::Rows|z::risk(a,p,h::channels::<P>(dev::roster(s),u,true)+seq![],start,n,l,r));
    let price=dev::factor(s)*(support::mass(h::laws(dev::roster(s)))*prices::total(caps));
    let cs=|u:w::Rows,bit:bool|h::channels::<P>(dev::roster(s),u,bit)+seq![];
    assert((|u:w::Rows|h::vote(cs(u,true),z::driver(a,false,p,l),start,n)) =~=
           (|u:w::Rows|h::vote(h::channels::<P>(dev::roster(s),u,true)+seq![],z::driver(a,false,p,l),start,n)));
    assert((|u:w::Rows|h::vote(cs(u,false),z::driver(a,true,p,r),start,n)) =~=
           (|u:w::Rows|h::vote(h::channels::<P>(dev::roster(s),u,false)+seq![],z::driver(a,true,p,r),start,n)));
    assert((|u:w::Rows|z::risk(a,p,cs(u,true),start,n,l,r)) =~=
           (|u:w::Rows|z::risk(a,p,h::channels::<P>(dev::roster(s),u,true)+seq![],start,n,l,r)));
    assert(d*traffic::dist(mr,mi)<=d*risk+price);
    assert(d*traffic::dist(v,u)<=d*fee+km*(d*risk+price)) by(nonlinear_arith)
        requires traffic::dist(v,u)<=fee+km*traffic::dist(mr,mi),d*traffic::dist(mr,mi)<=d*risk+price;
}
}
