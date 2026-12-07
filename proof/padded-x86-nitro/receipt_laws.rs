//! Price service confirmation at a stopped cut in the four-law application bound.
use vstd::prelude::*;
use roster::{noise,support,traffic,two,workers as w};
use crate::{device_rows as dev,exposure as x,history_laws as q,hybrid as h,normalized,
            overlap as z,prices,timed_issuer as t};
verus! {

pub enum Status { Pending, Refused, Confirmed }

// queued is the attributed FIFO prefix available after the preceding frame.
// expected is the public framed digest of this arm's retained ciphertext.
// None means that observation of the service's local return is unavailable.
pub struct Cut {
    pub queued:Seq<u8>, pub expected:Seq<u8>, pub low:nat, pub high:nat,
    pub returned:Option<bool>,
}
pub open spec fn valid(c:Cut)->bool {
    c.expected.len()==36 && c.expected.take(4)==seq![0u8,0u8,0u8,32u8] && c.low<=c.high<=36 && c.high<=c.queued.len()
}
pub open spec fn matches(c:Cut)->bool { c.queued.len()>=36 && c.queued.take(36)==c.expected }
pub open spec fn possible(c:Cut,s:Status)->bool {
    match s {
        Status::Pending=>c.returned!=Some(true),
        Status::Refused=>c.returned!=Some(false) && (c.low<36 || !matches(c)),
        Status::Confirmed=>c.returned!=Some(false) && c.high==36 && matches(c),
    }
}
pub proof fn returned_cut(c:Cut,n:nat,done:bool)
    requires valid(c),c.low<=n<=c.high,c.returned.is_some() ==> c.returned==Some(done),
    ensures possible(c,if !done {Status::Pending} else if c.queued.take(n as int)==c.expected
                        {Status::Confirmed}else{Status::Refused}),
{}

pub type Atom<T> = (T,Seq<Status>);
pub type Rows<T> = spec_fn(T)->Seq<Seq<Status>>;
pub type Cuts<T> = spec_fn(T)->Seq<Cut>;
pub type Fine<T> = q::Laws<Atom<T>>;

pub open spec fn feasible(c:Seq<Cut>,s:Seq<Status>)->bool {
    c.len()==s.len() && forall|i:int| 0<=i<c.len() ==> possible(c[i],#[trigger] s[i])
}
pub open spec fn decided<T>(v:T,c:Seq<Cut>,f:spec_fn(Atom<T>)->bool)->bool {
    forall|a:Seq<Status>,b:Seq<Status>| feasible(c,a) && feasible(c,b) ==> f((v,a))==f((v,b))
}
pub open spec fn supported<T>(v:T,c:Seq<Cut>,rows:Seq<Seq<Status>>,l:Fine<T>)->bool {
    forall|i:int| 0<=i<rows.len() && !feasible(c,#[trigger] rows[i]) ==> {
        let key=(v,rows[i]);
        (l.real)(key)+(l.ideal)(key)+(l.model_real)(key)+(l.model_ideal)(key)==0
    }
}
pub open spec fn group<T>(v:T,rows:Seq<Seq<Status>>)->Seq<Atom<T>> {
    Seq::new(rows.len(),|i:int|(v,rows[i]))
}
pub open spec fn bins<T>(vs:Seq<T>,rows:Rows<T>)->Seq<Atom<T>> decreases vs.len() {
    if vs.len()==0 {seq![]} else {bins(vs.drop_last(),rows)+group(vs.last(),rows(vs.last()))}
}
pub open spec fn sides<T>(g:Seq<Atom<T>>,l:Fine<T>,f:spec_fn(Atom<T>)->bool)->(nat,nat) {
    (q::votes(g,l.real,f)+q::votes(g,l.model_ideal,f),q::votes(g,l.ideal,f)+q::votes(g,l.model_real,f))
}
pub open spec fn group_cost<T>(v:T,c:Seq<Cut>,rows:Seq<Seq<Status>>,l:Fine<T>,f:spec_fn(Atom<T>)->bool)->nat {
    let (a,b)=sides(group(v,rows),l,|_:Atom<T>|true);
    q::surplus(a-b) + if decided(v,c,f) {0} else if a<b {a} else {b}
}
pub open spec fn cost<T>(vs:Seq<T>,l:Fine<T>,cuts:Cuts<T>,rows:Rows<T>,f:spec_fn(Atom<T>)->bool)->nat
    decreases vs.len(),
{
    if vs.len()==0 {0} else {
        let v=vs.last();cost(vs.drop_last(),l,cuts,rows,f)+group_cost(v,cuts(v),rows(v),l,f)
    }
}

proof fn add_votes<U>(xs:Seq<U>,ys:Seq<U>,m:q::Mass<U>,f:spec_fn(U)->bool)
    ensures q::votes(xs+ys,m,f)==q::votes(xs,m,f)+q::votes(ys,m,f),decreases ys.len(),
{
    if ys.len()>0 {
        add_votes(xs,ys.drop_last(),m,f);
        q::step(xs+ys,m,f);q::step(ys,m,f);
        assert((xs+ys).drop_last() =~= xs+ys.drop_last());
    } else {assert(xs+ys =~= xs);}
}
proof fn add_delta<T>(xs:Seq<Atom<T>>,ys:Seq<Atom<T>>,l:Fine<T>,f:spec_fn(Atom<T>)->bool)
    ensures q::delta(xs+ys,l,f)==q::delta(xs,l,f)+q::delta(ys,l,f),
{
    add_votes(xs,ys,l.real,f);add_votes(xs,ys,l.ideal,f);
    add_votes(xs,ys,l.model_real,f);add_votes(xs,ys,l.model_ideal,f);
}

proof fn one_law<T>(v:T,c:Seq<Cut>,rs:Seq<Seq<Status>>,m:q::Mass<Atom<T>>,f:spec_fn(Atom<T>)->bool,b:bool)
    requires forall|i:int| 0<=i<rs.len() && !feasible(c,#[trigger] rs[i]) ==> m((v,rs[i]))==0,
    ensures ({
        let g=group(v,rs);let total=q::votes(g,m,|_:Atom<T>|true);let selected=q::votes(g,m,f);
        &&& selected<=total
        &&& (forall|a:Seq<Status>| feasible(c,a) ==> #[trigger] f((v,a))==b)
                ==> selected==(if b {total}else{0nat})
    }),decreases rs.len(),
{
    if rs.len()>0 {
        let p=rs.drop_last();let g=group(v,rs);let last=rs.last();
        assert(g.drop_last() =~= group(v,p));
        assert forall|i:int| 0<=i<p.len() && !feasible(c,#[trigger] p[i]) implies m((v,p[i]))==0 by {
            assert(p[i]==rs[i]);
        }
        one_law(v,c,p,m,f,b);q::step(g,m,f);q::step(g,m,|_:Atom<T>|true);
        assert(g.last()==(v,last));
        if !feasible(c,last) {assert(m((v,last))==0);}
    }
}

proof fn group_bound<T>(v:T,c:Seq<Cut>,rs:Seq<Seq<Status>>,l:Fine<T>,f:spec_fn(Atom<T>)->bool)
    requires supported(v,c,rs,l),
    ensures ({
        let g=group(v,rs);let fee=group_cost(v,c,rs,l,f);let all=q::delta(g,l,|_:Atom<T>|true);
        all-fee<=q::delta(g,l,f)<=fee
    }),
{
    let b=exists|a:Seq<Status>| feasible(c,a) && #[trigger] f((v,a));
    if decided(v,c,f) {
        assert forall|a:Seq<Status>| feasible(c,a) implies #[trigger] f((v,a))==b by {
            if b {
                let witness=choose|s:Seq<Status>| feasible(c,s) && #[trigger] f((v,s));
                assert(f((v,a))==f((v,witness)));
            }
        }
    }
    one_law(v,c,rs,l.real,f,b);one_law(v,c,rs,l.ideal,f,b);
    one_law(v,c,rs,l.model_real,f,b);one_law(v,c,rs,l.model_ideal,f,b);
}

// One group contains the whole stopped history and every receipt outcome at
// that cut. Multiple unresolved reads in the same history incur one group fee.
pub proof fn interval<T>(vs:Seq<T>,l:Fine<T>,cuts:Cuts<T>,rows:Rows<T>,f:spec_fn(Atom<T>)->bool)
    requires forall|i:int| 0<=i<vs.len() ==> supported(#[trigger] vs[i],cuts(vs[i]),rows(vs[i]),l),
    ensures ({
        let yes=|_:Atom<T>|true;let g=bins(vs,rows);let fee=cost(vs,l,cuts,rows,f);
        q::delta(g,l,yes)-fee<=q::delta(g,l,f)<=fee
    }),decreases vs.len(),
{
    if vs.len()>0 {
        let v=vs.last();let p=vs.drop_last();let b=bins(p,rows);let g=group(v,rows(v));
        assert forall|i:int| 0<=i<p.len() implies supported(#[trigger] p[i],cuts(p[i]),rows(p[i]),l) by {
            assert(p[i]==vs[i]);
        }
        interval(p,l,cuts,rows,f);group_bound(v,cuts(v),rows(v),l,f);
        add_delta(b,g,l,f);add_delta(b,g,l,|_:Atom<T>|true);
    }
}
pub struct Trial<T> {
    pub history:T, pub consumed:Seq<Seq<u8>>, pub returned:Seq<bool>, pub weight:nat,
}
pub open spec fn routed<T>(x:Trial<T>,cuts:Cuts<T>)->bool {
    let cs=cuts(x.history);
    &&& cs.len()==x.consumed.len()==x.returned.len()
    &&& forall|i:int| 0<=i<cs.len() ==> {
        let c=cs[i];let bytes=#[trigger] x.consumed[i];
        &&& valid(c) && c.low<=bytes.len()<=c.high
        &&& bytes==c.queued.take(bytes.len() as int)
        &&& c.returned.is_some() ==> c.returned==Some(x.returned[i])
    }
}
pub open spec fn atom<T>(x:Trial<T>,cuts:Cuts<T>)->Atom<T> {
    (x.history,Seq::new(x.returned.len(),|i:int|
        if !x.returned[i] {Status::Pending} else if x.consumed[i]==cuts(x.history)[i].expected
        {Status::Confirmed} else {Status::Refused}))
}
pub proof fn routed_support<T>(x:Trial<T>,cuts:Cuts<T>)
    requires routed(x,cuts),ensures feasible(cuts(x.history),atom(x,cuts).1),
{
    let c=cuts(x.history);let labels=atom(x,cuts).1;
    assert forall|i:int| 0<=i<c.len() implies possible(c[i],#[trigger] labels[i]) by {
        let bytes=x.consumed[i];
        returned_cut(c[i],bytes.len(),x.returned[i]);
    }
}
pub open spec fn population<T>(xs:Seq<Trial<T>>,cuts:Cuts<T>,k:Atom<T>)->nat decreases xs.len() {
    if xs.len()==0 {0} else {
        let x=xs.last();
        population(xs.drop_last(),cuts,k)+if atom(x,cuts)==k {x.weight}else{0}
    }
}
pub open spec fn total<T>(xs:Seq<Trial<T>>)->nat decreases xs.len() {
    if xs.len()==0 {0} else {total(xs.drop_last())+xs.last().weight}
}
pub open spec fn covered<T>(xs:Seq<Trial<T>>,cuts:Cuts<T>,keys:Seq<Atom<T>>)->bool {
    forall|i:int| 0<=i<xs.len() ==> routed(#[trigger] xs[i],cuts) && keys.contains(atom(xs[i],cuts))
}
pub open spec fn scaled<T>(xs:Seq<Trial<T>>,cuts:Cuts<T>,scale:nat)->q::Mass<Atom<T>> {
    |a:Atom<T>|scale*population(xs,cuts,a)
}
proof fn mass_step<T>(ks:Seq<Atom<T>>,xs:Seq<Trial<T>>,cuts:Cuts<T>,scale:nat)
    requires xs.len()>0,ks.no_duplicates(),
    ensures ({
        let k=atom(xs.last(),cuts);let yes=|_:Atom<T>|true;
        let p=xs.drop_last();let addition=if ks.contains(k) {scale*xs.last().weight}else{0};
        q::votes(ks,scaled(xs,cuts,scale),yes)
        ==q::votes(ks,scaled(p,cuts,scale),yes)+addition
    }),decreases ks.len(),
{
    if ks.len()>0 {
        let p=ks.drop_last();let k=atom(xs.last(),cuts);let yes=|_:Atom<T>|true;
        mass_step(p,xs,cuts,scale);
        q::step(ks,scaled(xs,cuts,scale),yes);
        q::step(ks,scaled(xs.drop_last(),cuts,scale),yes);
        if ks.last()==k {
            assert(!p.contains(k));
            assert(scale*population(xs,cuts,k)==scale*population(xs.drop_last(),cuts,k)+scale*xs.last().weight)
                by(nonlinear_arith) requires population(xs,cuts,k)==population(xs.drop_last(),cuts,k)+xs.last().weight;
        }
        if ks.contains(k) {
            let i=choose|i:int| 0<=i<ks.len() && ks[i]==k;
            if i<p.len() {assert(p[i]==k);} else {assert(ks.last()==k);}
        }
        if p.contains(k) {
            let i=choose|i:int| 0<=i<p.len() && p[i]==k;
            assert(ks[i]==k);
        }
        if ks.last()==k {assert(ks[ks.len()-1]==k);}
        assert(ks.contains(k)==(p.contains(k)||ks.last()==k));
    }
}
pub proof fn normalized_population<T>(xs:Seq<Trial<T>>,cuts:Cuts<T>,ks:Seq<Atom<T>>,scale:nat)
    requires ks.no_duplicates(),covered(xs,cuts,ks),
    ensures q::votes(ks,scaled(xs,cuts,scale),|_:Atom<T>|true)==scale*total(xs),
    decreases xs.len()+ks.len(),
{
    if xs.len()>0 {
        let p=xs.drop_last();
        assert forall|i:int| 0<=i<p.len() implies routed(#[trigger] p[i],cuts) && ks.contains(atom(p[i],cuts)) by {
            assert(p[i]==xs[i]);
        }
        normalized_population(p,cuts,ks,scale);mass_step(ks,xs,cuts,scale);
        assert(ks.contains(atom(xs.last(),cuts)));
        assert(scale*total(xs)==scale*total(p)+scale*xs.last().weight) by(nonlinear_arith)
            requires total(xs)==total(p)+xs.last().weight;
        assert(q::votes(ks,scaled(xs,cuts,scale),|_:Atom<T>|true)==scale*total(xs));
    } else if ks.len()>0 {
        let p=ks.drop_last();
        normalized_population(xs,cuts,p,scale);
        q::step(ks,scaled(xs,cuts,scale),|_:Atom<T>|true);
        let m=scaled(xs,cuts,scale);let yes=|_:Atom<T>|true;
        assert(population(xs,cuts,ks.last())==0);
        assert(m(ks.last())==0) by(nonlinear_arith) requires m(ks.last())==scale*0nat;
        assert(q::votes(p,m,yes)==scale*total(xs));
        assert(q::votes(ks,m,yes)==q::votes(p,m,yes)+m(ks.last()));
        assert(q::votes(ks,scaled(xs,cuts,scale),|_:Atom<T>|true)==scale*total(xs));
    } else {
        assert(total(xs)==0);assert(scale*total(xs)==0) by(nonlinear_arith) requires total(xs)==0;
        assert(q::votes(ks,scaled(xs,cuts,scale),|_:Atom<T>|true)==0);
    }
}
pub proof fn absent<T>(xs:Seq<Trial<T>>,cuts:Cuts<T>,ks:Seq<Atom<T>>,k:Atom<T>)
    requires covered(xs,cuts,ks),!feasible(cuts(k.0),k.1),
    ensures population(xs,cuts,k)==0,decreases xs.len(),
{
    if xs.len()>0 {
        let p=xs.drop_last();
        assert forall|i:int| 0<=i<p.len() implies routed(#[trigger] p[i],cuts) && ks.contains(atom(p[i],cuts)) by {
            assert(p[i]==xs[i]);
        }
        absent(p,cuts,ks,k);routed_support(xs.last(),cuts);
    }
}

pub struct Populations<T> {
    pub real:Seq<Trial<T>>, pub ideal:Seq<Trial<T>>,
    pub model_real:Seq<Trial<T>>, pub model_ideal:Seq<Trial<T>>,
}
pub open spec fn denominator<T>(p:Populations<T>)->nat {
    total(p.real)*total(p.ideal)*total(p.model_real)*total(p.model_ideal)
}
pub open spec fn laws<T>(p:Populations<T>,c:Cuts<T>)->Fine<T> {
    let a=total(p.real);let b=total(p.ideal);let d=total(p.model_real);let e=total(p.model_ideal);
    q::Laws{real:scaled(p.real,c,b*d*e),ideal:scaled(p.ideal,c,a*d*e),
            model_real:scaled(p.model_real,c,a*b*e),model_ideal:scaled(p.model_ideal,c,a*b*d)}
}
pub open spec fn covers<T>(p:Populations<T>,c:Cuts<T>,ks:Seq<Atom<T>>)->bool {
    ks.no_duplicates() && covered(p.real,c,ks) && covered(p.ideal,c,ks)
        && covered(p.model_real,c,ks) && covered(p.model_ideal,c,ks)
}
pub proof fn four<T>(p:Populations<T>,c:Cuts<T>,vs:Seq<T>,rows:Rows<T>)
    requires covers(p,c,bins(vs,rows)),
    ensures ({
        let ks=bins(vs,rows);let mass=denominator(p);let l=laws(p,c);let yes=|_:Atom<T>|true;
        &&& q::votes(ks,l.real,yes)==mass && q::votes(ks,l.ideal,yes)==mass
        &&& q::votes(ks,l.model_real,yes)==mass && q::votes(ks,l.model_ideal,yes)==mass
        &&& forall|i:int| 0<=i<vs.len() ==> supported(#[trigger] vs[i],c(vs[i]),rows(vs[i]),l)
    }),
{
    let ks=bins(vs,rows);let l=laws(p,c);
    let a=total(p.real);let b=total(p.ideal);let d=total(p.model_real);let e=total(p.model_ideal);
    normalized_population(p.real,c,ks,b*d*e);normalized_population(p.ideal,c,ks,a*d*e);
    normalized_population(p.model_real,c,ks,a*b*e);normalized_population(p.model_ideal,c,ks,a*b*d);
    assert(b*d*e*a==a*b*d*e && a*d*e*b==a*b*d*e && a*b*e*d==a*b*d*e) by(nonlinear_arith);
    assert forall|i:int| 0<=i<vs.len() implies supported(#[trigger] vs[i],c(vs[i]),rows(vs[i]),l) by {
        let v=vs[i];let rs=rows(v);
        assert forall|j:int| 0<=j<rs.len() && !feasible(c(v),#[trigger] rs[j]) implies ({
            let k=(v,rs[j]);(l.real)(k)+(l.ideal)(k)+(l.model_real)(k)+(l.model_ideal)(k)==0
        }) by {
            let k=(v,rs[j]);
            absent(p.real,c,ks,k);absent(p.ideal,c,ks,k);
            absent(p.model_real,c,ks,k);absent(p.model_ideal,c,ks,k);
        }
    }
}

// The observed 35-byte forwarding limit rules out a positive confirmation at
// this address even when nothing in the archive distinguishes refusal from wait.
pub proof fn short_forward<T>(v:T,c:Cut)
    requires c.high<36,
    ensures decided(v,seq![c],|x:Atom<T>|x.1[0]==Status::Confirmed),
{
    let test=|x:Atom<T>|x.1[0]==Status::Confirmed;
    assert forall|a:Seq<Status>,b:Seq<Status>| feasible(seq![c],a) && feasible(seq![c],b)
        implies test((v,a))==test((v,b)) by {
        assert(possible(c,a[0]) && possible(c,b[0]));
    }
}

// A stopped read can be pending even when all bytes have been forwarded.
// A returned read has a unique status if its count bounds settle equality.
pub open spec fn resolved(c:Cut)->bool {
    valid(c) && match c.returned {
        None=>false,
        Some(false)=>true,
        Some(true)=>c.high<36 || c.low==36 || !matches(c),
    }
}
pub open spec fn resolved_status(c:Cut)->Status {
    if c.returned==Some(false) {Status::Pending}
    else if c.high==36 && matches(c) {Status::Confirmed}
    else {Status::Refused}
}
pub proof fn unique_status(c:Cut,s:Status)
    requires resolved(c),
    ensures possible(c,s)==(s==resolved_status(c)),
{
    match s {Status::Pending=>{},Status::Refused=>{},Status::Confirmed=>{}}
}

// Reading any function of these statuses adds no fee within this history.
// The coarse history mass and all other application charges remain in force.
pub proof fn resolved_group<T>(v:T,cs:Seq<Cut>,rs:Seq<Seq<Status>>,l:Fine<T>,f:spec_fn(Atom<T>)->bool)
    requires forall|i:int| 0<=i<cs.len() ==> resolved(#[trigger] cs[i]),
    ensures decided(v,cs,f), ({
        let (a,b)=sides(group(v,rs),l,|_:Atom<T>|true);
        group_cost(v,cs,rs,l,f)==q::surplus(a-b)
    }),
{
    assert forall|a:Seq<Status>,b:Seq<Status>| feasible(cs,a) && feasible(cs,b)
        implies f((v,a))==f((v,b)) by {
        assert(a =~= b) by {
            assert forall|i:int| 0<=i<a.len() implies a[i]==b[i] by {
                unique_status(cs[i],a[i]);
                unique_status(cs[i],b[i]);
            }
        }
    }
}

pub proof fn application<P:noise::Primitives,A,S,T>(s:dev::Sources,a:A,p:z::Policy<S>,l:z::Tape<S>,r:z::Tape<S>,
    start:z::Joint<S>,n:nat,d:nat,caps:Seq<nat>,proj:x::Projection<S,Atom<T>>,f:spec_fn(Atom<T>)->bool,
    vs:Seq<T>,pop:Populations<T>,cuts:Cuts<T>,rows:Rows<T>)
    requires covers(pop,cuts,bins(vs,rows)),denominator(pop)>0,
        start.issuer.rows.len()==start.issuer.grants.len(),d>0,two::scale()>0,
        forall|v:S| t::supported(#[trigger] l(v)), forall|v:S| t::supported(#[trigger] r(v)),
        forall|v:S,j:t::TimedHistory| (p.vote)(v,j)==f(#[trigger] proj(v,j)),
        h::valid::<P,_>(dev::roster(s),seq![],z::driver(a,true,p,r),start,n),
        normalized::priced::<P,_>(dev::roster(s),seq![],z::driver(a,true,p,r),start,n,d,caps),
        ({
            let laws=laws(pop,cuts);let mass=denominator(pop);
            let world=q::reference::<P,_,_,_>(s,a,p,l,r,start,n,proj);let j=x::joint_mass(s,world);
            &&& j>0
            &&& x::marginal(s,world,true,q::bins(bins(vs,rows),laws.model_real),j,mass)
            &&& x::marginal(s,world,false,q::bins(bins(vs,rows),laws.model_ideal),j,mass)
        }),
    ensures ({
        let laws=laws(pop,cuts);let mass=denominator(pop);
        let world=q::reference::<P,_,_,_>(s,a,p,l,r,start,n,proj);let j=x::joint_mass(s,world);
        let risk=dev::integrate(s,|u:w::Rows|z::risk(a,p,h::channels::<P>(dev::roster(s),u,true)+seq![],start,n,l,r));
        let price=dev::factor(s)*(support::mass(h::laws(dev::roster(s)))*prices::total(caps));
        d*j*traffic::dist(q::votes(bins(vs,rows),laws.real,f),q::votes(bins(vs,rows),laws.ideal,f))<=
            d*j*cost(vs,laws,cuts,rows,f)+mass*(d*risk+price)
    }),
{
    let laws=laws(pop,cuts);let mass=denominator(pop);four(pop,cuts,vs,rows);
    let yes=|_:Atom<T>|true;
    interval(vs,laws,cuts,rows,f);
    assert(q::delta(bins(vs,rows),laws,yes)==0);
    q::release_with_residual::<P,_,_,_>(s,a,p,l,r,start,n,d,caps,proj,f,bins(vs,rows),laws,mass,cost(vs,laws,cuts,rows,f));
}
}
