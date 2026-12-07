//! Lift application-only packet votes to the physical count-free experiment.
use super::*;
verus! {
pub struct Extras<A> {
    // The round indices retain the order relative to the application bytes.
    pub handshakes:Seq<(nat,r::Fragment)>,
    pub flags:Seq<(nat,Option<bool>,Option<bool>)>,
    pub receipts:Seq<(nat,bool,Seq<u8>)>,
    pub addressed:Seq<(nat,A)>,
    pub driver:Seq<(nat,Seq<u8>)>,
}
pub struct View<A> {pub application:Seq<r::Fragment>,pub extras:Extras<A>}
pub type Expand<A>=spec_fn(Seq<r::Fragment>)->Extras<A>;
pub type Test<A>=spec_fn(View<A>)->bool;
pub type Physical<A>=spec_fn(Pair,Pair)->View<A>;
#[verifier::reject_recursive_types(A)]
pub struct Experiment<A> {
    pub policy:Policy,pub fuel:nat,pub expand:Expand<A>,pub test:Test<A>,
}
pub open spec fn model<A>(e:Experiment<A>,a:Frames,b:Frames)->View<A> {
    let o=events(r::Link::Outer,a);let i=events(r::Link::Inner,b);
    let h=r::merge(grants(e.policy,seq![],o,i,e.fuel),o,i);
    View{application:h,extras:(e.expand)(h)}
}
pub open spec fn observer<A>(e:Experiment<A>)->Observer {
    Observer{policy:e.policy,fuel:e.fuel,judge:|h:Seq<r::Fragment>|(e.test)(View{application:h,extras:(e.expand)(h)})}
}
pub enum Reason { SamplingOrGrant,Handshake,Flags,Receipt,Addressed,Driver }
pub open spec fn mismatch<A>(v:View<A>,m:View<A>)->Option<Reason> {
    if v.application!=m.application {Some(Reason::SamplingOrGrant)}
    else if v.extras.handshakes!=m.extras.handshakes {Some(Reason::Handshake)}
    else if v.extras.flags!=m.extras.flags {Some(Reason::Flags)}
    else if v.extras.receipts!=m.extras.receipts {Some(Reason::Receipt)}
    else if v.extras.addressed!=m.extras.addressed {Some(Reason::Addressed)}
    else if v.extras.driver!=m.extras.driver {Some(Reason::Driver)}
    else {None}
}
pub open spec fn mass(w:World,f:spec_fn(Pair,Pair)->nat)->nat {
    t::units(d::horizon())*t::sum(product(w.o0,w.o1),|k:Pair|t::sum(product(w.i0,w.i1),|j:Pair|f(k,j)))
}
pub open spec fn cause<A>(w:World,e:Experiment<A>,p:Physical<A>,arm:bool,k:Pair,j:Pair)->Option<Reason> {
    mismatch(p(k,j),model(e,frames(w.outer,arm,k),frames(w.inner,arm,j)))
}
pub open spec fn lost<A>(w:World,e:Experiment<A>,p:Physical<A>,arm:bool)->nat {
    mass(w,|k:Pair,j:Pair|t::vote(cause(w,e,p,arm,k,j).is_some()))
}
pub open spec fn accepted<A>(w:World,e:Experiment<A>,p:Physical<A>)->nat {
    mass(w,|k:Pair,j:Pair|t::vote((e.test)(p(k,j))))
}
proof fn product_bound(w:World,a:spec_fn(Pair,Pair)->nat,b:spec_fn(Pair,Pair)->nat,z:spec_fn(Pair,Pair)->nat)
    requires forall|k:Pair,j:Pair| #[trigger] t::dist(a(k,j),b(k,j))<=z(k,j),
    ensures t::dist(mass(w,a),mass(w,b))<=mass(w,z),
{
    hide(product);hide(t::sum);hide(t::units);
    let o=product(w.o0,w.o1);let i=product(w.i0,w.i1);let c=t::units(d::horizon());
    let aa=|k:Pair|t::sum(i,|j:Pair|a(k,j));
    let bb=|k:Pair|t::sum(i,|j:Pair|b(k,j));
    let zz=|k:Pair|t::sum(i,|j:Pair|z(k,j));
    assert forall|k:Pair| #[trigger] t::dist(aa(k),bb(k))<=zz(k) by {
        bounded_sum(i,|j:Pair|a(k,j),|j:Pair|b(k,j),|j:Pair|z(k,j));
    }
    bounded_sum(o,aa,bb,zz);
    assert(c*t::sum(o,aa)<=c*t::sum(o,bb)+c*t::sum(o,zz) &&
        c*t::sum(o,bb)<=c*t::sum(o,aa)+c*t::sum(o,zz)) by(nonlinear_arith)
        requires t::sum(o,aa)<=t::sum(o,bb)+t::sum(o,zz),t::sum(o,bb)<=t::sum(o,aa)+t::sum(o,zz);
}
pub proof fn view_vote<A>(e:Experiment<A>,v:View<A>,a:Frames,b:Frames)
    ensures t::dist(t::vote((e.test)(v)),t::vote(ballot(observer(e),a,b)))<=
        t::vote(mismatch(v,model(e,a,b)).is_some()),
{
    hide(grants);hide(r::merge);hide(events);
    let m=model(e,a,b);
    if mismatch(v,m).is_none() {assert(v==m);}
}
pub proof fn transfer<A>(w:World,e:Experiment<A>,p:Physical<A>,arm:bool)
    ensures t::dist(accepted(w,e,p),total(w,observer(e),arm,arm))<=lost(w,e,p,arm),
{
    hide(ballot);hide(observer);hide(model);hide(mismatch);hide(frames);hide(product);hide(t::sum);
    let a=|k:Pair,j:Pair|t::vote((e.test)(p(k,j)));
    let b=payoff(w,observer(e),arm,arm);
    let z=|k:Pair,j:Pair|t::vote(cause(w,e,p,arm,k,j).is_some());
    assert forall|k:Pair,j:Pair| #[trigger] t::dist(a(k,j),b(k,j))<=z(k,j) by {
        view_vote(e,p(k,j),frames(w.outer,arm,k),frames(w.inner,arm,j));
    }
    product_bound(w,a,b,z);
}
// Inputs are physical acceptance masses on the same scale. The two explicit
// sampling gaps compare actual driver laws to the conditional product-law replay.
pub proof fn physical<A>(w:World,e:Experiment<A>,left:Physical<A>,right:Physical<A>,
    actual_left:nat,actual_right:nat)
    requires valid(w.outer),valid(w.inner),
    ensures t::dist(actual_left,actual_right)<=
        t::dist(actual_left,accepted(w,e,left))+lost(w,e,left,false)+
        residual(w,observer(e),true)+residual(w,observer(e),false)+
        lost(w,e,right,true)+t::dist(accepted(w,e,right),actual_right),
{
    transfer(w,e,left,false);transfer(w,e,right,true);four(w,observer(e));
}

pub open spec fn packet_mass(w:World)->nat {mass(w,|_:Pair,_:Pair|1nat)}
pub(super) proof fn scale_dist(a:nat,b:nat,c:nat)
    ensures t::dist(c*a,c*b)==c*t::dist(a,b),
{
    if a>=b {
        assert(c*a==c*b+c*((a-b) as nat)) by(nonlinear_arith) requires a==b+((a-b) as nat);
    } else {
        assert(c*b==c*a+c*((b-a) as nat)) by(nonlinear_arith) requires b==a+((b-a) as nat);
    }
}
pub(super) proof fn common_scale(a:nat,m:nat,b:nat,n:nat,d:nat,l:nat,r:nat,cost:nat)
    requires t::dist(l,r)<=cost,
    ensures d*t::dist(a*n,b*m)<=n*t::dist(d*a,m*l)+m*n*cost+m*t::dist(n*r,d*b),
{
    scale_dist(a*n,b*m,d);scale_dist(d*a,m*l,n);scale_dist(l,r,m*n);scale_dist(n*r,d*b,m);
    assert(d*(a*n)==n*(d*a) && d*(b*m)==m*(d*b) && n*(m*l)==(m*n)*l && m*(n*r)==(m*n)*r) by(nonlinear_arith);
    assert((m*n)*t::dist(l,r)<=(m*n)*cost) by(nonlinear_arith) requires t::dist(l,r)<=cost;
}
pub proof fn normalized<A>(w:World,e:Experiment<A>,left:Physical<A>,right:Physical<A>,
    a:nat,m:nat,b:nat,n:nat)
    requires valid(w.outer),valid(w.inner),a<=m,b<=n,m>0,n>0,packet_mass(w)>0,
    ensures ({
        let d=packet_mass(w);let l=accepted(w,e,left);let r=accepted(w,e,right);
        let inside=lost(w,e,left,false)+residual(w,observer(e),true)+
            residual(w,observer(e),false)+lost(w,e,right,true);
        &&& d*t::dist(a*n,b*m)<=n*t::dist(d*a,m*l)+m*n*inside+m*t::dist(n*r,d*b)
    }),
{
    hide(lost);hide(accepted);hide(packet_mass);hide(residual);
    let d=packet_mass(w);let l=accepted(w,e,left);let r=accepted(w,e,right);
    let inside=lost(w,e,left,false)+residual(w,observer(e),true)+
        residual(w,observer(e),false)+lost(w,e,right,true);
    physical(w,e,left,right,l,r);
    assert(t::dist(l,r)<=inside);
    common_scale(a,m,b,n,d,l,r,inside);
}
}
