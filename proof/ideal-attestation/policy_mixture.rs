// Finite mixing after conditioning both measured application experiments on one policy seed.
pub mod policy_mixture {
use super::*;
use device_prefix::endpoints::{bind,integrate};
use measured_application::{Transcript,Viewer,accept};
use confined_boundary::receipt_channel_hybrid::guess;
verus! {
pub struct Fiber<V,P> {
    pub device:Law<Transcript<V,P>>, pub reference:Law<Transcript<V,P>>,
    pub tickets:nat, pub cost:nat,
}
impl<V,P> Fiber<V,P> {
    pub open spec fn rows(self,arm:bool)->Law<Transcript<V,P>> {
        if arm {self.device} else {self.reference}
    }
    pub open spec fn qualifies<U,A>(self,v:Viewer<V,P,U,A>)->bool {
        let x=accept(v,self.device); let y=accept(v,self.reference);
        &&& self.tickets>0 && weight(self.device)==self.tickets && weight(self.reference)==self.tickets
        &&& x<=self.tickets && y<=self.tickets && self.cost<=self.tickets
        &&& x<=y+self.cost && y<=x+self.cost
    }
}
pub open spec fn positive<K>(seeds:Law<K>,k:K)->bool {
    exists|i:int| 0<=i<seeds.len() && #[trigger] seeds[i].0==k && seeds[i].1>0
}
pub open spec fn valid<K>(seeds:Law<K>,w:spec_fn(K)->nat,d:nat,r:spec_fn(K)->nat)->bool {
    d>0 && forall|k:K| #[trigger] positive(seeds,k) ==> w(k)>0 && r(k)*w(k)==d
}
// A common multiple always exists. The caller may use a smaller common multiple.
pub open spec fn refinement<K>(seeds:Law<K>,w:spec_fn(K)->nat)->(nat,spec_fn(K)->nat)
    decreases seeds.len(),
{
    if seeds.len()==0 {(1nat,|_:K|0nat)} else {
        let p=refinement(seeds.drop_last(),w); let (k,m)=seeds.last();
        if m==0 {p} else {(p.0*w(k),|a:K| if a==k {p.0} else {(p.1)(a)*w(k)})}
    }
}
proof fn support_push<K>(seeds:Law<K>,k:K)
    requires seeds.len()>0,
    ensures positive(seeds,k)==(positive(seeds.drop_last(),k) || (seeds.last().0==k && seeds.last().1>0)),
{
    let prior=seeds.drop_last();
    if positive(prior,k) {let i=choose|i:int|0<=i<prior.len() && #[trigger] prior[i].0==k && prior[i].1>0;
        assert(seeds[i]==prior[i]);}
    if positive(seeds,k) {let i=choose|i:int|0<=i<seeds.len() && #[trigger] seeds[i].0==k && seeds[i].1>0;
        if i<prior.len(){assert(prior[i]==seeds[i]);}else{assert(seeds[i]==seeds.last());}}
    assert(seeds[seeds.len()-1]==seeds.last());
}
pub proof fn construct<K>(seeds:Law<K>,w:spec_fn(K)->nat)
    requires forall|k:K| #[trigger] positive(seeds,k) ==> w(k)>0,
    ensures valid(seeds,w,refinement(seeds,w).0,refinement(seeds,w).1),
    decreases seeds.len(),
{
    let full=refinement(seeds,w);
    if seeds.len()>0 {
        let prev=seeds.drop_last(); let (k,m)=seeds.last(); let p=refinement(prev,w);
        assert forall|a:K| #[trigger] positive(prev,a) implies w(a)>0 by {support_push(seeds,a);}
        construct(prev,w);support_push(seeds,k);
        if m>0 {assert(p.0*w(k)>0) by(nonlinear_arith) requires p.0>0,w(k)>0;}
        assert forall|a:K| #[trigger] positive(seeds,a) implies w(a)>0 && (full.1)(a)*w(a)==full.0 by {
            support_push(seeds,a);
            if m>0 && k!=a {
                assert((p.1)(a)*w(k)*w(a)==p.0*w(k)) by(nonlinear_arith) requires (p.1)(a)*w(a)==p.0;
            }
        }
    } else {assert forall|k:K| !#[trigger] positive(seeds,k) by {};}
}
pub open spec fn refined<K>(seeds:Law<K>,r:spec_fn(K)->nat)->Law<K> {
    seeds.map(|_:int,e:(K,nat)|(e.0,e.1*r(e.0)))
}
proof fn change_weight<K>(seeds:Law<K>,r:spec_fn(K)->nat,f:spec_fn(K)->nat)
    ensures expectation(refined(seeds,r),f)==expectation(seeds,|k:K|r(k)*f(k)), decreases seeds.len(),
{
    if seeds.len()>0 {
        let old=seeds.drop_last(); let (k,m)=seeds.last();change_weight(old,r,f);
        assert(refined(seeds,r).drop_last() =~= refined(old,r));
        assert(refined(seeds,r).last()==(k,m*r(k)));
        assert((m*r(k))*f(k)==m*(r(k)*f(k))) by(nonlinear_arith);
    } else {assert(refined(seeds,r).len()==0);}
}
pub type Tagged<K,V,P>=(K,Transcript<V,P>);
pub open spec fn mixed<K,V,P>(seeds:Law<K>,g:spec_fn(K)->Fiber<V,P>,arm:bool,r:spec_fn(K)->nat)
    ->Law<Tagged<K,V,P>> {
    bind(refined(seeds,r),|k:K|pushforward(g(k).rows(arm),|t:Transcript<V,P>|(k,t)))
}
pub proof fn integral<K,V,P>(seeds:Law<K>,g:spec_fn(K)->Fiber<V,P>,arm:bool,r:spec_fn(K)->nat,f:spec_fn(Tagged<K,V,P>)->nat)
    ensures expectation(mixed(seeds,g,arm,r),f)==expectation(seeds,|k:K|r(k)*expectation(g(k).rows(arm),|t:Transcript<V,P>|f((k,t)))),
{
    let next=|k:K|pushforward(g(k).rows(arm),|t:Transcript<V,P>|(k,t));
    let inner=|k:K|expectation(next(k),f); let projected=|k:K|expectation(g(k).rows(arm),|t:Transcript<V,P>|f((k,t)));
    assert forall|k:K| #[trigger] inner(k)==projected(k) by {
        let tag=|t:Transcript<V,P>|(k,t);
        assert(next(k)==pushforward(g(k).rows(arm),tag));
        weighted_push(g(k).rows(arm),tag,f);
        assert((|t:Transcript<V,P>|f(tag(t))) =~= (|t:Transcript<V,P>|f((k,t))));
    }
    integrate(refined(seeds,r),next,f);finite_oracle::agree(refined(seeds,r),inner,projected);change_weight(seeds,r,projected);
    assert((|k:K|r(k)*projected(k)) =~= (|k:K|r(k)*expectation(g(k).rows(arm),|t:Transcript<V,P>|f((k,t)))));
    assert(mixed(seeds,g,arm,r)==bind(refined(seeds,r),next));
    assert(expectation(mixed(seeds,g,arm,r),f)==expectation(refined(seeds,r),inner));
}
proof fn order<K>(seeds:Law<K>,f:spec_fn(K)->nat,g:spec_fn(K)->nat)
    requires forall|k:K| #[trigger] positive(seeds,k) ==> f(k)<=g(k),
    ensures expectation(seeds,f)<=expectation(seeds,g), decreases seeds.len(),
{
    if seeds.len()>0 {let prev=seeds.drop_last();let (k,m)=seeds.last();
        assert forall|x:K| #[trigger] positive(prev,x) implies f(x)<=g(x) by {support_push(seeds,x);}
        order(prev,f,g);support_push(seeds,k);
        assert(expectation(seeds,f)==expectation(prev,f)+m*f(k));assert(expectation(seeds,g)==expectation(prev,g)+m*g(k));
        if m>0 {assert(m*f(k)<=m*g(k)) by(nonlinear_arith) requires f(k)<=g(k);}
        else {assert(m*f(k)==0 && m*g(k)==0) by(nonlinear_arith) requires m==0;}
    }
}
proof fn equal_on<K>(seeds:Law<K>,f:spec_fn(K)->nat,g:spec_fn(K)->nat)
    requires forall|k:K| #[trigger] positive(seeds,k) ==> f(k)==g(k),
    ensures expectation(seeds,f)==expectation(seeds,g),
{order(seeds,f,g);order(seeds,g,f);}

pub open spec fn event<K,V,P,U,A>(v:spec_fn(K)->Viewer<V,P,U,A>)->spec_fn(Tagged<K,V,P>)->nat {
    |z:Tagged<K,V,P>| if ((v(z.0)).test)(z.1.0,z.1.1){1nat}else{0nat}
}
pub proof fn arm_mass<K,V,P>(seeds:Law<K>,g:spec_fn(K)->Fiber<V,P>,arm:bool,d:nat,r:spec_fn(K)->nat)
    requires valid(seeds,|k:K|g(k).tickets,d,r),
        forall|k:K| #[trigger] positive(seeds,k) ==> weight(g(k).rows(arm))==g(k).tickets,
    ensures weight(mixed(seeds,g,arm,r))==weight(seeds)*d,
{
    let unit=|_:Tagged<K,V,P>|1nat;
    let local=|k:K|r(k)*expectation(g(k).rows(arm),|t:Transcript<V,P>|unit((k,t)));
    let fixed=|_:K|d;
    integral(seeds,g,arm,r,unit);finite_oracle::constant(mixed(seeds,g,arm,r),unit,1);
    assert forall|k:K| #[trigger] positive(seeds,k) implies local(k)==fixed(k) by {
        finite_oracle::constant(g(k).rows(arm),|t:Transcript<V,P>|unit((k,t)),1);
    }
    equal_on(seeds,local,fixed);finite_oracle::constant(seeds,fixed,d);
}
pub proof fn marginal<K,V,P>(seeds:Law<K>,g:spec_fn(K)->Fiber<V,P>,arm:bool,d:nat,r:spec_fn(K)->nat,k0:K)
    requires valid(seeds,|k:K|g(k).tickets,d,r),
        forall|k:K| #[trigger] positive(seeds,k) ==> weight(g(k).rows(arm))==g(k).tickets,
    ensures expectation(mixed(seeds,g,arm,r),|z:Tagged<K,V,P>|if z.0==k0{1nat}else{0nat})
        ==d*expectation(seeds,finite_oracle::atom(k0)),
{
    let f=|z:Tagged<K,V,P>|if z.0==k0{1nat}else{0nat};let a=finite_oracle::atom(k0);
    let local=|k:K|r(k)*expectation(g(k).rows(arm),|t:Transcript<V,P>|f((k,t)));
    let scaled=|k:K|d*a(k);integral(seeds,g,arm,r,f);
    assert forall|k:K| #[trigger] positive(seeds,k) implies local(k)==scaled(k) by {
        finite_oracle::constant(g(k).rows(arm),|t:Transcript<V,P>|f((k,t)),a(k));
        if k==k0{assert(a(k)==1);}else{assert(a(k)==0);}
    }
    equal_on(seeds,local,scaled);scale_sum(seeds,d,a);
}
proof fn scale_sum<K>(seeds:Law<K>,d:nat,f:spec_fn(K)->nat)
    ensures expectation(seeds,|k:K|d*f(k))==d*expectation(seeds,f), decreases seeds.len(),
{
    let scaled=|k:K|d*f(k);
    if seeds.len()>0 {let p=seeds.drop_last();let (k,m)=seeds.last();scale_sum(p,d,f);
        assert(expectation(seeds,scaled)==expectation(p,scaled)+m*scaled(k));
        assert(expectation(p,scaled)==d*expectation(p,f));
        assert(d*expectation(seeds,f)==d*expectation(p,f)+m*(d*f(k))) by(nonlinear_arith)
            requires expectation(seeds,f)==expectation(p,f)+m*f(k);
    }else{assert(expectation(seeds,scaled)==0 && expectation(seeds,f)==0);
        assert(d*expectation(seeds,f)==0) by(nonlinear_arith) requires expectation(seeds,f)==0;}
}
proof fn arm_event<K,V,P,U,A>(seeds:Law<K>,g:spec_fn(K)->Fiber<V,P>,arm:bool,v:spec_fn(K)->Viewer<V,P,U,A>,r:spec_fn(K)->nat)
    ensures expectation(mixed(seeds,g,arm,r),event(v))==expectation(seeds,|k:K|r(k)*accept(v(k),g(k).rows(arm))),
{
    let f=event(v);integral(seeds,g,arm,r,f);
    let raw=|k:K|r(k)*expectation(g(k).rows(arm),|t:Transcript<V,P>|f((k,t)));
    let named=|k:K|r(k)*accept(v(k),g(k).rows(arm));
    assert forall|k:K| #[trigger] raw(k)==named(k) by {
        let a=|t:Transcript<V,P>|f((k,t));
        let b=|t:Transcript<V,P>|if ((v(k)).test)(t.0,t.1){1nat}else{0nat};
        assert(a =~= b);
    }
    assert(raw =~= named);
}
pub open spec fn cost<K,V,P>(seeds:Law<K>,g:spec_fn(K)->Fiber<V,P>,r:spec_fn(K)->nat)->nat {
    expectation(seeds,|k:K|r(k)*g(k).cost)
}
pub proof fn complete<K,V,P,U,A>(seeds:Law<K>,g:spec_fn(K)->Fiber<V,P>,v:spec_fn(K)->Viewer<V,P,U,A>,d:nat,r:spec_fn(K)->nat)
    requires valid(seeds,|k:K|g(k).tickets,d,r),
        forall|k:K| #[trigger] positive(seeds,k) ==> g(k).qualifies(v(k)),
    ensures ({let l=mixed(seeds,g,true,r);let h=mixed(seeds,g,false,r);let w=weight(seeds)*d;let c=cost(seeds,g,r);
        let x=expectation(l,event(v));let y=expectation(h,event(v));
        &&& weight(l)==w && weight(h)==w && x<=w && y<=w && c<=w
        &&& x<=y+c && y<=x+c && guess(x,y,w)<=w+c && guess(y,x,w)<=w+c }),
{
    let x=|k:K|r(k)*accept(v(k),g(k).device);let y=|k:K|r(k)*accept(v(k),g(k).reference);
    let c=|k:K|r(k)*g(k).cost;let fixed=|_:K|d;
    arm_mass(seeds,g,true,d,r);arm_mass(seeds,g,false,d,r);arm_event(seeds,g,true,v,r);arm_event(seeds,g,false,v,r);
    assert(x =~= (|k:K|r(k)*accept(v(k),g(k).rows(true))));
    assert(y =~= (|k:K|r(k)*accept(v(k),g(k).rows(false))));
    assert forall|k:K| #[trigger] positive(seeds,k) implies x(k)<=y(k)+c(k) && y(k)<=x(k)+c(k) &&
        x(k)<=d && y(k)<=d && c(k)<=d by {
        let a=accept(v(k),g(k).device);let b=accept(v(k),g(k).reference);let u=g(k).cost;let w=g(k).tickets;
        assert(r(k)*a<=r(k)*b+r(k)*u && r(k)*b<=r(k)*a+r(k)*u) by(nonlinear_arith) requires a<=b+u,b<=a+u;
        assert(r(k)*a<=d && r(k)*b<=d && r(k)*u<=d) by(nonlinear_arith) requires a<=w,b<=w,u<=w,r(k)*w==d;
    }
    order(seeds,x,|k:K|y(k)+c(k));order(seeds,y,|k:K|x(k)+c(k));
    device_prefix::endpoints::add(seeds,y,c);device_prefix::endpoints::add(seeds,x,c);
    order(seeds,x,fixed);order(seeds,y,fixed);order(seeds,c,fixed);finite_oracle::constant(seeds,fixed,d);
}
pub open spec fn erase<K,V,P>(rows:Law<Tagged<K,V,P>>)->Law<Transcript<V,P>> {
    pushforward(rows,|z:Tagged<K,V,P>|z.1)
}
pub proof fn hidden<K,V,P,U,A>(seeds:Law<K>,g:spec_fn(K)->Fiber<V,P>,v:Viewer<V,P,U,A>,d:nat,r:spec_fn(K)->nat)
    requires valid(seeds,|k:K|g(k).tickets,d,r),
        forall|k:K| #[trigger] positive(seeds,k) ==> g(k).qualifies(v),
    ensures ({let l=erase(mixed(seeds,g,true,r));let h=erase(mixed(seeds,g,false,r));
        let w=weight(seeds)*d;let c=cost(seeds,g,r);let x=accept(v,l);let y=accept(v,h);
        &&& weight(l)==w && weight(h)==w && x<=w && y<=w && c<=w
        &&& x<=y+c && y<=x+c && guess(x,y,w)<=w+c && guess(y,x,w)<=w+c }),
{
    let family=|_:K|v;complete(seeds,g,family,d,r);
    let yes=|t:Transcript<V,P>|if (v.test)(t.0,t.1){1nat}else{0nat};
    let project=|z:Tagged<K,V,P>|z.1;
    weighted_push(mixed(seeds,g,true,r),project,yes);weighted_push(mixed(seeds,g,false,r),project,yes);
    assert((|z:Tagged<K,V,P>|yes(project(z))) =~= event(family));
}
}
}
