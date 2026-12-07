// Included inside the measured prefix module, using its actual projected device laws.
pub mod endpoints {
use super::*;
use crate::trial_sampling::copies;
verus! {
pub type End<S,V>=(S,Seq<V>);

pub open spec fn bind<X,Y>(rows:Law<X>,next:spec_fn(X)->Law<Y>)->Law<Y> decreases rows.len() {
    if rows.len()==0 {Seq::empty()} else {
        let (x,m)=rows.last();bind(rows.drop_last(),next)+copies(next(x),m)
    }
}
proof fn append<X>(a:Law<X>,b:Law<X>,f:spec_fn(X)->nat)
    ensures expectation(a+b,f)==expectation(a,f)+expectation(b,f) decreases b.len(),
{
    if b.len()==0 {assert(a+b =~= a);}else{
        assert((a+b).drop_last() =~= a+b.drop_last());assert((a+b).last()==b.last());append(a,b.drop_last(),f);
    }
}
proof fn copy_sum<X>(a:Law<X>,m:nat,f:spec_fn(X)->nat)
    ensures expectation(copies(a,m),f)==m*expectation(a,f) decreases a.len(),
{
    if a.len()>0 {
        let p=a.drop_last();let (x,q)=a.last();copy_sum(p,m,f);
        assert(copies(a,m).drop_last() =~= copies(p,m));assert(copies(a,m).last()==(x,m*q));
        assert(expectation(copies(a,m),f)==expectation(copies(p,m),f)+(m*q)*f(x));
        assert(m*expectation(a,f)==m*expectation(p,f)+(m*q)*f(x)) by(nonlinear_arith)
            requires expectation(a,f)==expectation(p,f)+q*f(x);
    }else{assert(copies(a,m).len()==0);assert(m*0nat==0) by(nonlinear_arith);}
}
pub proof fn integrate<X,Y>(rows:Law<X>,next:spec_fn(X)->Law<Y>,f:spec_fn(Y)->nat)
    ensures expectation(bind(rows,next),f)==expectation(rows,|x:X|expectation(next(x),f)) decreases rows.len(),
{
    if rows.len()>0{
        let p=rows.drop_last();let (x,m)=rows.last();integrate(p,next,f);
        append(bind(p,next),copies(next(x),m),f);copy_sum(next(x),m,f);
    }
}
proof fn below<X>(rows:Law<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat)
    requires forall|x:X| #[trigger]f(x)<=g(x), ensures expectation(rows,f)<=expectation(rows,g), decreases rows.len(),
{
    if rows.len()>0{let (x,m)=rows.last();below(rows.drop_last(),f,g);
        assert(m*f(x)<=m*g(x)) by(nonlinear_arith) requires f(x)<=g(x);}
}
pub proof fn add<X>(rows:Law<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat)
    ensures expectation(rows,|x:X|f(x)+g(x))==expectation(rows,f)+expectation(rows,g), decreases rows.len(),
{
    if rows.len()>0{let (x,m)=rows.last();add(rows.drop_last(),f,g);
        assert(m*(f(x)+g(x))==m*f(x)+m*g(x)) by(nonlinear_arith);}
}
proof fn singleton<X>(x:X,m:nat,f:spec_fn(X)->nat)
    ensures expectation(seq![(x,m)],f)==m*f(x),weight(seq![(x,m)])==m,
{
    let rows=seq![(x,m)];assert(rows.len()==1 && rows.last()==(x,m));assert(rows.drop_last().len()==0);
    reveal_with_fuel(expectation,2);reveal_with_fuel(weight,2);
}
pub open spec fn matched_tree<S,A,V>(k:Kernel<S,A,V>,policy:Scheduler<A,V>,w:nat,n:nat)->spec_fn(S,Seq<V>)->Law<End<S,V>> decreases n {
    if n==0 { |s:S,h:Seq<V>|seq![((s,h),1nat)] }else{
        let rest=matched_tree(k,policy,w,(n-1) as nat);
        |s:S,h:Seq<V>|match policy(h){
            None=>seq![((s,h),power(w,n))],
            Some(a)=>bind(k(s,a),|r:Row<S,V>|if r.0==r.1 {rest(r.0.0,h.push(r.0.1))}else{Seq::empty()}),
        }
    }
}
pub open spec fn ends<S,A,V>(k:Kernel<S,A,V>,policy:Scheduler<A,V>,w:nat,n:nat,s:S,h:Seq<V>)->Law<End<S,V>> {
    matched_tree(k,policy,w,n)(s,h)
}
// Each device follows its own scheduler and private state after a divergence.
pub open spec fn own_tree<S,A,V>(own:Own<S,A,V>,policy:Scheduler<A,V>,w:nat,n:nat)->spec_fn(S,Seq<V>)->Law<End<S,V>> decreases n {
    if n==0 { |s:S,h:Seq<V>|seq![((s,h),1nat)] }else{
        let rest=own_tree(own,policy,w,(n-1) as nat);
        |s:S,h:Seq<V>|match policy(h){
            None=>seq![((s,h),power(w,n))],
            Some(a)=>bind(own(s,a),|x:Outcome<S,V>|rest(x.0,h.push(x.1))),
        }
    }
}
pub open spec fn own_ends<S,A,V>(own:Own<S,A,V>,policy:Scheduler<A,V>,w:nat,n:nat,s:S,h:Seq<V>)->Law<End<S,V>> {
    own_tree(own,policy,w,n)(s,h)
}
proof fn own_value<S,A,V>(own:Own<S,A,V>,policy:Scheduler<A,V>,w:nat,n:nat,s:S,h:Seq<V>,f:spec_fn(End<S,V>)->nat)
    ensures expectation(own_ends(own,policy,w,n,s,h),f)==evaluated(own,policy,|s:S,h:Seq<V>|f((s,h)),w,n)(s,h), decreases n,
{
    let leaf=|s:S,h:Seq<V>|f((s,h));let rows=own_ends(own,policy,w,n,s,h);
    if n==0 || policy(h).is_none(){
        singleton((s,h),power(w,n),f);assert(rows==seq![((s,h),power(w,n))]);
        if n==0{assert(power(w,n)==1);assert(evaluated(own,policy,leaf,w,n)==leaf);assert(1nat*f((s,h))==f((s,h)));}else{
            assert(policy(h)==None::<A>);assert(evaluated(own,policy,leaf,w,n)(s,h)==power(w,n)*leaf(s,h));
        }
        assert(evaluated(own,policy,leaf,w,n)(s,h)==power(w,n)*f((s,h)));
    }
    else{
        let small=(n-1) as nat;let d=own(s,policy(h).unwrap());
        let child=own_tree(own,policy,w,small);let next=|x:Outcome<S,V>|child(x.0,h.push(x.1));
        let a=|x:Outcome<S,V>|expectation(next(x),f);
        let b=|x:Outcome<S,V>|evaluated(own,policy,leaf,w,small)(x.0,h.push(x.1));
        assert forall|x:Outcome<S,V>|#[trigger]a(x)==b(x) by {own_value(own,policy,w,small,x.0,h.push(x.1),f);}
        integrate(d,next,f);finite_oracle::agree(d,a,b);
        assert(rows==bind(d,next)) by {reveal_with_fuel(own_tree,2);}
        assert(evaluated(own,policy,leaf,w,n)(s,h)==expectation(d,b));
    }
}
// Dropped mismatches are omitted from the joint endpoints. Each own arm still runs
// its actual remaining prefix and can make a different scheduling decision thereafter.
pub proof fn bracket<S,A,V>(k:Kernel<S,A,V>,own:Own<S,A,V>,policy:Scheduler<A,V>,w:nat,n:nat,
    s:S,h:Seq<V>,arm:bool,f:spec_fn(End<S,V>)->nat,q:nat)
    requires normalized(k,w),projects(k,own,arm),forall|e:End<S,V>|#[trigger]f(e)<=q,
    ensures ({let val=evaluated(own,policy,|t:S,hist:Seq<V>|f((t,hist)),w,n)(s,h);
        let kept=expectation(ends(k,policy,w,n,s,h),f);let bad=first_difference(k,policy,w,n)(s,h);
        &&& kept<=val && val<=kept+q*bad && val<=power(w,n)*q }), decreases n,
{
    let leaf=|t:S,hist:Seq<V>|f((t,hist));
    if n==0 || policy(h).is_none(){
        let m=power(w,n);let rows=ends(k,policy,w,n,s,h);singleton((s,h),m,f);
        assert(rows==seq![((s,h),m)]);assert(first_difference(k,policy,w,n)(s,h)==0);
        if n==0{assert(m==1);assert(evaluated(own,policy,leaf,w,n)==leaf);assert(1nat*f((s,h))==f((s,h)));}else{
            assert(policy(h)==None::<A>);assert(evaluated(own,policy,leaf,w,n)(s,h)==power(w,n)*leaf(s,h));
        }
        assert(evaluated(own,policy,leaf,w,n)(s,h)==m*f((s,h)));
        assert(m*f((s,h))<=m*q) by(nonlinear_arith) requires f((s,h))<=q;
    }else{
        let a=policy(h).unwrap();let small=(n-1) as nat;let mass=power(w,small);let d=k(s,a);
        let rest=evaluated(own,policy,leaf,w,small);
        let view=|e:Outcome<S,V>|rest(e.0,h.push(e.1));let actual=|r:Row<S,V>|view(column(r,arm));
        let child=matched_tree(k,policy,w,small);let next=|r:Row<S,V>|if r.0==r.1{child(r.0.0,h.push(r.0.1))}else{Seq::empty()};
        let kept=|r:Row<S,V>|expectation(next(r),f);
        let bad=|r:Row<S,V>|if r.0==r.1{first_difference(k,policy,w,small)(r.0.0,h.push(r.0.1))}else{mass};
        assert forall|r:Row<S,V>| #[trigger]actual(r)<=mass*q && kept(r)<=actual(r) && actual(r)<=kept(r)+q*bad(r) by {
            let e=column(r,arm);bracket(k,own,policy,w,small,e.0,h.push(e.1),arm,f,q);
            if r.0==r.1{assert(e==r.0);}else{assert(next(r).len()==0);assert(mass*q==q*mass) by(nonlinear_arith);}
        }
        integrate(d,next,f);below(d,kept,actual);weighted_le(d,actual,kept,|r:Row<S,V>|q*bad(r));scale(d,bad,q);
        ceiling(d,actual,mass*q);assert(weight(d)==w);assert(w*(mass*q)==power(w,n)*q) by(nonlinear_arith) requires power(w,n)==w*mass;
        assert(expectation(own(s,a),view)==expectation(d,|r:Row<S,V>|view(column(r,arm))));
        assert(evaluated(own,policy,leaf,w,n)(s,h)==expectation(d,actual));
        assert(first_difference(k,policy,w,n)(s,h)==expectation(d,bad));
        assert(ends(k,policy,w,n,s,h)==bind(d,next)) by {reveal_with_fuel(matched_tree,2);}
    }
}

pub proof fn mass<S,A,V>(k:Kernel<S,A,V>,policy:Scheduler<A,V>,w:nat,n:nat,s:S,h:Seq<V>)
    requires normalized(k,w), ensures weight(ends(k,policy,w,n,s,h))+first_difference(k,policy,w,n)(s,h)==power(w,n), decreases n,
{
    let rows=ends(k,policy,w,n,s,h);let one=|_:End<S,V>|1nat;finite_oracle::constant(rows,one,1);
    if n==0 || policy(h).is_none(){singleton((s,h),power(w,n),one);assert(rows==seq![((s,h),power(w,n))]);}
    else{
        let small=(n-1) as nat;let m=power(w,small);let d=k(s,policy(h).unwrap());
        let child=matched_tree(k,policy,w,small);let next=|r:Row<S,V>|if r.0==r.1{child(r.0.0,h.push(r.0.1))}else{Seq::empty()};
        let kept=|r:Row<S,V>|expectation(next(r),one);
        let bad=|r:Row<S,V>|if r.0==r.1{first_difference(k,policy,w,small)(r.0.0,h.push(r.0.1))}else{m};
        let all=|r:Row<S,V>|kept(r)+bad(r);
        assert forall|r:Row<S,V>| #[trigger]all(r)==m by {finite_oracle::constant(next(r),one,1);
            if r.0==r.1{mass(k,policy,w,small,r.0.0,h.push(r.0.1));}else{assert(weight(next(r))==0);}}
        integrate(d,next,one);add(d,kept,bad);finite_oracle::constant(d,all,m);assert(weight(d)==w);
        assert(rows==bind(d,next)) by {reveal_with_fuel(matched_tree,2);}
        assert(first_difference(k,policy,w,n)(s,h)==expectation(d,bad));
    }
}

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(A)]
pub struct Prefix<S,V,A>{pub kernel:Kernel<S,A,V>,pub starts:Law<End<S,V>>,pub policy:Scheduler<A,V>,pub width:nat,pub steps:nat,pub handoff:spec_fn(Seq<V>)->bool}
impl<S,V,A> Prefix<S,V,A>{
    pub open spec fn leaves(self)->Law<End<S,V>>{bind(self.starts,|e:End<S,V>|ends(self.kernel,self.policy,self.width,self.steps,e.0,e.1))}
    pub open spec fn bad(self)->nat{expectation(self.starts,|e:End<S,V>|first_difference(self.kernel,self.policy,self.width,self.steps)(e.0,e.1))}
    pub open spec fn total(self)->nat{weight(self.starts)*power(self.width,self.steps)}
    pub open spec fn pass(self,own:Own<S,A,V>,f:spec_fn(End<S,V>)->nat)->nat{
        expectation(self.starts,|e:End<S,V>|evaluated(own,self.policy,|s:S,h:Seq<V>|f((s,h)),self.width,self.steps)(e.0,e.1))
    }
    pub open spec fn actual(self,own:Own<S,A,V>)->Law<End<S,V>>{
        bind(self.starts,|e:End<S,V>|own_ends(own,self.policy,self.width,self.steps,e.0,e.1))
    }
    pub proof fn actual_value(self,own:Own<S,A,V>,f:spec_fn(End<S,V>)->nat)
        ensures expectation(self.actual(own),f)==self.pass(own,f),
    {
        let next=|e:End<S,V>|own_ends(own,self.policy,self.width,self.steps,e.0,e.1);
        let a=|e:End<S,V>|expectation(next(e),f);
        let b=|e:End<S,V>|evaluated(own,self.policy,|s:S,h:Seq<V>|f((s,h)),self.width,self.steps)(e.0,e.1);
        assert forall|e:End<S,V>|#[trigger]a(e)==b(e) by {own_value(own,self.policy,self.width,self.steps,e.0,e.1,f);}
        integrate(self.starts,next,f);finite_oracle::agree(self.starts,a,b);
    }
    pub proof fn actual_weight(self,own:Own<S,A,V>,arm:bool)
        requires normalized(self.kernel,self.width),projects(self.kernel,own,arm),ensures weight(self.actual(own))==self.total(),
    {
        let one=|_:End<S,V>|1nat;let leaf=|s:S,h:Seq<V>|one((s,h));
        self.actual_value(own,one);finite_oracle::constant(self.actual(own),one,1);
        normalized_terminal(self.kernel,own,arm,self.policy,leaf,1,self.width,self.steps);
        let g=|e:End<S,V>|evaluated(own,self.policy,leaf,self.width,self.steps)(e.0,e.1);
        assert forall|e:End<S,V>|#[trigger]g(e)==power(self.width,self.steps) by {};
        finite_oracle::constant(self.starts,g,power(self.width,self.steps));
    }
    pub open spec fn route(self,e:End<S,V>)->Law<End<S,V>>{if (self.handoff)(e.1){seq![(e,1nat)]}else{Seq::empty()}}
    pub open spec fn setup(self)->Law<End<S,V>>{bind(self.leaves(),|e:End<S,V>|self.route(e))}
    pub proof fn routed(self,f:spec_fn(End<S,V>)->nat)
        ensures expectation(self.setup(),f)==expectation(self.leaves(),|e:End<S,V>|if (self.handoff)(e.1){f(e)}else{0nat}),
    {
        let rows=self.leaves();let route=|e:End<S,V>|self.route(e);let inner=|e:End<S,V>|expectation(route(e),f);
        let direct=|e:End<S,V>|if (self.handoff)(e.1){f(e)}else{0nat};
        assert forall|e:End<S,V>|#[trigger]inner(e)==direct(e) by {
            if (self.handoff)(e.1){singleton(e,1,f);assert(route(e)==seq![(e,1nat)]);}}
        integrate(rows,route,f);finite_oracle::agree(rows,inner,direct);
    }
    pub open spec fn stopped(self)->nat{
        expectation(self.leaves(),|e:End<S,V>|if (self.handoff)(e.1){0nat}else{1nat})
    }
    pub proof fn partition(self)
        ensures weight(self.setup())+self.stopped()==weight(self.leaves()),
    {
        let one=|_:End<S,V>|1nat;let yes=|e:End<S,V>|if (self.handoff)(e.1){1nat}else{0nat};
        let no=|e:End<S,V>|if (self.handoff)(e.1){0nat}else{1nat};
        self.routed(one);finite_oracle::constant(self.setup(),one,1);
        assert(yes =~= (|e:End<S,V>|if (self.handoff)(e.1){one(e)}else{0nat}));
        assert(weight(self.setup())==expectation(self.leaves(),yes));
        add(self.leaves(),yes,no);
        finite_oracle::constant(self.leaves(),|e:End<S,V>|yes(e)+no(e),1);
    }
    pub proof fn mixture(self,own:Own<S,A,V>,arm:bool,f:spec_fn(End<S,V>)->nat,q:nat)
        requires normalized(self.kernel,self.width),projects(self.kernel,own,arm),forall|e:End<S,V>|#[trigger]f(e)<=q,
        ensures weight(self.leaves())+self.bad()==self.total(),expectation(self.leaves(),f)<=self.pass(own,f),
            self.pass(own,f)<=expectation(self.leaves(),f)+q*self.bad(),self.pass(own,f)<=self.total()*q,
    {
        let k=self.kernel;let p=self.policy;let w=self.width;let n=self.steps;let starts=self.starts;
        let next=|e:End<S,V>|ends(k,p,w,n,e.0,e.1);let kept=|e:End<S,V>|expectation(next(e),f);
        let actual=|e:End<S,V>|evaluated(own,p,|s:S,h:Seq<V>|f((s,h)),w,n)(e.0,e.1);
        let bad=|e:End<S,V>|first_difference(k,p,w,n)(e.0,e.1);
        assert forall|e:End<S,V>| #[trigger]actual(e)<=power(w,n)*q && kept(e)<=actual(e) && actual(e)<=kept(e)+q*bad(e)
            by {bracket(k,own,p,w,n,e.0,e.1,arm,f,q);}
        integrate(starts,next,f);below(starts,kept,actual);weighted_le(starts,actual,kept,|e:End<S,V>|q*bad(e));scale(starts,bad,q);
        ceiling(starts,actual,power(w,n)*q);assert(weight(starts)*(power(w,n)*q)==self.total()*q) by(nonlinear_arith) requires self.total()==weight(starts)*power(w,n);
        let one=|_:End<S,V>|1nat;let good=|e:End<S,V>|expectation(next(e),one);let both=|e:End<S,V>|good(e)+bad(e);
        assert forall|e:End<S,V>|#[trigger]both(e)==power(w,n) by {mass(k,p,w,n,e.0,e.1);finite_oracle::constant(next(e),one,1);}
        integrate(starts,next,one);finite_oracle::constant(self.leaves(),one,1);add(starts,good,bad);finite_oracle::constant(starts,both,power(w,n));
    }
}
} }
