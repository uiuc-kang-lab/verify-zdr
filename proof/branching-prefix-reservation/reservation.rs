// Included as a child of the pinned application_prefix module to reuse its finite partition lemmas.
use super::*;
use crate::finite_oracle;
use crate::stopped_public_observer::{Item,Cut,Rule,cut};
use vstd::prelude::*;
verus! {

pub open spec fn support<E>(xs:Law<Word<E>>,h:Word<E>)->Seq<Edge<E>> decreases xs.len() {
    if xs.len()==0 {Seq::empty()} else {
        let before=support(xs.drop_last(),h);
        let (x,w)=xs.last();let e=next(h,x);
        if w>0 && h.is_prefix_of(x) && !before.contains(e) {before.push(e)} else {before}
    }
}
proof fn includes<E>(xs:Law<Word<E>>,h:Word<E>)
    ensures support(xs,h).no_duplicates(),
        forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 && h.is_prefix_of(xs[i].0)
            ==> support(xs,h).contains(next(h,xs[i].0)),
    decreases xs.len(),
{
    if xs.len()>0 {
        let p=xs.drop_last();let (x,w)=xs.last();let before=support(p,h);let e=next(h,x);includes(p,h);
        if w>0 && h.is_prefix_of(x) && !before.contains(e) {
            assert(before.push(e).no_duplicates()) by {
                let z=before.push(e);
                assert forall|i:int,j:int|0<=i<z.len() && 0<=j<z.len() && i!=j implies #[trigger]z[i]!=#[trigger]z[j] by{
                    if i<before.len() {assert(z[i]==before[i]);} if j<before.len(){assert(z[j]==before[j]);}
                }
            }
        }
        assert forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 && h.is_prefix_of(xs[i].0)
                implies support(xs,h).contains(next(h,xs[i].0)) by {
            if i<p.len(){assert(xs[i]==p[i]);let q=next(h,p[i].0);
                assert(before.contains(q));let j=before.index_of(q);assert(before.len()<=support(xs,h).len());assert(support(xs,h)[j]==before[j]);}
            else {assert(xs[i]==xs.last());
                if !before.contains(e){assert(support(xs,h)==before.push(e));assert(support(xs,h)[before.len() as int]==e);}
            }
        }
    }
}
proof fn positive_mass<E>(xs:Law<Word<E>>,h:Word<E>,a:spec_fn(Word<E>)->bool,b:spec_fn(Word<E>)->bool)
    requires forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 && h.is_prefix_of(xs[i].0) ==> a(xs[i].0)==b(xs[i].0),
    ensures mass(xs,h,a)==mass(xs,h,b),decreases xs.len(),
{
    if xs.len()>0 {let p=xs.drop_last();let (x,w)=xs.last();assert(xs[xs.len()-1]==xs.last());
        assert forall|i:int|0<=i<p.len() && (#[trigger]p[i]).1>0 && h.is_prefix_of(p[i].0) implies a(p[i].0)==b(p[i].0) by{assert(p[i]==xs[i]);}
        positive_mass(p,h,a,b);if w>0 && h.is_prefix_of(x){assert(a(x)==b(x));}
    }
}
pub proof fn partition_support<E>(xs:Law<Word<E>>,h:Word<E>,f:spec_fn(Word<E>)->bool)
    ensures sum(support(xs,h),|e:Edge<E>|cell(xs,h,e,f))==mass(xs,h,f),support(xs,h).no_duplicates(),
{
    includes(xs,h);let ks=support(xs,h);disjoint(xs,h,ks,f);
    positive_mass(xs,h,|x:Word<E>|ks.contains(next(h,x)) && f(x),f);
}
pub open spec fn scale<T>(xs:Law<T>,factor:nat)->Law<T> decreases xs.len(){
    if xs.len()==0 {Seq::empty()} else {let (x,w)=xs.last();scale(xs.drop_last(),factor).push((x,w*factor))}
}
pub proof fn scaled<T>(xs:Law<T>,factor:nat,v:spec_fn(T)->nat)
    ensures weight(scale(xs,factor))==factor*weight(xs),
        expectation(scale(xs,factor),v)==factor*expectation(xs,v),decreases xs.len(),
{
    if xs.len()>0 {let p=xs.drop_last();let (x,w)=xs.last();let out=scale(xs,factor);
        assert(out.drop_last() =~= scale(p,factor));assert(out.last()==(x,w*factor));scaled(p,factor,v);
        assert(factor*weight(xs)==factor*weight(p)+w*factor) by(nonlinear_arith) requires weight(xs)==weight(p)+w;
        assert(factor*expectation(xs,v)==factor*expectation(p,v)+(w*factor)*v(x))
              by(nonlinear_arith) requires expectation(xs,v)==expectation(p,v)+w*v(x);
    }else{assert(factor*0nat==0) by(nonlinear_arith);}
}
proof fn scaled_mass<E>(xs:Law<Word<E>>,h:Word<E>,factor:nat,f:spec_fn(Word<E>)->bool)
    ensures mass(scale(xs,factor),h,f)==factor*mass(xs,h,f),
{
    let pred=|x:Word<E>|h.is_prefix_of(x) && f(x);let indicator=|x:Word<E>|if pred(x){1nat}else{0nat};
    scaled(xs,factor,indicator);
    assert(yes(xs,pred)==expectation(xs,indicator));assert(yes(scale(xs,factor),pred)==expectation(scale(xs,factor),indicator));
}
proof fn scaled_cell<E>(xs:Law<Word<E>>,h:Word<E>,e:Edge<E>,factor:nat)
    ensures cell(scale(xs,factor),h,e,any())==factor*cell(xs,h,e,any()),
{scaled_mass(xs,h,factor,|x:Word<E>|next(h,x)==e && any::<E>()(x));}
pub(super) proof fn sum_multiple<T>(ks:Seq<T>,f:spec_fn(T)->nat,b:nat)
    ensures sum(ks,|x:T|b*f(x))==b*sum(ks,f),decreases ks.len(),
{
    if ks.len()>0 {let p=ks.drop_last();sum_multiple(p,f,b);
        assert(b*sum(ks,f)==b*sum(p,f)+b*f(ks.last())) by(nonlinear_arith) requires sum(ks,f)==sum(p,f)+f(ks.last());
    }else{assert(b*0nat==0) by(nonlinear_arith);}
}
pub open spec fn shared_next<K,E>(l:Law<Word<E>>,r:Law<Word<E>>,s:K,rule:Rule<K,E>,h:Word<E>,n:nat)->bool
    decreases n,
{
    if n==0 || whole(l,h)==0 || cut(s,rule,h).done() {true}
    else {
        let ks=support(l,h);
        forall|i:int|0<=i<ks.len() ==> {let e=#[trigger]ks[i];
            &&& cell(l,h,e,any())*whole(r,h)==cell(r,h,e,any())*whole(l,h)
            &&& match e{None=>true,Some(t)=>shared_next(l,r,s,rule,h.push(t),(n-1) as nat)}
        }
    }
}
// One ticket multiplier for the whole subtree. It does not depend on depth.
pub open spec fn allocation<E>(xs:Law<Word<E>>,b:nat)->Tree<E>{
    Tree{children:|h:Word<E>|support(xs,h), reserve:|h:Word<E>,e:Edge<E>|b*cell(xs,h,e,any())}
}
pub open spec fn enough<E>(xs:Law<Word<E>>,h:Word<E>,n:nat)->bool{
    forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 && h.is_prefix_of(xs[i].0) ==> xs[i].0.len()<h.len()+n
}
proof fn exhausted<E>(xs:Law<Word<E>>,h:Word<E>)
    requires enough(xs,h,0),ensures whole(xs,h)==0,
{
    let no=|_:Word<E>|false;positive_mass(xs,h,any(),no);
    let pred=|x:Word<E>|h.is_prefix_of(x) && no(x);let v=|x:Word<E>|if pred(x){1nat}else{0nat};
    finite_oracle::constant(xs,v,0);assert(yes(xs,pred)==expectation(xs,v));
}
proof fn capacity(b:nat,factor:nat,l:nat,r:nat,lc:nat,rc:nat)
    requires l>0,b*l<=factor*r,lc*r==rc*l,
    ensures b*lc<=factor*rc,(b*lc)*(factor*r)==(b*l)*(factor*rc),
{
    assert((b*l)*lc <=(factor*r)*lc) by(nonlinear_arith) requires b*l<=factor*r;
    assert((b*lc)*l<=(factor*rc)*l) by(nonlinear_arith) requires (b*l)*lc<=(factor*r)*lc, lc*r==rc*l;
    assert(b*lc<=factor*rc) by(nonlinear_arith) requires (b*lc)*l<=(factor*rc)*l,l>0;
    assert((b*lc)*(factor*r)==(b*l)*(factor*rc)) by(nonlinear_arith) requires lc*r==rc*l;
}
proof fn zero_credit<E>(xs:Law<Word<E>>,h:Word<E>,b:nat,f:spec_fn(Word<E>)->bool)
    requires b*whole(xs,h)==0,ensures b*mass(xs,h,f)==0,
{
    smaller(xs,h,f,any());assert(b*mass(xs,h,f)==0) by(nonlinear_arith) requires mass(xs,h,f)<=whole(xs,h),b*whole(xs,h)==0;
}
proof fn cut_here<K,E>(xs:Law<Word<E>>,s:K,rule:Rule<K,E>,h:Word<E>,test:TestCut<E>)
    requires cut(s,rule,h).done(),
    ensures left_vote(xs,s,rule,h,test)==if test(cut(s,rule,h)){whole(xs,h)}else{0nat},
{
    let pred=|x:Word<E>|test(cut(s,rule,x));let target=|_:Word<E>|test(cut(s,rule,h));
    assert forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 && h.is_prefix_of(xs[i].0) implies pred(xs[i].0)==target(xs[i].0) by {
        let x=xs[i].0;assert(x.take(h.len() as int) =~=h);stopped_public_observer::prefix(s,rule,x,h.len() as int);
    }
    positive_mass(xs,h,pred,target);
    if target(h){assert(target =~= any());} else{
        let pass=|x:Word<E>|h.is_prefix_of(x)&&target(x);let vote=|x:Word<E>|if pass(x){1nat}else{0nat};
        finite_oracle::constant(xs,vote,0);assert(yes(xs,pass)==expectation(xs,vote));
    }
}
proof fn no_item<K,E>(xs:Law<Word<E>>,s:K,rule:Rule<K,E>,h:Word<E>,test:TestCut<E>)
    ensures cell(xs,h,None,|x:Word<E>|test(cut(s,rule,x)))==if test(cut(s,rule,h)){cell(xs,h,None,any())}else{0nat},
{
    let obs=|x:Word<E>|test(cut(s,rule,x));let a=|x:Word<E>|next(h,x)==None && obs(x);
    let prev=|x:Word<E>|next(h,x)==None && any::<E>()(x);let b=|x:Word<E>|prev(x) && test(cut(s,rule,h));
    assert forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 && h.is_prefix_of(xs[i].0) implies a(xs[i].0)==b(xs[i].0) by{
        let x=xs[i].0;if next(h,x)==None{assert(x =~=h);}
    }
    positive_mass(xs,h,a,b);
    if test(cut(s,rule,h)){assert(b =~= prev);}else{
        let pass=|x:Word<E>|h.is_prefix_of(x) && b(x);let v=|x:Word<E>|if pass(x){1nat}else{0nat};
        finite_oracle::constant(xs,v,0);assert(yes(xs,pass)==expectation(xs,v));
    }
}
pub proof fn branching<K,E>(l:Law<Word<E>>,r:Law<Word<E>>,h:Word<E>,s:K,rule:Rule<K,E>,
                             b:nat,factor:nat,n:nat,test:TestCut<E>)
    requires factor>0,b<=factor,b*whole(l,h)<=factor*whole(r,h),enough(l,h,n),shared_next(l,r,s,rule,h,n),
    ensures ({let t=allocation(l,b);let m=b*whole(l,h);
        &&& valid(t,scale(l,factor),scale(r,factor),s,rule,h,m,n)
        &&& credited(t,s,rule,h,m,n,test)==b*left_vote(l,s,rule,h,test)}),
    decreases n,
{
    let t=allocation(l,b);let ll=scale(l,factor);let rr=scale(r,factor);let total=whole(l,h);let m=b*total;
    let obs=|x:Word<E>|test(cut(s,rule,x));
    scaled_mass(l,h,factor,any());scaled_mass(r,h,factor,any());
    assert(m<=factor*total) by(nonlinear_arith) requires b<=factor,m==b*total;
    assert(whole(ll,h)==factor*total && whole(rr,h)==factor*whole(r,h));
    assert(left_vote(l,s,rule,h,test)==mass(l,h,obs));
    if m==0 {zero_credit(l,h,b,obs);
        assert(valid(t,ll,rr,s,rule,h,m,n));
        assert(credited(t,s,rule,h,m,n,test)==b*left_vote(l,s,rule,h,test));
    }
    else if cut(s,rule,h).done(){cut_here(l,s,rule,h,test);
        assert(valid(t,ll,rr,s,rule,h,m,n));
        if test(cut(s,rule,h)){assert(left_vote(l,s,rule,h,test)==total);}else{assert(left_vote(l,s,rule,h,test)==0);}
        assert(credited(t,s,rule,h,m,n,test)==b*left_vote(l,s,rule,h,test));
    }
    else {
        if n==0{exhausted(l,h);}
        assert(n>0 && total>0);let k=(n-1) as nat;let ks=support(l,h);
        let amount=|e:Edge<E>|(t.reserve)(h,e);let pay=parts(t,s,rule,h,k,test);
        let base=|e:Edge<E>|cell(l,h,e,any());let vote=|e:Edge<E>|cell(l,h,e,obs);
        partition_support(l,h,any());partition_support(l,h,obs);sum_multiple(ks,base,b);sum_multiple(ks,vote,b);
        assert(amount =~= (|e:Edge<E>|b*base(e)));
        assert forall|i:int|0<=i<ks.len() implies {
            let e=#[trigger]ks[i];let q=amount(e);
            &&& fits(q,m,whole(ll,h),cell(ll,h,e,any())) && fits(q,m,whole(rr,h),cell(rr,h,e,any()))
            &&& match e{Some(a)=>valid(t,ll,rr,s,rule,h.push(a),q,k),None=>true}
            &&& pay(e)==b*vote(e)
        } by {
            let e=ks[i];let lc=base(e);let rc=cell(r,h,e,any());let q=b*lc;
            scaled_cell(l,h,e,factor);scaled_cell(r,h,e,factor);
            capacity(b,factor,total,whole(r,h),lc,rc);
            assert(q*(factor*total)==m*(factor*lc)) by(nonlinear_arith) requires q==b*lc,m==b*total;
            assert(q==amount(e));
            assert(fits(q,m,whole(ll,h),cell(ll,h,e,any())));
            assert(fits(q,m,whole(rr,h),cell(rr,h,e,any())));
            if let Some(a)=e {
                child_mass(l,h,a,any());child_mass(r,h,a,any());child_mass(l,h,a,obs);
                assert(enough(l,h.push(a),k)) by {
                    assert forall|j:int|0<=j<l.len() && (#[trigger]l[j]).1>0 && h.push(a).is_prefix_of(l[j].0)
                        implies l[j].0.len()<h.push(a).len()+k by {prefix_child(h,l[j].0,a);}
                }
                branching(l,r,h.push(a),s,rule,b,factor,k,test);
                assert(left_vote(l,s,rule,h.push(a),test)==mass(l,h.push(a),obs));
                assert(pay(e)==credited(t,s,rule,h.push(a),q,k,test));
                assert(pay(e)==b*vote(e));
                assert(valid(t,ll,rr,s,rule,h.push(a),q,k));
            }else{no_item(l,s,rule,h,test); if test(cut(s,rule,h)){assert(q==b*vote(e));}else{assert(vote(e)==0);}assert(pay(e)==b*vote(e));}
        }
        let expect=|e:Edge<E>|b*vote(e);
        ordered(ks,pay,expect);ordered(ks,expect,pay);
        assert(sum(ks,pay)==b*mass(l,h,obs));
        assert(credited(t,s,rule,h,m,n,test)==sum(ks,pay));
        assert(credited(t,s,rule,h,m,n,test)==b*left_vote(l,s,rule,h,test));
        assert(valid(t,ll,rr,s,rule,h,m,n));
    }
}
pub proof fn attachment<K,E>(l:Law<Word<E>>,r:Law<Word<E>>,h:Word<E>,s:K,rule:Rule<K,E>,
                             tickets:nat,factor:nat,b:nat,n:nat,test:TestCut<E>)
    requires factor>0,tickets<=whole(l,h),tickets<=whole(r,h),factor*tickets==b*whole(l,h),
        b<=factor,enough(l,h,n),shared_next(l,r,s,rule,h,n),
    ensures ({let tree=allocation(l,b);let m=factor*tickets;
        &&& valid(tree,scale(l,factor),scale(r,factor),s,rule,h,m,n)
        &&& credited(tree,s,rule,h,m,n,test)==b*left_vote(l,s,rule,h,test)
        &&& credited(tree,s,rule,h,m,n,|_:Cut<E>|true)==m}),
{
    assert(factor*tickets<=factor*whole(r,h)) by(nonlinear_arith) requires tickets<=whole(r,h);
    branching(l,r,h,s,rule,b,factor,n,test);branching(l,r,h,s,rule,b,factor,n,|_:Cut<E>|true);
    let yes=|x:Word<E>|(|_:Cut<E>|true)(cut(s,rule,x)); assert(yes =~= any());
    assert(left_vote(l,s,rule,h,|_:Cut<E>|true)==mass(l,h,yes));
}
pub proof fn refine<K,E>(l:Law<Word<E>>,r:Law<Word<E>>,h:Word<E>,s:K,rule:Rule<K,E>,m:nat,n:nat,test:TestCut<E>)
    requires whole(l,h)>0,m<=whole(l,h),m<=whole(r,h),enough(l,h,n),shared_next(l,r,s,rule,h,n),
    ensures ({let f=whole(l,h);let tree=allocation(l,m);
        &&& valid(tree,scale(l,f),scale(r,f),s,rule,h,f*m,n)
        &&& credited(tree,s,rule,h,f*m,n,test)==m*left_vote(l,s,rule,h,test)
        &&& credited(tree,s,rule,h,f*m,n,|_:Cut<E>|true)==f*m}),
{assert(whole(l,h)*m==m*whole(l,h)) by(nonlinear_arith);attachment(l,r,h,s,rule,m,whole(l,h),m,n,test);}
// Independent x/y ticket units preserve the entire one-step conditional comparison.
pub proof fn shape_scaled<E>(xs:Law<Word<E>>,h:Word<E>,n:nat,factor:nat)
    requires factor>0,
    ensures support(scale(xs,factor),h)==support(xs,h),enough(xs,h,n) ==> enough(scale(xs,factor),h,n),
        scale(xs,factor).len()==xs.len(),
        forall|i:int|0<=i<xs.len() ==> #[trigger]scale(xs,factor)[i]==(xs[i].0,xs[i].1*factor),
    decreases xs.len(),
{
    if xs.len()>0 {
        let p=xs.drop_last();let (x,w)=xs.last();let out=scale(xs,factor);shape_scaled(p,h,n,factor);
        assert(out.drop_last() =~= scale(p,factor));assert(out.last()==(x,w*factor));assert(out.len()==xs.len());
        assert((w*factor>0)==(w>0)) by(nonlinear_arith) requires factor>0;
        assert forall|i:int|0<=i<xs.len() implies #[trigger]out[i]==(xs[i].0,xs[i].1*factor) by {
            if i<p.len(){assert(p[i]==xs[i] && out[i]==scale(p,factor)[i]);}
            else{assert(xs[i]==xs.last() && out[i]==out.last());}
        }
        assert forall|i:int|0<=i<xs.len() implies ((#[trigger]out[i]).1>0)==(xs[i].1>0) by {
            assert((xs[i].1*factor>0)==(xs[i].1>0)) by(nonlinear_arith) requires factor>0;
        }
        if enough(xs,h,n) {
            assert forall|i:int|0<=i<out.len() && (#[trigger]out[i]).1>0 && h.is_prefix_of(out[i].0)
               implies out[i].0.len()<h.len()+n by {assert(out[i]==(xs[i].0,xs[i].1*factor));assert(xs[i].1>0);}
        }

    }
}
pub proof fn same_rates_after_scaling<K,E>(l:Law<Word<E>>,r:Law<Word<E>>,s:K,rule:Rule<K,E>,
                                           h:Word<E>,n:nat,a:nat,b:nat)
    requires a>0,b>0,shared_next(l,r,s,rule,h,n),
    ensures shared_next(scale(l,a),scale(r,b),s,rule,h,n),decreases n,
{
    let ll=scale(l,a);let rr=scale(r,b);let ks=support(l,h);
    shape_scaled(l,h,n,a);scaled_mass(l,h,a,any());scaled_mass(r,h,b,any());
    assert(whole(ll,h)==a*whole(l,h) && whole(rr,h)==b*whole(r,h));
    if n>0 && whole(ll,h)>0 && !cut(s,rule,h).done(){
        assert forall|i:int|0<=i<ks.len() implies {
            let e=#[trigger]ks[i];
            &&& cell(ll,h,e,any())*whole(rr,h)==cell(rr,h,e,any())*whole(ll,h)
            &&& match e{None=>true,Some(t)=>shared_next(ll,rr,s,rule,h.push(t),(n-1) as nat)}
        } by {
            let e=ks[i];let lc=cell(l,h,e,any());let rc=cell(r,h,e,any());
            scaled_cell(l,h,e,a);scaled_cell(r,h,e,b);
            assert((a*lc)*(b*whole(r,h))==(b*rc)*(a*whole(l,h))) by(nonlinear_arith)
                requires lc*whole(r,h)==rc*whole(l,h);
            if let Some(t)=e{same_rates_after_scaling(l,r,s,rule,h.push(t),(n-1) as nat,a,b);}
        }
    }
}

}
