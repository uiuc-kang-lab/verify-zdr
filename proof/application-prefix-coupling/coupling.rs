pub mod application_prefix {
use super::*;
use stopped_public_observer::{Item,Cut,Rule,cut};
use stopped_public_law::{bounds,yes};
verus! {

pub type Word<E> = Seq<Item<E>>;
pub type Edge<E> = Option<Item<E>>; // None denotes exhaustion, with no new terminal observation.
pub type TestCut<E> = spec_fn(Cut<E>)->bool;
#[verifier::reject_recursive_types(E)]
pub struct Tree<E> {
    pub children:spec_fn(Word<E>)->Seq<Edge<E>>,
    pub reserve:spec_fn(Word<E>,Edge<E>)->nat,
}
pub open spec fn sum<T>(xs:Seq<T>,f:spec_fn(T)->nat)->nat decreases xs.len() {
    if xs.len()==0 {0} else {sum(xs.drop_last(),f)+f(xs.last())}
}
proof fn add<T>(xs:Seq<T>,f:spec_fn(T)->nat,g:spec_fn(T)->nat)
    ensures sum(xs,|x:T| f(x)+g(x))==sum(xs,f)+sum(xs,g), decreases xs.len(),
{if xs.len()>0 {add(xs.drop_last(),f,g);}}
proof fn ordered<T>(xs:Seq<T>,f:spec_fn(T)->nat,g:spec_fn(T)->nat)
    requires forall|i:int| 0<=i<xs.len() ==> #[trigger]f(xs[i])<=g(xs[i]),
    ensures sum(xs,f)<=sum(xs,g), decreases xs.len(),
{
    if xs.len()>0 {let p=xs.drop_last();
        assert forall|i:int|0<=i<p.len() implies #[trigger]f(p[i])<=g(p[i]) by {assert(p[i]==xs[i]);}
        assert(xs.last()==xs[xs.len()-1]);ordered(p,f,g);
    }
}
pub open spec fn next<E>(h:Word<E>,x:Word<E>)->Edge<E>{
    if h.len()<x.len(){Some(x[h.len() as int])}else{None}
}
pub open spec fn mass<E>(xs:Law<Word<E>>,h:Word<E>,event:spec_fn(Word<E>)->bool)->nat {
    yes(xs,|x:Word<E>|h.is_prefix_of(x) && event(x))
}
pub open spec fn cell<E>(xs:Law<Word<E>>,h:Word<E>,tag:Edge<E>,event:spec_fn(Word<E>)->bool)->nat {
    mass(xs,h,|x:Word<E>|next(h,x)==tag && event(x))
}
proof fn prefix_child<E>(h:Word<E>,x:Word<E>,t:Item<E>)
    ensures h.push(t).is_prefix_of(x)==(h.is_prefix_of(x) && next(h,x)==Some(t)),
{
    if h.push(t).is_prefix_of(x) {
        assert(x[h.len() as int]==h.push(t)[h.len() as int]);
        assert forall|i:int|0<=i<h.len() implies #[trigger]h[i]==x[i] by {assert(h[i]==h.push(t)[i]);}
    }
    if h.is_prefix_of(x) && next(h,x)==Some(t) {
        assert forall|i:int| 0<=i<h.push(t).len() implies #[trigger]h.push(t)[i]==x[i] by {}
    }
}
proof fn child_mass<E>(xs:Law<Word<E>>,h:Word<E>,t:Item<E>,f:spec_fn(Word<E>)->bool)
    ensures mass(xs,h.push(t),f)==cell(xs,h,Some(t),f),
{
    let g=|x:Word<E>|next(h,x)==Some(t) && f(x);
    assert(cell(xs,h,Some(t),f)==mass(xs,h,g));
    assert(mass(xs,h,g)==yes(xs,|x:Word<E>| h.is_prefix_of(x) && g(x)));
    assert(mass(xs,h.push(t),f)==yes(xs,|x:Word<E>| h.push(t).is_prefix_of(x) && f(x)));
    assert((|x:Word<E>| h.push(t).is_prefix_of(x) && f(x)) =~=
           (|x:Word<E>| h.is_prefix_of(x) && g(x))) by {
        assert forall|x:Word<E>| h.push(t).is_prefix_of(x)==(h.is_prefix_of(x) && next(h,x)==Some(t))
            by {prefix_child(h,x,t);}
    }
}
proof fn disjoint<E>(xs:Law<Word<E>>,h:Word<E>,ks:Seq<Edge<E>>,f:spec_fn(Word<E>)->bool)
    requires ks.no_duplicates(),
    ensures sum(ks,|t:Edge<E>|cell(xs,h,t,f))
        ==mass(xs,h,|x:Word<E>|ks.contains(next(h,x)) && f(x)),
    decreases ks.len(),
{
    if ks.len()>0 {
        let p=ks.drop_last();let tag=ks.last();
        disjoint(xs,h,p,f);
        assert(!p.contains(tag)) by {if p.contains(tag){let i=p.index_of(tag);
            assert(p[i]==ks[i] && ks.last()==ks[ks.len()-1]);}}
        assert forall|t:Edge<E>|ks.contains(t)==(p.contains(t) || tag==t) by {
            if ks.contains(t){let i=ks.index_of(t); if i<p.len(){assert(p[i]==ks[i]);}}
            if p.contains(t){let i=p.index_of(t);assert(p[i]==ks[i]);}
            assert(tag==ks[ks.len()-1]);
        }
        let kf=|x:Word<E>|ks.contains(next(h,x)) && f(x);
        let pf=|x:Word<E>|p.contains(next(h,x)) && f(x);
        let tf=|x:Word<E>|next(h,x)==tag && f(x);
        assert(sum(ks,|t:Edge<E>|cell(xs,h,t,f))==sum(p,|t:Edge<E>|cell(xs,h,t,f))+cell(xs,h,tag,f));
        assert(cell(xs,h,tag,f)==mass(xs,h,tf));
        partition(xs,h,|x:Word<E>|p.contains(next(h,x)) && f(x),|x:Word<E>|next(h,x)==tag && f(x),
                  |x:Word<E>|ks.contains(next(h,x)) && f(x));
    }else{
        let mask=|x:Word<E>|ks.contains(next(h,x)) && f(x);
        let v=|x:Word<E>|h.is_prefix_of(x) && mask(x);
        assert(mass(xs,h,mask)==yes(xs,v));
        assert(yes(xs,v)==expectation(xs,|x:Word<E>|if v(x){1nat}else{0nat}));
        finite_oracle::constant(xs,|x:Word<E>|if v(x){1nat}else{0nat},0);
    }
}
proof fn partition<E>(xs:Law<Word<E>>,h:Word<E>,a:spec_fn(Word<E>)->bool,b:spec_fn(Word<E>)->bool,c:spec_fn(Word<E>)->bool)
    requires forall|x:Word<E>| #[trigger]c(x)==(a(x)||b(x)) && !(a(x)&&b(x)),
    ensures mass(xs,h,c)==mass(xs,h,a)+mass(xs,h,b), decreases xs.len(),
{if xs.len()>0{partition(xs.drop_last(),h,a,b,c);assert(c(xs.last().0)==(a(xs.last().0)||b(xs.last().0)));}}
proof fn smaller<E>(xs:Law<Word<E>>,h:Word<E>,a:spec_fn(Word<E>)->bool,b:spec_fn(Word<E>)->bool)
    requires forall|x:Word<E>| h.is_prefix_of(x) && #[trigger]a(x) ==> b(x),
    ensures mass(xs,h,a)<=mass(xs,h,b), decreases xs.len(),
{if xs.len()>0{smaller(xs.drop_last(),h,a,b);}}
pub open spec fn any<E>()->spec_fn(Word<E>)->bool {|_:Word<E>|true}
pub open spec fn whole<E>(xs:Law<Word<E>>,h:Word<E>)->nat {mass(xs,h,any())}

// The certificate pays in common whole-experiment tickets. Its flow may leave some of
// the possible agreement unused. Cross multiplication handles unequal prefix masses.
pub open spec fn fits(q:nat,m:nat,n:nat,child:nat)->bool {q*n<=m*child}
proof fn child_cap(q:nat,m:nat,n:nat,c:nat)
    requires m>0,m<=n,fits(q,m,n,c), ensures q<=c,
{assert(q<=c) by(nonlinear_arith) requires q*n<=m*c,m<=n,m>0;}
pub open spec fn valid<K,E>(tree:Tree<E>,l:Law<Word<E>>,r:Law<Word<E>>,s:K,rule:Rule<K,E>,h:Word<E>,m:nat,n:nat)->bool
    decreases n,
{
    if m==0 {true} else {
        &&& m<=whole(l,h) && m<=whole(r,h)
        &&& (n>0 && !cut(s,rule,h).done()) ==> {
            let ks=(tree.children)(h);let alloc=|e:Edge<E>|(tree.reserve)(h,e);
            &&& ks.no_duplicates() && sum(ks,alloc)<=m
            &&& forall|i:int|0<=i<ks.len() ==> {
                let e=#[trigger]ks[i];let q=alloc(e);
                &&& fits(q,m,whole(l,h),cell(l,h,e,any()))
                &&& fits(q,m,whole(r,h),cell(r,h,e,any()))
                &&& match e{Some(t)=>valid(tree,l,r,s,rule,h.push(t),q,(n-1) as nat),None=>true}
            }
        }
    }
}

pub open spec fn credited<K,E>(tree:Tree<E>,s:K,rule:Rule<K,E>,h:Word<E>,m:nat,n:nat,f:TestCut<E>)->nat
    decreases n,0nat,
{
    let c=cut(s,rule,h);
    if m==0 {0} else if c.done() {if f(c){m}else{0}}
    else if n==0 {0} else {
        sum((tree.children)(h),parts(tree,s,rule,h,(n-1) as nat,f))
    }
}
pub open spec fn parts<K,E>(tree:Tree<E>,s:K,rule:Rule<K,E>,h:Word<E>,k:nat,f:TestCut<E>)->spec_fn(Edge<E>)->nat
    decreases k,1nat,
{
    |e:Edge<E>|{let q=(tree.reserve)(h,e);
        match e {Some(t)=>credited(tree,s,rule,h.push(t),q,k,f),None=>if f(cut(s,rule,h)){q}else{0}}}
}
pub open spec fn left_vote<K,E>(xs:Law<Word<E>>,s:K,rule:Rule<K,E>,h:Word<E>,f:TestCut<E>)->nat{
    mass(xs,h,|x:Word<E>|f(cut(s,rule,x)))
}
proof fn exhausted_mass<K,E>(xs:Law<Word<E>>,s:K,r:Rule<K,E>,h:Word<E>,f:TestCut<E>)
    requires f(cut(s,r,h)),
    ensures cell(xs,h,None,any())<=cell(xs,h,None,|x:Word<E>|f(cut(s,r,x))),
{
    let a=|x:Word<E>|next(h,x)==None && any::<E>()(x);
    let b=|x:Word<E>|next(h,x)==None && f(cut(s,r,x));
    assert forall|x:Word<E>|h.is_prefix_of(x) && #[trigger]a(x) implies b(x) by {assert(h =~= x);}
    smaller(xs,h,a,b);
    let obs=|x:Word<E>|f(cut(s,r,x));
    assert(b =~= (|x:Word<E>|next(h,x)==None && obs(x)));
    assert(cell(xs,h,None,obs)==mass(xs,h,|x:Word<E>|next(h,x)==None && obs(x)));
    assert(cell(xs,h,None,any())==mass(xs,h,a));
}
pub proof fn common<K,E>(tree:Tree<E>,l:Law<Word<E>>,r:Law<Word<E>>,s:K,rule:Rule<K,E>,h:Word<E>,m:nat,n:nat,f:TestCut<E>,left:bool)
    requires valid(tree,l,r,s,rule,h,m,n),
    ensures credited(tree,s,rule,h,m,n,f)<=left_vote(if left {l}else{r},s,rule,h,f),
    decreases n,
{
    let xs=if left {l}else{r};let c=cut(s,rule,h);let obs=|x:Word<E>|f(cut(s,rule,x));
    if m>0 && c.done() && f(c) {
        assert forall|x:Word<E>|h.is_prefix_of(x) && #[trigger]any::<E>()(x) implies obs(x) by {
            assert(x.take(h.len() as int) =~= h);stopped_public_observer::prefix(s,rule,x,h.len() as int);
        }
        smaller(xs,h,any(),obs);
        assert(whole(xs,h)==mass(xs,h,any()));
    }else if m>0 && !c.done() && n>0 {
        let ks=(tree.children)(h);let k=(n-1) as nat;
        let pay=parts(tree,s,rule,h,k,f);
        let cap=|e:Edge<E>|cell(xs,h,e,obs);
        assert forall|i:int|0<=i<ks.len() implies #[trigger]pay(ks[i])<=cap(ks[i]) by {
            let e=ks[i];let q=(tree.reserve)(h,e);
            if let Some(t)=e {
                common(tree,l,r,s,rule,h.push(t),q,k,f,left);child_mass(xs,h,t,obs);
            }else if f(c){
                child_cap(q,m,whole(xs,h),cell(xs,h,e,any()));exhausted_mass(xs,s,rule,h,f);
            }
        }
        assert(credited(tree,s,rule,h,m,n,f)==sum(ks,pay));
        ordered(ks,pay,cap);disjoint(xs,h,ks,obs);
        smaller(xs,h,|x:Word<E>|ks.contains(next(h,x)) && obs(x),obs);
    }
}
pub proof fn split_test<K,E>(tree:Tree<E>,s:K,rule:Rule<K,E>,h:Word<E>,m:nat,n:nat,f:TestCut<E>)
    ensures credited(tree,s,rule,h,m,n,f)+credited(tree,s,rule,h,m,n,|c:Cut<E>|!f(c))
        ==credited(tree,s,rule,h,m,n,|_:Cut<E>|true), decreases n,
{
    let c=cut(s,rule,h);
    if m>0 && n>0 && !c.done(){
        let k=(n-1) as nat;let ks=(tree.children)(h);
        let a=parts(tree,s,rule,h,k,f);
        let b=parts(tree,s,rule,h,k,|c:Cut<E>|!f(c));
        let all=parts(tree,s,rule,h,k,|_:Cut<E>|true);
        assert((|e:Edge<E>|a(e)+b(e)) =~= all) by {
            assert forall|e:Edge<E>|a(e)+b(e)==#[trigger]all(e) by {
                if let Some(t)=e{split_test(tree,s,rule,h.push(t),(tree.reserve)(h,e),k,f);}
            }
        }
        assert(credited(tree,s,rule,h,m,n,f)==sum(ks,a));
        assert(credited(tree,s,rule,h,m,n,|v:Cut<E>|!f(v))==sum(ks,b));
        assert(credited(tree,s,rule,h,m,n,|_:Cut<E>|true)==sum(ks,all));
        add(ks,a,b);
    }
}
pub proof fn root_votes<E>(xs:Law<Word<E>>,f:spec_fn(Word<E>)->bool)
    ensures mass(xs,Seq::empty(),f)==yes(xs,f),whole(xs,Seq::empty())==weight(xs),
{
    let h=Seq::<Item<E>>::empty();
    assert((|x:Word<E>|h.is_prefix_of(x) && f(x)) =~= f);
    let pred=|x:Word<E>|h.is_prefix_of(x) && any::<E>()(x);
    assert(whole(xs,h)==mass(xs,h,any()));
    assert(mass(xs,h,any())==yes(xs,pred));
    assert(yes(xs,pred)==expectation(xs,|x:Word<E>|if pred(x){1nat}else{0nat}));
    finite_oracle::constant(xs,|x:Word<E>|if pred(x){1nat}else{0nat},1);
}
pub proof fn compare<K,E>(tree:Tree<E>,l:Law<Word<E>>,r:Law<Word<E>>,s:K,rule:Rule<K,E>,n:nat,f:TestCut<E>)
    requires weight(l)==weight(r),valid(tree,l,r,s,rule,Seq::empty(),weight(l),n),
    ensures ({let h=Seq::empty();let w=weight(l);let read=|x:Word<E>|cut(s,rule,x);
        let kept=credited(tree,s,rule,h,w,n,|_:Cut<E>|true);
        &&& kept<=w && bounds(yes(pushforward(l,read),f),yes(pushforward(r,read),f),w,(w-kept) as nat)}),
{
    let h=Seq::empty();let w=weight(l);let read=|x:Word<E>|cut(s,rule,x);let a=|x:Word<E>|f(cut(s,rule,x));
    let no=|c:Cut<E>|!f(c);let b=|x:Word<E>|no(cut(s,rule,x));let y=|_:Cut<E>|true;
    root_votes(l,a);root_votes(r,a);partition(l,h,a,b,any());partition(r,h,a,b,any());
    common(tree,l,r,s,rule,h,w,n,f,true);common(tree,l,r,s,rule,h,w,n,f,false);
    common(tree,l,r,s,rule,h,w,n,no,true);common(tree,l,r,s,rule,h,w,n,no,false);
    assert(left_vote(l,s,rule,h,f)==mass(l,h,a) && left_vote(r,s,rule,h,f)==mass(r,h,a));
    assert(left_vote(l,s,rule,h,no)==mass(l,h,b) && left_vote(r,s,rule,h,no)==mass(r,h,b));
    assert(whole(l,h)==mass(l,h,any()) && whole(r,h)==mass(r,h,any()));
    assert(a =~= (|x:Word<E>|f(read(x))));
    split_test(tree,s,rule,h,w,n,f);stopped_public_law::test(l,read,f);stopped_public_law::test(r,read,f);
}
}
}
