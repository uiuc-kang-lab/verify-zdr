//! Optimal finite adaptive reader from branch masses on complete visible prefixes.
use vstd::prelude::*;
use crate::adaptive_law as law;
#[path="../encoder-header-resolution/resolution.rs"]
mod maximum;

verus! {

// Reply is a complete observable row (metadata and return). Include the
// probe in the path since future distributions can depend on prior actions.
// Each list of next replies must enumerate its disjoint observable outcomes.
pub type Path<Q,R> = Seq<(Q,R)>;
pub type Mass<Q,R> = spec_fn(Path<Q,R>) -> (nat,nat);
pub type Menu<Q,R> = spec_fn(Path<Q,R>) -> Seq<Q>;
pub type Replies<Q,R> = spec_fn(Path<Q,R>,Q) -> Seq<R>;
pub type Policy<Q,R> = spec_fn(Path<Q,R>,nat) -> int;

// Actions 0 and 1 stop and decide left or right. Further slots are probes.
// Equal arm totals M give score = M + (left accepts - right accepts).
pub type Value<Q,R> = spec_fn(Path<Q,R>) -> nat;

pub open spec fn options<Q,R>(h:Path<Q,R>, enabled:bool, mass:Mass<Q,R>, menu:Menu<Q,R>,
                              replies:Replies<Q,R>, prev:Value<Q,R>) -> Seq<nat> {
    let stops = seq![mass(h).0,mass(h).1];
    if !enabled { stops } else {
        stops + Seq::new(menu(h).len(),|i:int| {
            let q=menu(h)[i];
            law::sum(replies(h,q),|r:R| prev(h.push((q,r))))
        })
    }
}

pub open spec fn levels<Q,R>(n:nat,mass:Mass<Q,R>,menu:Menu<Q,R>,replies:Replies<Q,R>)
    -> Value<Q,R> decreases n {
    let prev:Value<Q,R> = if n==0 { |_:Path<Q,R>| 0nat } else {
        levels((n-1) as nat,mass,menu,replies)
    };
    |h:Path<Q,R>| {
        let opts=options(h,n>0,mass,menu,replies,prev);
        maximum::credit(opts,maximum::argmax(opts))
    }
}

pub open spec fn evaluated<Q,R>(n:nat,mass:Mass<Q,R>,menu:Menu<Q,R>,replies:Replies<Q,R>,
                                policy:Policy<Q,R>) -> Value<Q,R> decreases n {
    let prev:Value<Q,R> = if n==0 { |_:Path<Q,R>| 0nat } else {
        evaluated((n-1) as nat,mass,menu,replies,policy)
    };
    |h:Path<Q,R>| maximum::credit(options(h,n>0,mass,menu,replies,prev),policy(h,n))
}

proof fn sums<R>(xs:Seq<R>, a:spec_fn(R)->nat, b:spec_fn(R)->nat)
    requires forall|r:R| #[trigger] xs.contains(r) ==> a(r)<=b(r),
    ensures law::sum(xs,a)<=law::sum(xs,b),
    decreases xs.len()
{
    if xs.len()>0 {
        let pre=xs.drop_last();
        assert(xs =~= pre.push(xs.last()));
        assert forall|r:R| #[trigger] pre.contains(r) implies xs.contains(r) by {
            let i=choose|i:int| 0<=i<pre.len() && pre[i]==r;
            assert(xs[i]==r);
        }
        assert(xs.contains(xs.last()));
        sums(pre,a,b);
    }
}

pub open spec fn best<Q,R>(mass:Mass<Q,R>,menu:Menu<Q,R>,replies:Replies<Q,R>) -> Policy<Q,R> {
    |h:Path<Q,R>,n:nat| {
        let prev:Value<Q,R> = if n==0 { |_:Path<Q,R>| 0nat } else { levels((n-1) as nat,mass,menu,replies) };
        maximum::argmax(options(h,n>0,mass,menu,replies,prev))
    }
}

proof fn monotone<Q,R>(h:Path<Q,R>, enabled:bool, mass:Mass<Q,R>, menu:Menu<Q,R>,
                        replies:Replies<Q,R>, a:Value<Q,R>, b:Value<Q,R>, j:int)
    requires forall|path:Path<Q,R>| #[trigger] a(path) <= b(path),
    ensures maximum::credit(options(h,enabled,mass,menu,replies,a),j) <=
            maximum::credit(options(h,enabled,mass,menu,replies,b),j),
{
    if enabled && 2<=j<2+menu(h).len() {
        let q=menu(h)[j-2];
        sums(replies(h,q),|r:R| a(h.push((q,r))),|r:R| b(h.push((q,r))));
        assert(options(h,enabled,mass,menu,replies,a)[j] == law::sum(replies(h,q),|r:R| a(h.push((q,r)))));
        assert(options(h,enabled,mass,menu,replies,b)[j] == law::sum(replies(h,q),|r:R| b(h.push((q,r)))));
    }
}

pub proof fn optimal<Q,R>(n:nat,mass:Mass<Q,R>,menu:Menu<Q,R>,replies:Replies<Q,R>,policy:Policy<Q,R>)
    ensures ({
        let opt=levels(n,mass,menu,replies);
        let alt=evaluated(n,mass,menu,replies,policy);
        let win=evaluated(n,mass,menu,replies,best(mass,menu,replies));
        &&& forall|h:Path<Q,R>| #[trigger] alt(h)<=opt(h)
        &&& win == opt
    }),
    decreases n
{
    let zero:Value<Q,R> = |_:Path<Q,R>| 0nat;
    let b = if n==0 { zero } else { levels((n-1) as nat,mass,menu,replies) };
    let a = if n==0 { zero } else { evaluated((n-1) as nat,mass,menu,replies,policy) };
    let winner=best(mass,menu,replies);
    if n>0 {
        optimal((n-1) as nat,mass,menu,replies,policy);
    }
    let alt=evaluated(n,mass,menu,replies,policy);
    let opt=levels(n,mass,menu,replies);
    assert forall|h:Path<Q,R>| #[trigger] alt(h)<=opt(h) by {
        monotone(h,n>0,mass,menu,replies,a,b,policy(h,n));
        maximum::row_optimal(options(h,n>0,mass,menu,replies,b),policy(h,n));
    }
    assert(evaluated(n,mass,menu,replies,winner) =~= opt);
}
pub proof fn maximum_stop_bound<Q,R>(h:Path<Q,R>,n:nat,m:Mass<Q,R>,menu:Menu<Q,R>,rs:Replies<Q,R>)
    ensures levels(n,m,menu,rs)(h)>=m(h).0, levels(n,m,menu,rs)(h)>=m(h).1,
{
    let prev:Value<Q,R> = if n==0 { |_:Path<Q,R>| 0nat } else { levels((n-1) as nat,m,menu,rs) };
    let opts=options(h,n>0,m,menu,rs,prev);
    maximum::row_optimal(opts,0);
    maximum::row_optimal(opts,1);
}

pub open spec fn yes_mass<Q,R>(m:Mass<Q,R>,left:bool) -> Mass<Q,R> {
    |h:Path<Q,R>| (if left {m(h).0} else {m(h).1},0nat)
}

proof fn sum_identity<R>(xs:Seq<R>, a:spec_fn(R)->nat, b:spec_fn(R)->nat,
                         c:spec_fn(R)->nat, d:spec_fn(R)->nat)
    requires forall|r:R| #[trigger] a(r)+b(r)==c(r)+d(r),
    ensures law::sum(xs,a)+law::sum(xs,b)==law::sum(xs,c)+law::sum(xs,d),
    decreases xs.len()
{
    if xs.len()>0 { sum_identity(xs.drop_last(),a,b,c,d); }
}

pub open spec fn consistent<Q,R>(m:Mass<Q,R>,menu:Menu<Q,R>,replies:Replies<Q,R>) -> bool {
    forall|h:Path<Q,R>,q:Q| #[trigger] menu(h).contains(q) ==> ({
        let xs=replies(h,q);
        &&& xs.no_duplicates()
        &&& law::sum(xs,|r:R| m(h.push((q,r))).0)==m(h).0
        &&& law::sum(xs,|r:R| m(h.push((q,r))).1)==m(h).1
    })
}

pub open spec fn legal<Q,R>(n:nat,menu:Menu<Q,R>,policy:Policy<Q,R>) -> bool {
    forall|h:Path<Q,R>,k:nat| k<=n ==> 0<=#[trigger] policy(h,k)<2+(if k>0 {menu(h).len()} else {0})
}

pub proof fn winner_legal<Q,R>(n:nat,mass:Mass<Q,R>,menu:Menu<Q,R>,replies:Replies<Q,R>)
    ensures legal(n,menu,best(mass,menu,replies)),
{
    let policy=best(mass,menu,replies);
    assert forall|h:Path<Q,R>,k:nat| k<=n implies
        0<=#[trigger] policy(h,k)<2+(if k>0 {menu(h).len()} else {0}) by {
        let prev:Value<Q,R> = if k==0 { |_:Path<Q,R>| 0nat } else { levels((k-1) as nat,mass,menu,replies) };
        maximum::row_optimal(options(h,k>0,mass,menu,replies,prev),0);
    }
}

pub proof fn classification<Q,R>(n:nat,mass:Mass<Q,R>,menu:Menu<Q,R>,replies:Replies<Q,R>,policy:Policy<Q,R>)
    requires consistent(mass,menu,replies),legal(n,menu,policy),
    ensures forall|h:Path<Q,R>| ({
        let score = #[trigger] evaluated(n,mass,menu,replies,policy)(h);
        let ly = evaluated(n,yes_mass(mass,true),menu,replies,policy)(h);
        let ry = evaluated(n,yes_mass(mass,false),menu,replies,policy)(h);
        score+ry == ly+mass(h).1
    }),
    decreases n
{
    if n>0 { classification((n-1) as nat,mass,menu,replies,policy); }
    let y=yes_mass(mass,true);
    let z=yes_mass(mass,false);
    let score=evaluated(n,mass,menu,replies,policy);
    let ly=evaluated(n,y,menu,replies,policy);
    let ry=evaluated(n,z,menu,replies,policy);
    assert forall|h:Path<Q,R>| #[trigger] score(h)+ry(h)==ly(h)+mass(h).1 by {
        let k=policy(h,n);
        if k>=2 {
            assert(n>0);
            let q=menu(h)[k-2];
            assert(menu(h).contains(q));
            let f=|r:R| evaluated((n-1) as nat,mass,menu,replies,policy)(h.push((q,r)));
            let l=|r:R| evaluated((n-1) as nat,y,menu,replies,policy)(h.push((q,r)));
            let r=|v:R| evaluated((n-1) as nat,z,menu,replies,policy)(h.push((q,v)));
            let t=|v:R| mass(h.push((q,v))).1;
            let xs=replies(h,q);
            sum_identity(xs,f,r,l,t);
            assert(score(h)==law::sum(xs,f));
            assert(ly(h)==law::sum(xs,l));
            assert(ry(h)==law::sum(xs,r));
        }
    }
}

pub open spec fn gap_count<Q,R>(h:Path<Q,R>,n:nat,mass:Mass<Q,R>,menu:Menu<Q,R>,
                                replies:Replies<Q,R>,policy:Policy<Q,R>) -> int {
    evaluated(n,yes_mass(mass,true),menu,replies,policy)(h) as int -
        evaluated(n,yes_mass(mass,false),menu,replies,policy)(h) as int
}

pub proof fn optimal_gap<Q,R>(h:Path<Q,R>,n:nat,mass:Mass<Q,R>,menu:Menu<Q,R>,
                              replies:Replies<Q,R>,policy:Policy<Q,R>)
    requires consistent(mass,menu,replies), legal(n,menu,policy),
    ensures ({
        let value = levels(n,mass,menu,replies)(h) as int - mass(h).1 as int;
        &&& gap_count(h,n,mass,menu,replies,policy) <= value
        &&& gap_count(h,n,mass,menu,replies,best(mass,menu,replies)) == value
    })
{
    optimal(n,mass,menu,replies,policy);
    winner_legal(n,mass,menu,replies);
    classification(n,mass,menu,replies,policy);
    classification(n,mass,menu,replies,best(mass,menu,replies));
    let winner=best(mass,menu,replies);
    assert(evaluated(n,mass,menu,replies,policy)(h)<=levels(n,mass,menu,replies)(h));
    assert(evaluated(n,mass,menu,replies,winner)(h)==levels(n,mass,menu,replies)(h));
    assert(evaluated(n,mass,menu,replies,policy)(h) as int - mass(h).1 as int ==
           gap_count(h,n,mass,menu,replies,policy));
    assert(evaluated(n,mass,menu,replies,winner)(h) as int - mass(h).1 as int ==
           gap_count(h,n,mass,menu,replies,winner));
}

}
