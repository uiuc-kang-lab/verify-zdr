//! Branch weights for the adaptive mailbox game from the two original tape laws.
use crate::{adaptive_law as law, mailbox_pipe as p, mailbox_policy as g};
use vstd::prelude::*;

verus! {
pub type Tape<Q,R> = spec_fn(g::Path<Q,R>,Q) -> R;
pub type Runs<Q,R> = Seq<(Tape<Q,R>,nat)>;

pub open spec fn matches_path<Q,R>(t:Tape<Q,R>,h:g::Path<Q,R>) -> bool decreases h.len() {
    h.len()==0 || (matches_path(t,h.drop_last()) && t(h.drop_last(),h.last().0)==h.last().1)
}
pub open spec fn mass<Q,R>(xs:Runs<Q,R>,h:g::Path<Q,R>) -> nat {
    law::sum(xs,|x:(Tape<Q,R>,nat)| if matches_path(x.0,h) {x.1} else {0})
}

// Form the union of the possible visible replies, retaining a row exactly
// once even when different tapes or different arms return the same row.
pub open spec fn outcomes<Q,R>(xs:Runs<Q,R>, h:g::Path<Q,R>, q:Q, base:Seq<R>) -> Seq<R>
    decreases xs.len()
{
    if xs.len()==0 { base } else {
        let pre=outcomes(xs.drop_last(),h,q,base);
        let (t,w)=xs.last();
        let r=t(h,q);
        if w>0 && matches_path(t,h) && !pre.contains(r) { pre.push(r) } else { pre }
    }
}

pub open spec fn covers<Q,R>(xs:Runs<Q,R>,h:g::Path<Q,R>,q:Q,rows:Seq<R>) -> bool {
    forall|i:int| 0<=i<xs.len() ==> (#[trigger] xs[i]).1>0 && matches_path(xs[i].0,h)
                                       ==> rows.contains(xs[i].0(h,q))
}

proof fn union<Q,R>(xs:Runs<Q,R>,h:g::Path<Q,R>,q:Q,base:Seq<R>)
    requires base.no_duplicates(),
    ensures ({
        let rows=outcomes(xs,h,q,base);
        &&& base.is_prefix_of(rows) && rows.no_duplicates() && covers(xs,h,q,rows)
    }),
    decreases xs.len()
{
    if xs.len()>0 {
        let p=xs.drop_last();
        union(p,h,q,base);
        let pre=outcomes(p,h,q,base);
        let rows=outcomes(xs,h,q,base);
        assert(pre.is_prefix_of(rows));
        assert forall|i:int| 0<=i<xs.len() && (#[trigger] xs[i]).1>0 && matches_path(xs[i].0,h)
                    implies rows.contains(xs[i].0(h,q)) by {
            if i<p.len() {
                assert(p[i]==xs[i]);
                let r=xs[i].0(h,q);
                let j=choose|j:int| 0<=j<pre.len() && pre[j]==r;
                assert(rows[j]==pre[j]);
            } else {
                assert(xs[i]==xs.last());
                let r=xs[i].0(h,q);
                if !pre.contains(r) { assert(rows.last()==r); assert(rows[rows.len()-1]==r); }
            }
        }
    }
}

// Sum across observable children, splitting off one tape. A compatible
// tape contributes once at its actual return and nowhere else.
proof fn split<R>(rows:Seq<R>,f:spec_fn(R)->nat,g:spec_fn(R)->nat,hit:R,w:nat)
    requires rows.no_duplicates(), forall|r:R| #[trigger] g(r)==f(r)+(if r==hit {w} else {0}),
    ensures law::sum(rows,g)==law::sum(rows,f)+(if rows.contains(hit) {w} else {0}),
    decreases rows.len()
{
    if rows.len()>0 {
        let p=rows.drop_last();
        assert(rows =~= p.push(rows.last()));
        split(p,f,g,hit,w);
        if rows.last()==hit && p.contains(hit) {
            let i=choose|i:int| 0<=i<p.len() && p[i]==hit;
            assert(rows[i]==rows[rows.len()-1]);
        }
        assert(rows.contains(hit)==(p.contains(hit) || rows.last()==hit));
    }
}

pub proof fn conservation<Q,R>(xs:Runs<Q,R>,h:g::Path<Q,R>,q:Q,rows:Seq<R>)
    requires rows.no_duplicates(),covers(xs,h,q,rows),
    ensures law::sum(rows,|r:R| mass(xs,h.push((q,r))))==mass(xs,h),
    decreases xs.len()
{
    if xs.len()>0 {
        let pre=xs.drop_last();
        assert forall|i:int| 0<=i<pre.len() implies #[trigger] pre[i]==xs[i] by {};
        conservation(pre,h,q,rows);
        let (t,w)=xs.last();
        let hit=t(h,q);
        let earned=if matches_path(t,h) {w} else {0nat};
        let a=|r:R| mass(pre,h.push((q,r)));
        let b=|r:R| mass(xs,h.push((q,r)));
        assert forall|r:R| #[trigger] b(r)==a(r)+(if r==hit {earned} else {0nat}) by {
            assert(h.push((q,r)).drop_last() =~= h);
        }
        split(rows,a,b,hit,earned);
        assert(xs[xs.len()-1]==(t,w));
    } else {
        assert((|r:R| mass(xs,h.push((q,r)))) =~= (|r:R| 0nat));
        zero(rows);
    }
}
pub(crate) proof fn zero<R>(xs:Seq<R>)
    ensures law::sum(xs,|_:R| 0nat)==0,
    decreases xs.len()
{ if xs.len()>0 { zero(xs.drop_last()); } }

pub open spec fn joint_mass<Q,R>(a:Runs<Q,R>,b:Runs<Q,R>) -> g::Mass<Q,R> {
    |h:g::Path<Q,R>| (mass(a,h),mass(b,h))
}
pub open spec fn joint_replies<Q,R>(a:Runs<Q,R>,b:Runs<Q,R>) -> g::Replies<Q,R> {
    |h:g::Path<Q,R>,q:Q| outcomes(b,h,q,outcomes(a,h,q,Seq::empty()))
}

pub proof fn independent_branches<Q,R>(a:Runs<Q,R>,b:Runs<Q,R>,menu:g::Menu<Q,R>)
    ensures g::consistent(joint_mass(a,b),menu,joint_replies(a,b)),
        forall|h:g::Path<Q,R>,q:Q| #[trigger] menu(h).contains(q) ==>
            covers(a,h,q,joint_replies(a,b)(h,q)) && covers(b,h,q,joint_replies(a,b)(h,q)),
{
    let m=joint_mass(a,b);
    let replies=joint_replies(a,b);
    assert forall|h:g::Path<Q,R>,q:Q| #[trigger] menu(h).contains(q) implies ({
        let rows=replies(h,q);
        &&& rows.no_duplicates() && covers(a,h,q,rows) && covers(b,h,q,rows)
        &&& law::sum(rows,|r:R| m(h.push((q,r))).0)==m(h).0
        &&& law::sum(rows,|r:R| m(h.push((q,r))).1)==m(h).1
    }) by {
        union(a,h,q,Seq::empty());
        let first=outcomes(a,h,q,Seq::empty());
        union(b,h,q,first);
        let rows=replies(h,q);
        assert forall|i:int| 0<=i<a.len() && (#[trigger] a[i]).1>0 && matches_path(a[i].0,h)
                    implies rows.contains(a[i].0(h,q)) by {
            let r=a[i].0(h,q);
            let j=choose|j:int| 0<=j<first.len() && first[j]==r;
            assert(rows[j]==first[j]);
        }
        conservation(a,h,q,rows);
        conservation(b,h,q,rows);
        assert((|r:R| m(h.push((q,r))).0) =~= (|r:R| mass(a,h.push((q,r)))));
        assert((|r:R| m(h.push((q,r))).1) =~= (|r:R| mass(b,h.push((q,r)))));
    }
}

pub open spec fn accepts<Q,R>(t:Tape<Q,R>,h:g::Path<Q,R>,n:nat,menu:g::Menu<Q,R>,
                              policy:g::Policy<Q,R>) -> bool decreases n {
    let k=policy(h,n);
    if n>0 && 2<=k<2+menu(h).len() {
        let q=menu(h)[k-2];
        accepts(t,h.push((q,t(h,q))),(n-1) as nat,menu,policy)
    } else { k==0 }
}
pub open spec fn votes<Q,R>(xs:Runs<Q,R>,h:g::Path<Q,R>,n:nat,menu:g::Menu<Q,R>,
                            policy:g::Policy<Q,R>) -> nat {
    law::sum(xs,|x:(Tape<Q,R>,nat)| if matches_path(x.0,h) && accepts(x.0,h,n,menu,policy) {x.1} else {0})
}

pub(crate) proof fn count_probe<Q,R>(xs:Runs<Q,R>,h:g::Path<Q,R>,n:nat,menu:g::Menu<Q,R>,policy:g::Policy<Q,R>,
                          q:Q,rows:Seq<R>)
    requires n>0, 2<=policy(h,n)<2+menu(h).len(), q==menu(h)[policy(h,n)-2],
             rows.no_duplicates(),covers(xs,h,q,rows),
    ensures votes(xs,h,n,menu,policy)==law::sum(rows,|r:R| votes(xs,h.push((q,r)),(n-1) as nat,menu,policy)),
    decreases xs.len()
{
    if xs.len()>0 {
        let pre=xs.drop_last();
        assert forall|i:int| 0<=i<pre.len() implies #[trigger] pre[i]==xs[i] by {};
        count_probe(pre,h,n,menu,policy,q,rows);
        let (t,w)=xs.last();
        let hit=t(h,q);
        let earned=if matches_path(t,h) && accepts(t,h,n,menu,policy) {w} else {0nat};
        let a=|r:R| votes(pre,h.push((q,r)),(n-1) as nat,menu,policy);
        let b=|r:R| votes(xs,h.push((q,r)),(n-1) as nat,menu,policy);
        assert forall|r:R| #[trigger] b(r)==a(r)+(if r==hit {earned} else {0nat}) by {
            assert(h.push((q,r)).drop_last() =~= h);
        }
        split(rows,a,b,hit,earned);
        assert(xs[xs.len()-1]==(t,w));
    } else {
        assert((|r:R| votes(xs,h.push((q,r)),(n-1) as nat,menu,policy)) =~= (|r:R| 0nat));
        zero(rows);
    }
}

pub proof fn counted_policy<Q,R>(xs:Runs<Q,R>,n:nat,m:g::Mass<Q,R>,menu:g::Menu<Q,R>,
                                 replies:g::Replies<Q,R>,policy:g::Policy<Q,R>)
    requires g::legal(n,menu,policy),
        forall|h:g::Path<Q,R>| #[trigger] m(h)==(mass(xs,h),0nat),
        forall|h:g::Path<Q,R>,q:Q| #[trigger] menu(h).contains(q) ==>
            replies(h,q).no_duplicates() && covers(xs,h,q,replies(h,q)),
    ensures forall|h:g::Path<Q,R>| #[trigger] votes(xs,h,n,menu,policy)==g::evaluated(n,m,menu,replies,policy)(h),
    decreases n
{
    if n>0 { counted_policy(xs,(n-1) as nat,m,menu,replies,policy); }
    assert forall|h:g::Path<Q,R>| #[trigger] votes(xs,h,n,menu,policy)==g::evaluated(n,m,menu,replies,policy)(h) by {
        let k=policy(h,n);
        if k>=2 {
            let q=menu(h)[k-2];
            assert(menu(h).contains(q));
            count_probe(xs,h,n,menu,policy,q,replies(h,q));
            let f=|r:R| votes(xs,h.push((q,r)),(n-1) as nat,menu,policy);
            let b=|r:R| g::evaluated((n-1) as nat,m,menu,replies,policy)(h.push((q,r)));
            assert(f =~= b);
            assert(g::evaluated(n,m,menu,replies,policy)(h)==law::sum(replies(h,q),b));
        } else {
            let f=|x:(Tape<Q,R>,nat)| if matches_path(x.0,h) && accepts(x.0,h,n,menu,policy) {x.1} else {0nat};
            if k==0 { assert(f =~= (|x:(Tape<Q,R>,nat)| if matches_path(x.0,h) {x.1} else {0nat})); }
            else { assert(f =~= (|x:(Tape<Q,R>,nat)| 0nat)); zero(xs); }
        }
    }
}

pub open spec fn flip<Q,R>(policy:g::Policy<Q,R>) -> g::Policy<Q,R> {
    |h:g::Path<Q,R>,k:nat| match policy(h,k) { j if j==0 => 1int, j if j==1 => 0int, j=>j }
}
proof fn opposite<Q,R>(t:Tape<Q,R>,h:g::Path<Q,R>,n:nat,menu:g::Menu<Q,R>,policy:g::Policy<Q,R>)
    requires g::legal(n,menu,policy),
    ensures accepts(t,h,n,menu,flip(policy))!=accepts(t,h,n,menu,policy),
    decreases n
{
    if policy(h,n)>=2 {
        let q=menu(h)[policy(h,n)-2];
        opposite(t,h.push((q,t(h,q))),(n-1) as nat,menu,policy);
    }
}
pub(crate) proof fn opposite_mass<Q,R>(xs:Runs<Q,R>,h:g::Path<Q,R>,n:nat,menu:g::Menu<Q,R>,policy:g::Policy<Q,R>)
    requires g::legal(n,menu,policy),
    ensures votes(xs,h,n,menu,policy)+votes(xs,h,n,menu,flip(policy))==mass(xs,h),
    decreases xs.len()
{
    if xs.len()>0 {
        opposite_mass(xs.drop_last(),h,n,menu,policy);
        opposite(xs.last().0,h,n,menu,policy);
    }
}

// Unequal certified sublaw masses are permitted. A correct classification
// scores either a left acceptance or a right rejection.
pub proof fn class_score<Q,R>(a:Runs<Q,R>,b:Runs<Q,R>,menu:g::Menu<Q,R>,n:nat,policy:g::Policy<Q,R>)
    requires g::legal(n,menu,policy),
    ensures ({
        let root=Seq::empty();
        let m=joint_mass(a,b);
        let rs=joint_replies(a,b);
        let optimum=g::levels(n,m,menu,rs)(root);
        let left=votes(a,root,n,menu,policy);
        let right=votes(b,root,n,menu,policy);
        &&& left+mass(b,root)<=optimum+right
        &&& policy==g::best(m,menu,rs) ==> left+mass(b,root)==optimum+right
    })
{
    let root=Seq::empty();
    let m=joint_mass(a,b);
    let rs=joint_replies(a,b);
    independent_branches(a,b,menu);
    counted_policy(a,n,g::yes_mass(m,true),menu,rs,policy);
    counted_policy(b,n,g::yes_mass(m,false),menu,rs,policy);
    assert(g::gap_count(root,n,m,menu,rs,policy)==votes(a,root,n,menu,policy) as int-votes(b,root,n,menu,policy) as int);
    g::optimal_gap(root,n,m,menu,rs,policy);
}

pub proof fn optimal_reader<Q,R>(a:Runs<Q,R>,b:Runs<Q,R>,menu:g::Menu<Q,R>,n:nat,policy:g::Policy<Q,R>)
    requires g::legal(n,menu,policy), mass(a,Seq::empty())==mass(b,Seq::empty()),
    ensures ({
        let root=Seq::empty();
        let m=joint_mass(a,b);
        let rs=joint_replies(a,b);
        let best=g::best(m,menu,rs);
        let gap=|f:g::Policy<Q,R>| votes(a,root,n,menu,f) as int-votes(b,root,n,menu,f) as int;
        let value=g::levels(n,m,menu,rs)(root) as int-m(root).1 as int;
        &&& -value<=gap(policy)<=value
        &&& gap(best)==value
        &&& g::legal(n,menu,best)
    })
{
    let root=Seq::empty();
    let m=joint_mass(a,b);
    let rs=joint_replies(a,b);
    let winner=g::best(m,menu,rs);
    g::winner_legal(n,m,menu,rs);
    class_score(a,b,menu,n,policy);
    class_score(a,b,menu,n,winner);
    assert(g::legal(n,menu,flip(policy)));
    class_score(a,b,menu,n,flip(policy));
    opposite_mass(a,root,n,menu,policy);
    opposite_mass(b,root,n,menu,policy);
}

proof fn append_counts<Q,R>(a:Runs<Q,R>,b:Runs<Q,R>,h:g::Path<Q,R>,n:nat,
                            menu:g::Menu<Q,R>,policy:g::Policy<Q,R>)
    ensures mass(a+b,h)==mass(a,h)+mass(b,h),
            votes(a+b,h,n,menu,policy)==votes(a,h,n,menu,policy)+votes(b,h,n,menu,policy),
            votes(b,h,n,menu,policy)<=mass(b,h),
    decreases b.len()
{
    if b.len()==0 { assert(a+b =~= a); }
    else {
        append_counts(a,b.drop_last(),h,n,menu,policy);
        assert((a+b).drop_last() =~= a+b.drop_last());
        assert((a+b).last()==b.last());
    }
}

// Worst classification error on certified portions alone is unavoidable
// for any completion. The unmodeled tapes may depend arbitrarily on each
// action and every prior observation, and need never overlap.
pub proof fn partial_laws<Q,R>(a:Runs<Q,R>,b:Runs<Q,R>,unknown_a:Runs<Q,R>,unknown_b:Runs<Q,R>,
                               menu:g::Menu<Q,R>,n:nat,policy:g::Policy<Q,R>)
    requires g::legal(n,menu,policy),
        mass(a+unknown_a,Seq::empty())==mass(b+unknown_b,Seq::empty()),
    ensures ({
        let h=Seq::empty();
        let full=mass(a+unknown_a,h);
        let common=unavoidable(a,b,menu,n);
        let gap=votes(a+unknown_a,h,n,menu,policy) as int-votes(b+unknown_b,h,n,menu,policy) as int;
        &&& 0<=common<=full
        &&& -(full as int-common)<=gap<=full as int-common
    })
{
    let h=Seq::empty();
    let m=joint_mass(a,b);
    let rs=joint_replies(a,b);
    let winner=g::best(m,menu,rs);
    g::winner_legal(n,m,menu,rs);
    class_score(a,b,menu,n,winner);
    opposite_mass(a,h,n,menu,winner);
    class_score(a,b,menu,n,policy);
    assert(g::legal(n,menu,flip(policy)));
    class_score(a,b,menu,n,flip(policy));
    opposite_mass(a,h,n,menu,policy);
    opposite_mass(b,h,n,menu,policy);
    append_counts(a,unknown_a,h,n,menu,policy);
    append_counts(b,unknown_b,h,n,menu,policy);
    g::maximum_stop_bound(h,n,m,menu,rs);
}

pub open spec fn unavoidable<Q,R>(a:Runs<Q,R>,b:Runs<Q,R>,menu:g::Menu<Q,R>,n:nat) -> int {
    let h=Seq::empty();
    mass(a,h) as int + mass(b,h) as int -
        g::levels(n,joint_mass(a,b),menu,joint_replies(a,b))(h) as int
}

// Additional certified mass can arrive independently in either arm. Even
// if it changes the optimal policy, it cannot reduce the overlap certificate.
pub proof fn extend_certificate<Q,R>(a:Runs<Q,R>,b:Runs<Q,R>,more_a:Runs<Q,R>,more_b:Runs<Q,R>,
                                     menu:g::Menu<Q,R>,n:nat)
    ensures unavoidable(a,b,menu,n)<=unavoidable(a+more_a,b+more_b,menu,n),
{
    let h=Seq::empty();
    let m=joint_mass(a+more_a,b+more_b);
    let rs=joint_replies(a+more_a,b+more_b);
    let winner=g::best(m,menu,rs);
    g::winner_legal(n,m,menu,rs);
    class_score(a+more_a,b+more_b,menu,n,winner);
    class_score(a,b,menu,n,winner);
    append_counts(a,more_a,h,n,menu,winner);
    append_counts(b,more_b,h,n,menu,winner);
}

// Small exact law for checking the certificate arithmetic. No deployment
// frequency is inferred. The unknown masses are 2 on the left and 5 on
// the right; assigning them to opposite observable replies attains 6/10.
pub proof fn unequal_example(n:nat)
    requires n>0,
{
    let x:Tape<(),bool>=|_,_|false;
    let y:Tape<(),bool>=|_,_|true;
    let a:Runs<(),bool>=seq![(x,6nat),(y,2nat)];
    let b:Runs<(),bool>=seq![(x,2nat),(y,3nat)];
    let menu:g::Menu<(),bool>=|_|seq![()];
    let h=Seq::empty();
    let probe:g::Policy<(),bool>=|path:g::Path<(),bool>,k:nat|
        if path.len()==0 && k>0 {2int} else if path.len()>0 && path.last().1 {1int} else {0int};
    assert(g::legal(n,menu,probe));
    assert(a.drop_last() =~= seq![(x,6nat)]);
    assert(b.drop_last() =~= seq![(x,2nat)]);
    assert(a.drop_last().drop_last() =~= Seq::empty());
    assert(b.drop_last().drop_last() =~= Seq::empty());
    reveal_with_fuel(law::sum,3);
    reveal_with_fuel(accepts,2);
    assert(accepts(x,h,n,menu,probe) && !accepts(y,h,n,menu,probe));
    let m=joint_mass(a,b);
    let rs=joint_replies(a,b);
    let winner=g::best(m,menu,rs);
    g::winner_legal(n,m,menu,rs);
    class_score(a,b,menu,n,probe);
    class_score(a,b,menu,n,winner);
    assert(votes(a,h,n,menu,winner) as int-votes(b,h,n,menu,winner) as int<=4);
    assert(unavoidable(a,b,menu,n)==4);
    let ua:Runs<(),bool>=seq![(x,2nat)];
    let ub:Runs<(),bool>=seq![(y,5nat)];
    assert(ua.drop_last() =~= Seq::empty());
    assert(ub.drop_last() =~= Seq::empty());
    append_counts(a,ua,h,n,menu,probe);
    append_counts(b,ub,h,n,menu,probe);
    assert(mass(a+ua,h)==10 && mass(b+ub,h)==10);
    assert(votes(a+ua,h,n,menu,probe)==8 && votes(b+ub,h,n,menu,probe)==2);
}

// Convert an action-aware physical step driver into a tape of observable
// rows. Only returned bytes advance the cursor, including after short reads.
pub open spec fn cursor<H>(h:g::Path<p::Probe,p::Row<H>>) -> nat decreases h.len() {
    if h.len()==0 {0} else {cursor(h.drop_last())+p::consumed(h.last().1.1)}
}
pub open spec fn mailbox_tape<H>(body:Seq<u8>,
    driver:spec_fn(g::Path<p::Probe,p::Row<H>>,p::Probe)->p::Step<H>) -> Tape<p::Probe,p::Row<H>> {
    |h:g::Path<p::Probe,p::Row<H>>,q:p::Probe| p::row(driver(h,q),cursor(h),body,q)
}
}
