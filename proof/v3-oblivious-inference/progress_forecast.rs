//! Public-action-dependent integer tickets for stopped reducer progress.
use vstd::prelude::*;

verus! {
pub type History<Q,R>=Seq<(Q,R)>;
pub type Menu<Q,R>=spec_fn(History<Q,R>,Q)->Seq<R>;
pub type Capacity<Q,R>=spec_fn(History<Q,R>)->nat;

// Fixed-width coins. If each ticket gets copies consecutive words, a
// matching block gets copies*length words before allocating any surplus.
pub proof fn word_block(capacity:nat,words:nat,copies:nat,lo:nat,length:nat)
    requires copies>0, capacity*copies<=words, lo+length<=capacity,
    ensures lo*copies+length*copies<=(capacity*copies),
        (lo+length)*copies==lo*copies+length*copies,
        forall|ticket:nat, within:nat| lo<=ticket<lo+length && within<copies ==>
            lo*copies<=(#[trigger] (ticket*copies+within))<(lo+length)*copies
            && ticket*copies+within<words,
{
    assert((lo+length)*copies==lo*copies+length*copies) by(nonlinear_arith);
    assert((lo+length)*copies<=capacity*copies) by(nonlinear_arith)
        requires lo+length<=capacity;
    assert forall|ticket:nat, within:nat| lo<=ticket<lo+length && within<copies implies
        lo*copies<=(#[trigger] (ticket*copies+within))<(lo+length)*copies
        && ticket*copies+within<words by {
        assert(lo*copies<=ticket*copies) by(nonlinear_arith) requires lo<=ticket;
        assert((ticket+1)*copies<=(lo+length)*copies) by(nonlinear_arith)
            requires ticket+1<=lo+length;
        assert((ticket+1)*copies==ticket*copies+copies) by(nonlinear_arith);
    }
}

// For the selected public action, lay the possible continuations side by
// side. A different action may reuse the same parent tickets.
pub open spec fn span<Q,R>(h:History<Q,R>,q:Q,rows:Seq<R>,cap:Capacity<Q,R>)->nat
    decreases rows.len(),
{
    if rows.len()==0 {0} else {
        span(h,q,rows.drop_last(),cap)+cap(h.push((q,rows.last())))
    }
}

pub open spec fn select<Q,R>(h:History<Q,R>,q:Q,rows:Seq<R>,cap:Capacity<Q,R>,t:nat)
    ->Option<(R,nat)> decreases rows.len(),
{
    if rows.len()==0 {None} else {
        let p=rows.drop_last();let base=span(h,q,p,cap);
        if t<base { select(h,q,p,cap,t) }
        else if t<span(h,q,rows,cap) {Some((rows.last(),(t-base) as nat))}
        else {None}
    }
}

// A public fallback row also gives the surplus tickets a legal prediction.
pub open spec fn predict<Q,R>(h:History<Q,R>,q:Q,rows:Seq<R>,cap:Capacity<Q,R>,t:nat)
    ->Option<(R,nat)> {
    match select(h,q,rows,cap,t) {
        Some(pair)=>Some(pair),
        None=>if rows.len()>0 {Some((rows.first(),0nat))} else {None},
    }
}

pub proof fn locate<Q,R>(h:History<Q,R>,q:Q,rows:Seq<R>,cap:Capacity<Q,R>,i:int,t:nat)
    requires 0<=i<rows.len(),t<cap(h.push((q,rows[i]))),
    ensures ({
        let ticket=span(h,q,rows.take(i),cap)+t;
        &&& ticket<span(h,q,rows,cap)
        &&& select(h,q,rows,cap,ticket)==Some((rows[i],t))
    }),
    decreases rows.len(),
{
    let p=rows.drop_last();
    if i==rows.len()-1 {
        assert(rows.take(i) =~= p);assert(rows[i]==rows.last());
    } else {
        assert(p[i]==rows[i]);assert(p.take(i) =~= rows.take(i));
        locate(h,q,p,cap,i,t);
    }
}

// The path records actual host choices and original returns up to its stop.
// Only the visited public-action menus need to satisfy the capacity bound.
pub open spec fn covered<Q,R>(h:History<Q,R>,path:History<Q,R>,menu:Menu<Q,R>,cap:Capacity<Q,R>)->bool
    decreases path.len(),
{
    if path.len()==0 {cap(h)>0} else {
        let (q,r)=path.first();let rows=menu(h,q);
        rows.contains(r) && rows.no_duplicates() && span(h,q,rows,cap)<=cap(h)
            && covered(h.push((q,r)),path.drop_first(),menu,cap)
    }
}

pub open spec fn base<Q,R>(h:History<Q,R>,path:History<Q,R>,menu:Menu<Q,R>,cap:Capacity<Q,R>)->nat
    decreases path.len(),
{
    if path.len()==0 {0} else {
        let (q,r)=path.first();let rows=menu(h,q);
        let i=choose|i:int| 0<=i<rows.len() && rows[i]==r;
        span(h,q,rows.take(i),cap)+base(h.push((q,r)),path.drop_first(),menu,cap)
    }
}

pub open spec fn matches<Q,R>(h:History<Q,R>,path:History<Q,R>,menu:Menu<Q,R>,cap:Capacity<Q,R>,t:nat)->bool
    decreases path.len(),
{
    if path.len()==0 {true} else {
        let (q,r)=path.first();
        match predict(h,q,menu(h,q),cap,t) {
            None=>false,
            Some((v,u))=>v==r && matches(h.push((q,v)),path.drop_first(),menu,cap,u),
        }
    }
}

// A stop anywhere on the path preserves a contiguous block of tickets;
// no fresh independent guess or host strategy choice is charged at a cut.
pub proof fn matching_block<Q,R>(h:History<Q,R>,path:History<Q,R>,menu:Menu<Q,R>,cap:Capacity<Q,R>,suffix:nat)
    requires covered(h,path,menu,cap),suffix<cap(h+path),
    ensures base(h,path,menu,cap)+suffix<cap(h),
        matches(h,path,menu,cap,base(h,path,menu,cap)+suffix),
    decreases path.len(),
{
    if path.len()==0 {assert(h+path =~= h);} else {
        let (q,r)=path.first();let rows=menu(h,q);let next=h.push((q,r));let p=path.drop_first();
        assert(next+p =~= h+path);
        matching_block(next,p,menu,cap,suffix);
        let i=choose|i:int| 0<=i<rows.len() && rows[i]==r;
        locate(h,q,rows,cap,i,base(next,p,menu,cap)+suffix);
    }
}

// Pascal's recurrence for the number of monotone paths. A path either
// starts with the current count, or all its counts are at least one larger.
pub open spec fn ways(width:nat,cuts:nat)->nat decreases width+cuts {
    if cuts==0 || width==0 {1} else {
        ways(width,(cuts-1) as nat)+ways((width-1) as nat,cuts)
    }
}

pub proof fn positive(width:nat,cuts:nat)
    ensures ways(width,cuts)>0,
    decreases width+cuts,
{
    if width>0 && cuts>0 {positive(width,(cuts-1) as nat);}
}

pub open spec fn last_count<Q>(h:History<Q,nat>)->nat {
    if h.len()==0 {0} else {h.last().1}
}
pub open spec fn all_counts(low:nat,high:nat)->Seq<nat> {
    Seq::new((high+1-low) as nat,|i:int| (low+i) as nat)
}
pub open spec fn capacity<Q>(end:nat,budget:nat)->Capacity<Q,nat> {
    |h:History<Q,nat>| ways((end-last_count(h)) as nat,(budget-h.len()) as nat)
}

// Sum child capacities from high downward, using Pascal at every term.
pub proof fn count_span<Q>(h:History<Q,nat>,q:Q,low:nat,end:nat,budget:nat)
    requires low<=end,h.len()<budget,
    ensures span(h,q,all_counts(low,end),capacity(end,budget))==
        ways((end-low) as nat,(budget-h.len()) as nat),
    decreases end-low,
{
    let rows=all_counts(low,end);
    let cap=capacity(end,budget);
    let child=(budget-h.len()-1) as nat;
    reveal_with_fuel(span,2);
    if low==end {
        assert(rows.drop_last() =~= Seq::<nat>::empty());
        assert(rows.last()==end);
        assert(cap(h.push((q,end)))==1);
    } else {
        let rest=all_counts(low+1,end);
        assert(rows =~= seq![low]+rest);
        span_concat(h,q,seq![low],rest,cap);
        assert(seq![low].drop_last() =~= Seq::<nat>::empty());
        assert(seq![low].last()==low);
        count_span(h,q,low+1,end,budget);
        assert(cap(h.push((q,low)))==ways((end-low) as nat,child));
        assert(span(h,q,seq![low],cap)==cap(h.push((q,low))));
        assert(ways((end-low) as nat,(budget-h.len()) as nat)==
            ways((end-low) as nat,child)+ways((end-low-1) as nat,(budget-h.len()) as nat));
    }
}

proof fn span_concat<Q,R>(h:History<Q,R>,q:Q,a:Seq<R>,b:Seq<R>,cap:Capacity<Q,R>)
    ensures span(h,q,a+b,cap)==span(h,q,a,cap)+span(h,q,b,cap),
    decreases b.len(),
{
    if b.len()==0 {assert(a+b =~= a);} else {
        assert((a+b).drop_last() =~= a+b.drop_last());
        assert((a+b).last()==b.last());
        span_concat(h,q,a,b.drop_last(),cap);
    }
}

pub open spec fn monotone<Q>(low:nat,end:nat,path:History<Q,nat>)->bool decreases path.len() {
    if path.len()==0 {low<=end} else {
        low<=path.first().1<=end && monotone(path.first().1,end,path.drop_first())
    }
}
pub open spec fn count_menu<Q>(end:nat)->Menu<Q,nat> {
    |h:History<Q,nat>,q:Q| all_counts(last_count(h),end)
}
pub proof fn covers_counts<Q>(h:History<Q,nat>,path:History<Q,nat>,end:nat,budget:nat)
    requires monotone(last_count(h),end,path),h.len()+path.len()<=budget,
    ensures covered(h,path,count_menu(end),capacity(end,budget)),
    decreases path.len(),
{
    let low=last_count(h);
    if path.len()==0 {positive((end-low) as nat,(budget-h.len()) as nat);}
    else {
        let (q,r)=path.first();let rows=all_counts(low,end);
        assert(rows[r-low]==r);
        assert(rows.no_duplicates()) by {
            assert forall|i:int,j:int| 0<=i<j<rows.len() implies #[trigger] rows[i]!=#[trigger] rows[j] by {};
        }
        count_span(h,q,low,end,budget);
        covers_counts(h.push((q,r)),path.drop_first(),end,budget);
    }
}

// Each row is one pair of original execution tapes under a coupling, before
// adding the independent uniform ticket. A zero-length block is permitted
// on residual failures. The predicate is an arbitrary test of the whole view.
pub struct Vote {
    pub weight:nat,pub original:bool,pub predicted:spec_fn(nat)->bool,
    pub base:nat,pub length:nat,
}
pub open spec fn votes(test:spec_fn(nat)->bool,n:nat)->nat decreases n {
    if n==0 {0} else {votes(test,(n-1) as nat)+(if test((n-1) as nat) {1nat} else {0nat})}
}
pub open spec fn valid_vote(v:Vote,n:nat)->bool {
    v.base+v.length<=n && forall|i:nat| v.base<=i<v.base+v.length ==> #[trigger] (v.predicted)(i)==v.original
}
proof fn block_votes(v:Vote,n:nat)
    requires valid_vote(v,n),
    ensures votes(v.predicted,n)<=n,
        v.original ==> votes(v.predicted,n)>=v.length,
        !v.original ==> votes(v.predicted,n)+v.length<=n,
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;
        let start=if v.base>k {k} else {v.base};
        let len=if v.base+v.length>k && v.length>0 {(v.length-1) as nat} else {v.length};
        let prev=Vote{base:start,length:len,..v};
        assert(valid_vote(prev,k));
        block_votes(prev,k);
        if v.length>0 && v.base+v.length==n {assert((v.predicted)(k)==v.original);}
    }
}
pub open spec fn weights(rows:Seq<Vote>,n:nat)->(nat,nat,nat,nat) decreases rows.len() {
    if rows.len()==0 {(0,0,0,0)} else {
        let v=rows.last();let (total,common,left,right)=weights(rows.drop_last(),n);
        (total+n*v.weight,common+v.length*v.weight,left+(if v.original {n*v.weight} else {0nat}),
            right+votes(v.predicted,n)*v.weight)
    }
}
// A credit can count matching tickets at arbitrary indices. Aggregation
// uses only their number; the original contiguous-block certificate is
// one sufficient way to establish it.
pub open spec fn count_credit(v:Vote,n:nat)->bool {
    let b=votes(v.predicted,n);
    v.length<=n && b<=n && (if v.original {v.length<=b} else {v.length+b<=n})
}
pub proof fn weighted_test_bound(rows:Seq<Vote>,n:nat)
    requires forall|i:int| 0<=i<rows.len() ==> count_credit(#[trigger] rows[i],n),
    ensures ({
        let (total,common,left,right)=weights(rows,n);
        &&& common<=total
        &&& left+common<=right+total && right+common<=left+total
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.drop_last();let v=rows.last();
        assert(v==rows[rows.len()-1]);
        assert forall|i:int| 0<=i<p.len() implies #[trigger] p[i]==rows[i] by {};
        weighted_test_bound(p,n);
        let a=if v.original {n} else {0nat};
        let b=votes(v.predicted,n);
        assert(a+v.length<=b+n && b+v.length<=a+n);
        assert(v.length*v.weight<=n*v.weight && (a*v.weight)+(v.length*v.weight)<=b*v.weight+n*v.weight
            && b*v.weight+v.length*v.weight<=a*v.weight+n*v.weight) by(nonlinear_arith)
            requires v.length<=n,a+v.length<=b+n,b+v.length<=a+n;
    }
}

pub proof fn test_bound(rows:Seq<Vote>,n:nat)
    requires forall|i:int| 0<=i<rows.len() ==> valid_vote(#[trigger] rows[i],n),
    ensures ({
        let (total,common,left,right)=weights(rows,n);
        &&& common<=total
        &&& left+common<=right+total && right+common<=left+total
    }),
{
    assert forall|i:int| 0<=i<rows.len() implies count_credit(#[trigger] rows[i],n) by {
        block_votes(rows[i],n);
    }
    weighted_test_bound(rows,n);
}

// A single pending instruction can complete between any two observations,
// including after all cuts. No input from the observer distinguishes the
// possible completion indices before they are reported.
pub open spec fn crossing(w:nat,b:nat)->Seq<nat> {
    Seq::new(b,|i:int| if i<w {0nat} else {1nat})
}
pub proof fn distinct_crossing(x:nat,y:nat,b:nat)
    requires x<y<=b,
    ensures crossing(x,b)!=crossing(y,b),
{assert(crossing(x,b)[x as int]==1 && crossing(y,b)[x as int]==0);}

pub open spec fn mass(xs:Seq<(Seq<nat>,nat)>)->nat decreases xs.len() {
    if xs.len()==0 {0} else {mass(xs.drop_last())+xs.last().1}
}
pub open spec fn hits(xs:Seq<(Seq<nat>,nat)>,h:Seq<nat>)->nat decreases xs.len() {
    if xs.len()==0 {0} else {hits(xs.drop_last(),h)+(if xs.last().0==h {xs.last().1} else {0nat})}
}
pub open spec fn sum_hits(xs:Seq<(Seq<nat>,nat)>,b:nat,n:nat)->nat decreases n {
    if n==0 {0} else {sum_hits(xs,b,(n-1) as nat)+hits(xs,crossing((n-1) as nat,b))}
}
proof fn insert_hit(xs:Seq<(Seq<nat>,nat)>,row:(Seq<nat>,nat),b:nat,n:nat)
    requires n<=b+1,
    ensures sum_hits(xs.push(row),b,n)==sum_hits(xs,b,n)+
        (if exists|w:nat| w<n && row.0==#[trigger] crossing(w,b) {row.1} else {0nat}),
    decreases n,
{
    assert(xs.push(row).drop_last() =~= xs);
    if n>0 {
        let k=(n-1) as nat;
        insert_hit(xs,row,b,k);
        if row.0==crossing(k,b) {
            assert forall|w:nat| w<k implies row.0!=#[trigger] crossing(w,b) by {distinct_crossing(w,k,b);}
        }
        if exists|i:nat| i<n && row.0==#[trigger] crossing(i,b) {
            let w=choose|i:nat| i<n && row.0==#[trigger] crossing(i,b);
            if w<k {assert(exists|i:nat| i<k && row.0==#[trigger] crossing(i,b));}
        }
    }
}
proof fn sum_empty(b:nat,n:nat)
    ensures sum_hits(Seq::empty(),b,n)==0,
    decreases n,
{ if n>0 {sum_empty(b,(n-1) as nat);} }

proof fn disjoint_mass(xs:Seq<(Seq<nat>,nat)>,b:nat)
    ensures sum_hits(xs,b,b+1)<=mass(xs),
    decreases xs.len(),
{
    if xs.len()==0 {assert(xs =~= Seq::<(Seq<nat>,nat)>::empty());sum_empty(b,b+1);}
    else {
        let p=xs.drop_last();disjoint_mass(p,b);insert_hit(p,xs.last(),b,b+1);
        assert(xs =~= p.push(xs.last()));
    }
}

proof fn large_hits(xs:Seq<(Seq<nat>,nat)>,b:nat,n:nat)
    requires n<=b+1,
        forall|i:nat| i<n ==> (#[trigger] hits(xs,crossing(i,b)))*(b+1)>mass(xs),
    ensures n>0 ==> sum_hits(xs,b,n)*(b+1)>n*mass(xs),
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;
        large_hits(xs,b,k);
        let last=hits(xs,crossing(k,b));
        assert(last*(b+1)>mass(xs));
        assert(sum_hits(xs,b,n)*(b+1)==sum_hits(xs,b,k)*(b+1)+last*(b+1)) by(nonlinear_arith)
            requires sum_hits(xs,b,n)==sum_hits(xs,b,k)+last;
        assert(n*mass(xs)==k*mass(xs)+mass(xs)) by(nonlinear_arith) requires n==k+1;
    }
}
pub proof fn blind_limit(xs:Seq<(Seq<nat>,nat)>,b:nat)
    ensures exists|i:nat| i<=b && (#[trigger] hits(xs,crossing(i,b)))*(b+1)<=mass(xs),
{
    disjoint_mass(xs,b);
    if !(exists|i:nat| i<=b && (#[trigger] hits(xs,crossing(i,b)))*(b+1)<=mass(xs)) {
        large_hits(xs,b,b+1);
        assert(sum_hits(xs,b,b+1)*(b+1)<=(b+1)*mass(xs)) by(nonlinear_arith)
            requires sum_hits(xs,b,b+1)<=mass(xs);
    }
}

pub enum Phase { Before, Inside, After }

// Public observations that already determine the cumulative count consume
// no ticket bits. Keep the previous uncertain count even after completion.
pub open spec fn uncertain<Q>(h:History<Q,nat>,phase:spec_fn(Q)->Phase)->History<Q,nat>
    decreases h.len(),
{
    if h.len()==0 {Seq::empty()} else {
        let p=uncertain(h.drop_last(),phase);let x=h.last();
        if phase(x.0) is Inside {p.push(x)} else {p}
    }
}
pub open spec fn phased_cap<Q>(end:nat,budget:nat,phase:spec_fn(Q)->Phase)->Capacity<Q,nat> {
    |h:History<Q,nat>| capacity(end,budget)(uncertain(h,phase))
}
pub open spec fn phased_menu<Q>(end:nat,phase:spec_fn(Q)->Phase)->Menu<Q,nat> {
    |h:History<Q,nat>,q:Q| match phase(q) {
        Phase::Before=>seq![0nat],Phase::After=>seq![end],
        Phase::Inside=>all_counts(last_count(uncertain(h,phase)),end),
    }
}
proof fn phased_sum<Q>(h:History<Q,nat>,q:Q,rows:Seq<nat>,end:nat,budget:nat,phase:spec_fn(Q)->Phase)
    requires phase(q) is Inside,
    ensures span(h,q,rows,phased_cap(end,budget,phase))==
        span(uncertain(h,phase),q,rows,capacity(end,budget)),
    decreases rows.len(),
{
    if rows.len()>0 {
        phased_sum(h,q,rows.drop_last(),end,budget,phase);
        let x=(q,rows.last());
        assert(h.push(x).drop_last() =~= h);
    }
}

pub proof fn phase_step<Q>(h:History<Q,nat>,q:Q,r:nat,end:nat,budget:nat,phase:spec_fn(Q)->Phase)
    requires last_count(uncertain(h,phase))<=end,
        match phase(q) {
            Phase::Inside=>uncertain(h,phase).len()<budget && last_count(uncertain(h,phase))<=r<=end,
            Phase::Before=>r==0,
            Phase::After=>r==end,
        },
    ensures ({
        let m=phased_menu(end,phase)(h,q);let c=phased_cap(end,budget,phase);
        &&& m.contains(r) && m.no_duplicates() && span(h,q,m,c)==c(h)
        &&& !(phase(q) is Inside) ==> (c(h.push((q,r)))==c(h) &&
            forall|i:nat| i<c(h) ==> #[trigger] select(h,q,m,c,i)==Some((r,i)))
    }),
{
    let m=phased_menu(end,phase)(h,q);let c=phased_cap(end,budget,phase);
    let prev=uncertain(h,phase);let lo=last_count(prev);
    assert(h.push((q,r)).drop_last() =~= h);
    if phase(q) is Inside {
        phased_sum(h,q,m,end,budget,phase);count_span(prev,q,lo,end,budget);
        assert(m[r-lo]==r);
        assert forall|i:int,j:int| 0<=i<j<m.len() implies #[trigger] m[i]!=#[trigger] m[j] by {};
    } else {
        assert(m.drop_last() =~= Seq::<nat>::empty());
        assert(m.last()==r);
        reveal_with_fuel(span,2);
    }
}

// No budget on the number of public Before and After observations. At an
// Inside observation only the uncertain subsequence consumes capacity.
pub open spec fn phase_path<Q>(h:History<Q,nat>,v:History<Q,nat>,end:nat,budget:nat,
    phase:spec_fn(Q)->Phase)->bool decreases v.len(),
{
    let prev=uncertain(h,phase);
    last_count(prev)<=end && (v.len()==0 || ({
        let (q,r)=v.first();
        &&& match phase(q) {
            Phase::Before=>r==0,
            Phase::After=>r==end,
            Phase::Inside=>prev.len()<budget && last_count(prev)<=r<=end,
        }
        &&& phase_path(h.push((q,r)),v.drop_first(),end,budget,phase)
    }))
}
pub proof fn phase_covered<Q>(h:History<Q,nat>,v:History<Q,nat>,end:nat,budget:nat,phase:spec_fn(Q)->Phase)
    requires phase_path(h,v,end,budget,phase),
    ensures covered(h,v,phased_menu(end,phase),phased_cap(end,budget,phase)),
    decreases v.len(),
{
    if v.len()==0 {
        let prev=uncertain(h,phase);
        positive((end-last_count(prev)) as nat,(budget-prev.len()) as nat);
    } else {
        let (q,r)=v.first();phase_step(h,q,r,end,budget,phase);
        phase_covered(h.push((q,r)),v.drop_first(),end,budget,phase);
    }
}
}
