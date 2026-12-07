// Included in the stopped-epoch custody article. Each unit denotes an equal-sized
// piece of physical backing. First and next use the same physical identity space.
use vstd::set_lib::{lemma_len_subset, lemma_set_disjoint_lens};

spec fn old_key(backing:int,domain:int,generation:nat)->Key {
    Key { backing, domain, generation }
}

proof fn partition(pool:Set<int>,selected:Set<int>)
    ensures pool.len()==pool.intersect(selected).len()+pool.difference(selected).len(),
{
    let both=pool.intersect(selected);
    let rest=pool.difference(selected);
    assert(both.disjoint(rest));
    assert(both.union(rest) =~= pool);
    lemma_set_disjoint_lens(both,rest);
}

// The new pool may have changed identity between samples. An upper bound on
// incoming identities is independent evidence, not a consequence of pool size.
proof fn reused_capacity(old_pool:Set<int>,new_pool:Set<int>,first:Set<int>,next:Set<int>,churn:nat)
    requires first.subset_of(old_pool), next.subset_of(new_pool),
        new_pool.difference(old_pool).len()<=churn,
    ensures next.len() <= next.intersect(first).len()+old_pool.difference(first).len()+churn,
        next.intersect(first).len()<=first.len(),
{
    partition(next,first);
    let missing=next.difference(first);
    partition(missing,old_pool);
    lemma_len_subset(missing.intersect(old_pool),old_pool.difference(first));
    lemma_len_subset(missing.difference(old_pool),new_pool.difference(old_pool));
    lemma_len_subset(next.intersect(first),first);
}

spec fn released_by(rows:Map<Key,Row>,first:Set<int>,domain:int,generation:nat)->Set<int> {
    first.filter(|b:int| rows.dom().contains(old_key(b,domain,generation))
        && !rows[old_key(b,domain,generation)].held)
}

proof fn second_grant(cs:Seq<Control>,rs:Seq<Map<Key,Row>>,es:Seq<Event>,cut:nat,
    old_pool:Set<int>,new_pool:Set<int>,first:Set<int>,next:Set<int>,domain:int,generation:nat,churn:nat)
    requires admitted(cs,rs,es), cut<=es.len(),
        forall|b:int| first.contains(b) ==> rs[0].dom().contains(#[trigger] old_key(b,domain,generation)),
        first==old_pool,next==new_pool,new_pool.difference(old_pool).len()<=churn,
    ensures ({
        let reused=next.intersect(first);
        let verified=released_by(rs[cut as int],first,domain,generation);
        let qualified=reused.intersect(verified);
        let missing=reused.difference(verified);
        &&& next.len()<=qualified.len()+missing.len()+churn
        &&& missing.len()<=first.difference(verified).len()
        &&& forall|b:int| qualified.contains(b) ==> {
            let k=#[trigger] old_key(b,domain,generation);
            let r=rs[es.len() as int][k];
            !r.held && !r.dirty && drained(r) && r==rs[cut as int][k]
        }
    }),
{
    reused_capacity(old_pool,new_pool,first,next,churn);
    assert(old_pool.difference(first) =~= Set::<int>::empty());
    let reused=next.intersect(first);
    let verified=released_by(rs[cut as int],first,domain,generation);
    partition(reused,verified);
    lemma_len_subset(reused.difference(verified), first.difference(verified));
    assert forall|b:int| reused.intersect(verified).contains(b) implies {
        let k=#[trigger] old_key(b,domain,generation);
        let r=rs[es.len() as int][k];
        !r.held && !r.dirty && drained(r) && r==rs[cut as int][k]
    } by {
        let k=old_key(b,domain,generation);
        assert(first.contains(b) && verified.contains(b));
        permanently_released(cs,rs,es,k,cut,es.len());
    }
}

proof fn observed_mib(small:Set<int>,large:Set<int>,new_small:Set<int>,new_large:Set<int>,
    churn_small:nat,churn_large:nat)
    requires new_small.len()==262,new_large.len()==4,
        new_small.difference(small).len()<=churn_small,
        new_large.difference(large).len()<=churn_large,
    ensures 4620 <= 2*new_small.intersect(small).len()+1024*new_large.intersect(large).len()
        +2*churn_small+1024*churn_large,
{
    reused_capacity(small,new_small,small,new_small,churn_small);
    reused_capacity(large,new_large,large,new_large,churn_large);
    assert(small.difference(small) =~= Set::<int>::empty());
    assert(large.difference(large) =~= Set::<int>::empty());
}
