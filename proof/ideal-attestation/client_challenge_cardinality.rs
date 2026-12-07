// Reuse the original proved one-row counting lemma inside its own module.
verus! {
pub proof fn exposure_cardinality(n:nat,s:Seq<nat>)
    ensures hits(n,s)<=s.len(),
{hit_bound(n,s);}
}
