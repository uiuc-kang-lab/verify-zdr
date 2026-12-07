// The number of left/right byte pairs the source loop inspects.
verus! {
pub open spec fn first_difference(a:Seq<u8>,b:Seq<u8>,i:int)->bool {
    0<=i<a.len() && a[i]!=b[i] && forall|j:int| 0<=j<i ==> a[j]==b[j]
}
pub open spec fn compared_pairs(a:Seq<u8>,b:Seq<u8>)->nat {
    if a.len()!=b.len() {0} else if a==b {a.len()} else {
        let i=choose|k:int| first_difference(a,b,k);
        (i+1) as nat
    }
}
proof fn first_comparison_count(a:Seq<u8>,b:Seq<u8>,i:int)
    requires a.len()==b.len(),first_difference(a,b,i),
    ensures compared_pairs(a,b)==i+1,
{
    let k=choose|k:int| first_difference(a,b,k);
    assert(exists|j:int| first_difference(a,b,j));
    assert(first_difference(a,b,k));
    if i<k {assert(a[i]==b[i]);}
    if k<i {assert(a[k]==b[k]);}
}
proof fn find_first_mismatch(a:Seq<u8>,b:Seq<u8>,i:int)
    requires 0<=i<a.len(),a.len()==b.len(),a[i]!=b[i],
    ensures exists|k:int| first_difference(a,b,k),
    decreases i,
{
    if !(forall|j:int| 0<=j<i ==> a[j]==b[j]) {
        let j=choose|j:int| 0<=j<i && a[j]!=b[j];
        find_first_mismatch(a,b,j);
    } else {assert(first_difference(a,b,i));}
}
pub proof fn compared_pairs_bound(a:Seq<u8>,b:Seq<u8>)
    ensures compared_pairs(a,b)<=b.len(),
{
    if a!=b && a.len()==b.len() {
        let i=choose|k:int| 0<=k<a.len() && a[k]!=b[k];
        if !(exists|k:int| 0<=k<a.len() && a[k]!=b[k]) {assert(a =~= b);}
        assert(0<=i<a.len() && a[i]!=b[i]);
        find_first_mismatch(a,b,i);
        let k=choose|k:int| first_difference(a,b,k);
        assert(first_difference(a,b,k));
    }
}
}
