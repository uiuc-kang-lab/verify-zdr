use vstd::prelude::*;
use crate::public_key_sampling as curve;

verus! {

pub type Public = spec_fn(Seq<u8>)->Seq<u8>;

pub open spec fn drawn(public:Public,i:nat)->Seq<u8> {
    public(curve::encode(i))
}

pub open spec fn tickets(yes:spec_fn(nat)->bool,n:nat)->nat decreases n {
    if n==0 { 0 } else { let i=(n-1) as nat;
        tickets(yes,i)+if yes(i) {1nat} else {0nat} }
}

proof fn singleton(yes:spec_fn(nat)->bool, a:nat,b:nat,n:nat)
    requires forall|i:nat| i<n && #[trigger] yes(i) ==> i==a || i==b,
    ensures tickets(yes,n) <= (if a<n {1nat} else {0nat}) + (if b<n {1nat} else {0nat}),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        singleton(yes,a,b,i);
        if yes(i) { assert(i==a || i==b); }
    }
}

pub proof fn arbitrary_encoding(public:Public,key:Seq<u8>,n:nat)
    requires curve::standard_quotient(public), n<=curve::alphabet(),
    ensures tickets(|i:nat| drawn(public,i)==key,n)<=2,
{
    let yes=|i:nat| drawn(public,i)==key;
    if exists|i:nat| i<n && #[trigger] yes(i) {
        let a=choose|i:nat| i<n && #[trigger] yes(i);
        let b=(curve::offset()-a) as nat;
        assert forall|i:nat| i<n && #[trigger] yes(i) implies i==a || i==b by {
            assert(public(curve::encode(i))==public(curve::encode(a)));
            curve::classify(i,a);
        }
        singleton(yes,a,b,n);
    } else {
        singleton(yes,n,n,n);
    }
}

pub open spec fn hit(public:Public,bank:Seq<Seq<u8>>,i:nat)->bool {
    bank.contains(drawn(public,i))
}

proof fn append_bound(public:Public,bank:Seq<Seq<u8>>,n:nat)
    requires bank.len()>0,
    ensures tickets(|i:nat| hit(public,bank,i),n)
            <= tickets(|i:nat| hit(public,bank.drop_last(),i),n)
               + tickets(|i:nat| drawn(public,i)==bank.last(),n),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        append_bound(public,bank,i);
        if hit(public,bank,i) {
            let j=choose|j:int| 0<=j<bank.len() && bank[j]==drawn(public,i);
            if j<bank.len()-1 { assert(bank.drop_last()[j]==bank[j]); }
            else { assert(bank.last()==drawn(public,i)); }
        }
    }
}

pub proof fn archive_bound(public:Public,bank:Seq<Seq<u8>>,n:nat)
    requires curve::standard_quotient(public), n<=curve::alphabet(),
    ensures tickets(|i:nat| hit(public,bank,i),n)<=2*bank.len(),
    decreases bank.len(),
{
    if bank.len()>0 {
        append_bound(public,bank,n);
        arbitrary_encoding(public,bank.last(),n);
        archive_bound(public,bank.drop_last(),n);
    } else { singleton(|i:nat| hit(public,bank,i),n,n,n); }
}
}
