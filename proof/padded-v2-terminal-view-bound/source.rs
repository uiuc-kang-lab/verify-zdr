//! Carry the all-test bound to the original absence scorer in each arm.
use crate::{absence, adaptive_law as law, application as app, envelope as host, silent_stop as silent};
use vstd::prelude::*;

verus! {

pub type Missing<S,A,H,E> = law::Missing<S,host::Round<A,H,E>>;

pub open spec fn original<S,C,A,H,E>(table: silent::Table<S,A,H,E>, state:S,
    policy: host::Policy<C,A,H>, tape:C, initial:host::History<A,H,E>,
    test:host::Test<C,A,H,E>, missing:Missing<S,A,H,E>, width:nat, depth:nat) -> nat
{
    law::votes(silent::world(table,policy,tape), state, host::stop(policy,tape),
        |h| test(tape,h),missing,initial,width,depth)
}

pub open spec fn qualifies<L,R,C,A,H,E>(rows:Seq<host::Setup<L,R,C>>, left:silent::Table<L,A,H,E>,
    right:silent::Table<R,A,H,E>, policy:host::Policy<C,A,H>, initial:host::History<A,H,E>,
    test:host::Test<C,A,H,E>, lm:Missing<L,A,H,E>, rm:Missing<R,A,H,E>, depth:nat) -> bool
{
    forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).weight > 0 ==> {
        let r = rows[i];
        &&& absence::compatible(left,r.left,policy,r.tape,initial,test,lm,depth)
        &&& absence::compatible(right,r.right,policy,r.tape,initial,test,rm,depth)
    }
}

pub open spec fn bounded<L,R,C,A,H,E>(rows:Seq<host::Setup<L,R,C>>, left:silent::Table<L,A,H,E>,
    right:silent::Table<R,A,H,E>, policy:host::Policy<C,A,H>, initial:host::History<A,H,E>,
    test:host::Test<C,A,H,E>, lm:Missing<L,A,H,E>, rm:Missing<R,A,H,E>, width:nat, depth:nat,
    bound:nat) -> bool
{
    let weight = |r:host::Setup<L,R,C>| r.weight;
    let a = host::weighted(rows,weight,|r:host::Setup<L,R,C>|
        original(left,r.left,policy,r.tape,initial,test,lm,width,depth));
    let b = host::weighted(rows,weight,|r:host::Setup<L,R,C>|
        original(right,r.right,policy,r.tape,initial,test,rm,width,depth));
    a <= b+bound && b <= a+bound
}

proof fn transfer<Row>(rows:Seq<Row>, weight:spec_fn(Row)->nat, a:spec_fn(Row)->nat, b:spec_fn(Row)->nat)
    requires forall|i:int| 0 <= i < rows.len() && weight(#[trigger] rows[i]) > 0 ==> a(rows[i]) == b(rows[i]),
    ensures host::weighted(rows,weight,a) == host::weighted(rows,weight,b),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        assert forall|i:int| 0 <= i < prefix.len() && weight(#[trigger] prefix[i]) > 0
            implies a(prefix[i]) == b(prefix[i]) by { assert(prefix[i] == rows[i]); }
        transfer(prefix,weight,a,b);
        let r = rows.last();
        assert(r == rows[rows.len()-1]);
        if weight(r) > 0 { assert(a(r) == b(r)); }
        else { assert(weight(r) == 0); }
        assert(weight(r)*a(r) == weight(r)*b(r));
        reveal(law::sum);
    }
}

pub proof fn all_original_tests<L,R,C,A,H,E>(rows:Seq<host::Setup<L,R,C>>, left:silent::Table<L,A,H,E>,
    right:silent::Table<R,A,H,E>, policy:host::Policy<C,A,H>, initial:host::History<A,H,E>,
    width:nat, depth:nat, bound:nat)
    requires width > 0, app::widths(left,width), app::widths(right,width),
        app::cost(rows,left,right,policy,initial,width,depth) <= bound,
    ensures forall|test:host::Test<C,A,H,E>, lm:Missing<L,A,H,E>, rm:Missing<R,A,H,E>|
        qualifies(rows,left,right,policy,initial,test,lm,rm,depth) ==>
            #[trigger] bounded(rows,left,right,policy,initial,test,lm,rm,width,depth,bound),
{
    app::all_journal_tests(rows,left,right,policy,initial,width,depth,bound);
    assert forall|test:host::Test<C,A,H,E>, lm:Missing<L,A,H,E>, rm:Missing<R,A,H,E>|
        qualifies(rows,left,right,policy,initial,test,lm,rm,depth) implies
            #[trigger] bounded(rows,left,right,policy,initial,test,lm,rm,width,depth,bound) by {
        let weight = |r:host::Setup<L,R,C>| r.weight;
        let a = |r:host::Setup<L,R,C>| original(left,r.left,policy,r.tape,initial,test,lm,width,depth);
        let b = |r:host::Setup<L,R,C>| original(right,r.right,policy,r.tape,initial,test,rm,width,depth);
        let x = |r:host::Setup<L,R,C>| app::count(left,r.left,policy,r.tape,initial,test,width,depth);
        let y = |r:host::Setup<L,R,C>| app::count(right,r.right,policy,r.tape,initial,test,width,depth);
        assert forall|i:int| 0 <= i < rows.len() && weight(#[trigger] rows[i]) > 0 implies
            a(rows[i]) == x(rows[i]) && b(rows[i]) == y(rows[i]) by {
            let r = rows[i];
            absence::original_arm(left,r.left,policy,r.tape,initial,test,lm,width,depth);
            absence::original_arm(right,r.right,policy,r.tape,initial,test,rm,width,depth);
        }
        transfer(rows,weight,a,x);
        transfer(rows,weight,b,y);
        assert(app::within(rows,left,right,policy,initial,width,depth,test,bound));
    }
}

} // verus!
