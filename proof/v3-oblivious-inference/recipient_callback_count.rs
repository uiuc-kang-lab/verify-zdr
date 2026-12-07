//! Instruction-coordinate cuts through the enrolled successful slot callback.
//! The 27,766-instruction ordinary validator is included exactly once.
use vstd::prelude::*;
verus! {
pub const VALIDATOR:u64=27_766;
pub const ARITHMETIC:u64=27_830;
pub const OVERLENGTH:u64=27_833;
pub const ARITHMETIC_OUTER:u64=64;
pub const OVERLENGTH_OUTER:u64=67;
pub enum Fixture { Arithmetic, Overlength }
pub struct Window {pub fixture:Fixture,pub begin:nat,pub end:nat}
pub open spec fn total(f:Fixture)->nat {
    match f {Fixture::Arithmetic=>ARITHMETIC as nat,Fixture::Overlength=>OVERLENGTH as nat}
}
pub open spec fn offset(f:Fixture,n:nat)->nat {if n<total(f) {n} else {total(f)}}
pub open spec fn cost(w:Option<Window>)->nat {
    match w {None=>0,Some(v)=>(offset(v.fixture,v.end)-offset(v.fixture,v.begin)) as nat}
}
pub proof fn consecutive(f:Fixture,a:nat,b:nat,c:nat)
    requires a<=b<=c,
    ensures cost(Some(Window{fixture:f,begin:a,end:b}))+cost(Some(Window{fixture:f,begin:b,end:c}))
        ==cost(Some(Window{fixture:f,begin:a,end:c})),
{}
pub proof fn complete(f:Fixture,end:nat)
    requires end>=total(f),
    ensures cost(Some(Window{fixture:f,begin:0,end}))==
        VALIDATOR as nat+match f {Fixture::Arithmetic=>ARITHMETIC_OUTER as nat,Fixture::Overlength=>OVERLENGTH_OUTER as nat},
{}
}
