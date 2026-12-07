//! Native user instructions from the successful connect return to the genuine CALL.
#[path="authenticated_entry_table.rs"]
pub mod table;
use crate::worker_instruction_count::vdso;
use vstd::prelude::*;
verus! {
pub struct Public {pub now:u64,pub cutoff:u64}
pub struct Window {pub input:Public,pub begin:nat,pub end:nat}
pub open spec fn digits(n:nat)->nat decreases n {
    if n<10 {1} else {1+digits(n/10)}
}
pub open spec fn same_second(p:Public)->bool {
    (p.now as nat+1000000000)/1000000000==p.cutoff as nat/1000000000
}
pub open spec fn width(p:Public)->nat {digits(p.cutoff as nat)}
pub open spec fn total(p:Public)->nat {
    let d=width(p);
    (if d<17 {141+11*d} else {139+14*d})+if same_second(p) {3nat} else {0nat}
}
// Successful release-clock call inside the entry schedule. The outer call PC is
// already in total(). A populated glibc slot is assumed to resolve to the
// checked monotonic entry in the measured guest's initial time namespace.
pub const MAPPED_CLOCK:u64=10;
pub const DIRECT_CLOCK:u64=9;
pub open spec fn with_clock(p:Public, t:Option<vdso::Trace>)->nat {
    total(p)+match t {
        None=>DIRECT_CLOCK as nat,
        Some(v)=>MAPPED_CLOCK as nat+vdso::count(v),
    }
}
pub proof fn ordinary_clock(p:Public,s:vdso::Sites)
    ensures ({
        let v=vdso::Trace{sites:s,retries:Seq::empty(),
            finish:vdso::Finish::Fast{sample:vdso::Sample::Tsc{delta:true},carry:0}};
        &&& with_clock(p,None)==total(p)+9
        &&& with_clock(p,Some(v))==total(p)+64+vdso::read(s.tsc)
    })
{ vdso::ordinary(s); }
pub open spec fn valid(w:Window)->bool {
    w.input.now as nat+1000000000<w.input.cutoff && 10<=width(w.input)<=20 && w.begin<=w.end<=total(w.input)
}
pub open spec fn program(p:Public)->Seq<u64> {
    let large=width(p)>=17;
    let prefix=if large {table::prefix_large()} else {table::prefix_small()};
    let body=if large {table::loop_large()} else {table::loop_small()};
    let exit=if large {table::exit_large()} else {table::exit_small()};
    let tail=if same_second(p) {table::tail_same()} else {table::tail_earlier()};
    prefix+Seq::new(body.len()*width(p),|i:int| body[i%(body.len() as int)])+exit+tail
}
pub proof fn extent(p:Public)
    ensures program(p).len()==total(p),
{table::lengths();}
pub open spec fn cost(w:Option<Window>)->nat {
    match w {None=>0,Some(v)=>(v.end-v.begin) as nat}
}
pub open spec fn expected(w:Window)->Seq<u64> {
    program(w.input).subrange(w.begin as int,w.end as int)
}
pub open spec fn address(pc:u64)->bool {
    0xa79e93<=pc<=0xa7a02d || 0xa7eaf0<=pc<0xa7ecb4 || 0xa7ecc0<=pc<0xa7ed66
}
pub proof fn same_class(a:Window,b:Window)
    requires valid(a),valid(b),a.begin==b.begin,a.end==b.end,
        width(a.input)==width(b.input),same_second(a.input)==same_second(b.input),
    ensures expected(a)==expected(b),total(a.input)==total(b.input),
{
    assert(expected(a) =~= expected(b));
}
}
