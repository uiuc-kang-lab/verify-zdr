//! Exclusive caller and two inlined-in-the-ledger callee windows, in retirement order.
#[path="genuine_pc_table.rs"]
pub mod table;
#[path="genuine_eof_table.rs"]
pub mod eof_table;
use vstd::prelude::*;
verus! {
pub enum Route { Complete, PrematureEof(bool) } // bool records a release-wait error
pub struct Window {pub route:Route,pub begin:nat,pub end:nat}
pub open spec fn total(route:Route)->nat {
    match route {Route::Complete=>table::TOTAL as nat,Route::PrematureEof(err)=>eof_table::total(err)}
}
pub open spec fn pc(route:Route,i:int)->u64 {
    match route {Route::Complete=>table::pc(i),Route::PrematureEof(err)=>eof_table::pc(err,i)}
}
pub open spec fn after_call(route:Route,site:u64)->Option<nat> {
    match route {Route::Complete=>table::after_call(site),
        Route::PrematureEof(_)=>if site==0xa79388 {Some(35)} else {None}}
}
pub open spec fn valid(w:Window)->bool {w.begin<=w.end<=total(w.route)}
pub open spec fn cost(w:Option<Window>)->nat {
    match w {None=>0,Some(x)=>(x.end-x.begin) as nat}
}
pub open spec fn expected(w:Window)->Seq<u64> {
    Seq::new(cost(Some(w)),|i:int| pc(w.route,w.begin+i))
}
pub open spec fn drop_pc(pc:u64)->bool {0xa7e190<=pc<0xa7e294}
pub open spec fn mask_pc(pc:u64)->bool {0xa839b0<=pc<0xa83f2f}
// The immediate return PC at [rsp] distinguishes the same destructor body
// used to discard incomplete input from the normal caller's wipe.
pub open spec fn address(pc:u64,ret:Option<u64>)->bool {
    0xa79270<=pc<0xa79a34 || (drop_pc(pc) && ret==Some(0xa7956d))
        || (mask_pc(pc) && ret==Some(0xa79603))
}
pub open spec fn reader_drop(pc:u64,ret:Option<u64>)->bool {drop_pc(pc) && ret==Some(0xa77b77)}
pub proof fn split(route:Route,a:nat,b:nat,c:nat)
    requires a<=b<=c<=total(route),
    ensures ({
        let left=Window{route,begin:a,end:b};let right=Window{route,begin:b,end:c};let full=Window{route,begin:a,end:c};
        &&& expected(left)+expected(right)==expected(full)
        &&& cost(Some(left))+cost(Some(right))==cost(Some(full))
    }),
{
    let l=expected(Window{route,begin:a,end:b});
    let r=expected(Window{route,begin:b,end:c});
    let f=expected(Window{route,begin:a,end:c});
    assert(l+r =~= f);
}
// A live outer call frame identifies the last projected caller instruction
// when the callee has retired no PCs in these three audited ranges.
pub proof fn known_call(w:Window,site:u64)
    requires valid(w),w.begin<w.end,expected(w).last()==site,after_call(w.route,site).is_some(),
    ensures w.end==after_call(w.route,site).unwrap(),
{
    assert(expected(w).last()==expected(w)[w.end-w.begin-1]);
    assert(pc(w.route,w.end-1)==site);
    match w.route {
        Route::Complete=>table::locate(w.end-1,site),
        Route::PrematureEof(err)=>eof_table::locate_read(err,w.end-1),
    }
}
pub proof fn shared_before_read(route:Route,i:int)
    requires 0<=i<35,
    ensures pc(route,i)==table::pc(i),
{
    if let Route::PrematureEof(err)=route {eof_table::before_read(err,i);}
}
pub proof fn common_read_prefix(left:Route,right:Route,begin:nat,end:nat)
    requires begin<=end<=35,
    ensures expected(Window{route:left,begin,end})==expected(Window{route:right,begin,end}),
{
    let a=expected(Window{route:left,begin,end});
    let b=expected(Window{route:right,begin,end});
    assert forall|i:int| 0<=i<a.len() implies (#[trigger] a[i])==b[i] by {
        shared_before_read(left,begin+i);
        shared_before_read(right,begin+i);
    }
    assert(a =~= b);
}
// Offset d is the number of wipe instructions already retired, before the
// current instruction. RCX (first wipe) or RAX (second) starts at zero.
// The fifth instruction advances the byte offset after four byte stores.
pub open spec fn byte_counter(d:nat)->nat decreases d {
    if d==0 {0} else {byte_counter((d-1) as nat)+if (d-1)%7==4 {4nat} else {0nat}}
}
pub proof fn counter_value(d:nat)
    ensures byte_counter(d)==4*(d/7)+if d%7>=5 {4nat} else {0nat},
    decreases d,
{
    if d>0 {counter_value((d-1) as nat);}
}
pub proof fn at_wipe(w:Window,second:bool,phase:int)
    requires valid(w),w.route is Complete,w.begin<w.end,0<=phase<7,
        expected(w).last()==table::wipe_pc(second,phase),
    ensures ({
        let d=w.end-1-table::wipe_head(second);
        &&& 0<=d<1841 && d%7==phase
        &&& w.end==1+table::wipe_head(second)+7*(d/7)+phase
        &&& 0<=d/7<=262
    }),
{
    assert(expected(w).last()==expected(w)[w.end-w.begin-1]);
    table::locate_wipe(w.end-1,second,phase);
}
pub proof fn at_sampled_wipe(w:Window,second:bool,phase:int,register:u64)
    requires valid(w),w.route is Complete,w.begin<w.end,0<=phase<7,
        expected(w).last()==table::wipe_pc(second,phase),
        register==byte_counter((w.end-1-table::wipe_head(second)) as nat),
    ensures ({
        let byte=register as int-if phase>=5 {4int} else {0int};
        &&& 0<=byte<=1048 && byte%4==0
        &&& w.end==table::wipe_head(second)+7*(byte/4)+phase+1
    }),
{
    at_wipe(w,second,phase);
    counter_value((w.end-1-table::wipe_head(second)) as nat);
}
pub proof fn complete(route:Route)
    ensures cost(Some(Window{route,begin:0,end:total(route)}))==match route {
        Route::Complete=>4694+66+222,Route::PrematureEof(false)=>1916,Route::PrematureEof(true)=>1927,
    },
{}
}
