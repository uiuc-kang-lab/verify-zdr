//! Exact mass for a test of the ordered call history, including unsuccessful draws.
use crate::{count,tapes::{self as t,Policy,History,Tape}};
use vstd::prelude::*;
verus! {
pub proof fn same_count(p:Policy,h:History,workers:nat,w:nat,test:spec_fn(History)->bool)
    ensures count::accepts(w,2*workers,|v:Tape|test(t::trace(p,h,v,workers,true)))==
        count::accepts(w,2*workers,|v:Tape|test(t::trace(p,h,v,workers,false))),
{
    let n=2*workers;
    let pack=|v:Tape|t::pack(p,h,v,workers);
    let unpack=|v:Tape|t::unpack(p,h,v,workers);
    let ballot=|v:Tape|test(t::trace(p,h,v,workers,false));
    assert forall|v:Tape|count::valid(w,n,v) implies
        count::valid(w,n,#[trigger] pack(v)) && count::valid(w,n,unpack(v)) &&
        unpack(pack(v))==v && pack(unpack(v))==v by {
        t::pack_inverse(p,h,v,workers,w);t::unpack_inverse(p,h,v,workers,w);
    }
    count::reindex(w,n,pack,unpack,ballot);
    let fixed=|v:Tape|test(t::trace(p,h,v,workers,true));
    let composed=|v:Tape|ballot(pack(v));
    assert forall|v:Tape|count::valid(w,n,v) implies #[trigger] fixed(v)==composed(v) by {
        t::compact_trace(p,h,v,workers,Seq::empty());assert(pack(v)+Seq::empty() =~= pack(v));
    }
    count::agree(w,n,fixed,composed);
}
}
