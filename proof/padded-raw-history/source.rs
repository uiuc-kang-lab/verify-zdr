//! The public physical payload is made directly from the selected source receive.
use vstd::prelude::*;
use confined_boundary::stream::Raw;
use crate::{demand as d,raw_history as h,wire_port::Read};
verus! {
pub open spec fn observation(p:h::Physical)->d::Observation {
    d::Observation::Raw(p.ticket,p.cut,p.demand,p.returned)
}
pub fn read<S:Raw>(lanes:&mut [d::Lane<S>],k:Read)->(out:Option<h::Physical>)
    requires d::roster(old(lanes)@),
    ensures ({
        let o=match out {Some(p)=>observation(p),None=>d::Observation::Idle};
        &&& d::edge(old(lanes)@,final(lanes)@,k,d::Action::Receive,o)
        &&& out matches Some(p) ==> p.ticket==k &&
            (p.returned matches d::RawRow::Bytes(b) ==> final(lanes)@[k.socket as int].received()
                ==old(lanes)@[k.socket as int].received()+b@)
    }),
{
    match d::dispatch(lanes,k,d::Action::Receive){
        d::Observation::Raw(ticket,cut,demand,returned)=>Some(h::Physical{ticket,cut,demand,returned}),
        _=>None,
    }
}
pub proof fn emitted<S:Raw>(z:h::Observer,hist:h::Full,before:Seq<d::Lane<S>>,after:Seq<d::Lane<S>>,p:h::Physical)
    requires d::edge(before,after,p.ticket,d::Action::Receive,observation(p)),
        h::turn(z,hist).0 matches Some((_,_,h::Choice::Receive(k))) && k==p.ticket,
    ensures h::physical(z,hist,before,after,observation(p))==Some(h::row(h::turn(z,hist).0.unwrap().1,p)),
{}
}
