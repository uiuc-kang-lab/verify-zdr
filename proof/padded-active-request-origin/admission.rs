//! The checked dynamic planner on a reached active service invocation.
use vstd::prelude::*;
use confined_boundary::packet_game;
use endpoint_origin::{coverage as cov,packet_events as cv,request_origin as o};
use crate::{actors,addressed,interleaved as d,joint as g,timed};
verus! {
pub proof fn response<B,C>(z:d::Setup<B,C>,u:d::State<B,C>,input:g::Bytes,act:timed::Action<actors::Command>,
    i:nat,h:Seq<o::Occurrence>,j:int,s:o::Sent,r:o::Released,result:d::ResultRecord,fd:cov::Digest)
    requires i<u.seats.len(),i<z.idx.len(),act !is Halt,!(act matches timed::Action::Ordinary(crate::schedule::Action::NextLaunch)),
        u.seats[i as int].phase is Response,z.idx[i as int].socket==i,
        s.addr().0==z.idx[i as int].attempt,s.addr().1==z.idx[i as int].context,s.addr().2==i,r.addr()==s.addr(),
        0<=j<h.len(),h[j] matches o::Occurrence::Approved(x) && x==s,
        o::layout(s.fields(),s.bytes()),o::layout(r.fields(),r.record()),
        u.seats[i as int].request==Some(s.bytes()),u.seats[i as int].view.traffic.is_some(),
        u.seats[i as int].view.traffic.unwrap().0==Some(packet_game::packet_frame(s.fields().ciphertext)),
        (z.route)(d::phases(u),g::host_history(u.history),act)==d::Job::Response(i,Some(packet_game::packet_frame(r.fields().ciphertext))),
        ({let k=addressed::key(z.idx[i as int]);!u.app.queue.0.0.used.contains(k) && !u.app.queue.0.0.awaiting_receipt.contains_key(k)
            && !u.app.queue.0.0.parked.contains_key(k) && !u.app.queue.1.contains_key(k)}),
        (z.handler)(z.idx[i as int],r.record().skip(9))==Some(result),d::response_ok(r.record(),result),
    ensures (d::plan(z,u,input,act)==d::Plan::Response(i,Some(result)) && s.bytes()==r.record()) ||
        (exists|k:int|0<=k<h.len() && k!=j && o::matching(#[trigger] o::event(h[k]),r)) ||
        !cv::counts(cv::Query::ResponderReceives,o::prefix(h).push(o::opened(r)),fd),
{
    o::at_seat(h,j,s,r,fd);
    if s.fields()==r.fields() && s.bytes()==r.record(){
        assert(d::plan(z,u,input,act)==d::Plan::Response(i,Some(result)));
    }
}
}
