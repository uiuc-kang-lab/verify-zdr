// Checked inside the actual production crate, where Producer::allowed unfolds.
#[cfg(verus_keep_ghost)]
pub mod private_ideal_completion {
use super::*;
use event_scheduler::{SecondReply,application_lane::Digest,flight_sessions::{TrafficOracle,first_read_pool::flight_stream::flight_history::PublicProjection}};
use event_scheduler::private_ports::ideal_port_events::{Ledger,Event};
use confined_boundary::noise_nk::Primitives;

verus! {
pub proof fn logged_model_record<'brand,'model,G:TrafficOracle,P:PublicProjection,H:Digest,X:Primitives,F:FnMut()->bool>(
    ledger:&Ledger<'brand,G,P,H,X,Producer<'model,F>>,i:int)
    where G::Reply:SecondReply,
    requires ledger.valid(),0<=i<ledger.log().len(),
    ensures match ledger.log()[i] {
        Event::Complete(grant,body,record,actual,output,done,limit)=>
            permitted_response(actual.weights(),actual.shape(),seq![1u8]+grant.request_id()+body,output,done,record,limit),
        _=>true,
    },
{
    assert(ledger.log()[i].permitted());
}
}
}
