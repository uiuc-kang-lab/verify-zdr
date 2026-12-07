use vstd::prelude::*;
use crate::{composition::Handler,effects::{self,Error,Io,ServerTransport},server};
#[cfg(verus_keep_ghost)]
use crate::composition::Transport;
#[cfg(verus_keep_ghost)]
pub use crate::interrupted_service_evidence::{actual_read,actual_write,recorded,attempted,reference,sealed,Attempt,Phase};

verus! {
pub struct Data<P:server::Primitives,H:Handler> {
    pub before:H,pub after:H,pub deployment:[[u8;32];4],pub maximum:u32,
    pub events:Seq<effects::Emission<ServerTransport<P>>>,pub result:Result<(),Error>,
    pub tx:Seq<u8>,pub tx_after:Seq<u8>,pub rx:Seq<u8>,pub rx_after:Seq<u8>,
    pub flushes:Seq<Seq<u8>>,pub flushes_after:Seq<Seq<u8>>,
}
pub open spec fn linked<P:server::Primitives,H:Handler>(a:Attempt<ServerTransport<P>>,d:Data<P,H>)->bool {
    let e=a.exchange; let es=d.events;
    &&& es.len()==3 && es[2] is Encrypted && e.deployment==d.deployment
    &&& e.offer==es[0].bytes() && e.transport.transcript()[1]==es[1].bytes()
    &&& e.transport==es[2]->Encrypted_before && e.response_cipher==es[2].bytes() && e.response==es[2]->Encrypted_plaintext
    &&& attempted::<P,H>(a,&d.before,&d.after,d.maximum,d.tx,d.tx_after,d.rx,d.rx_after,d.flushes,d.flushes_after,d.result)
}

pub struct ServiceReturn<P:server::Primitives,H:Handler> {
    report:effects::Report<Result<(),Error>,ServerTransport<P>>, snapshot:Ghost<Data<P,H>>,
}
impl<P:server::Primitives,H:Handler> ServiceReturn<P,H> {
    pub closed spec fn data(&self)->Data<P,H> {self.snapshot@}
    pub open spec fn valid(&self)->bool {
        let d=self.data();let es=d.events;
        &&& es.len()<=3 && effects::permitted_trace(es) && effects::trace_of(d.tx,d.tx_after,es)
        &&& es.len()>0 ==> es[0] is Public && es[0]->Public_kind==effects::PublicKind::Offer
        &&& es.len()>1 ==> es[1] is Public && es[1]->Public_kind==effects::PublicKind::Handshake
        &&& es.len()==3 ==> exists|a:Attempt<ServerTransport<P>>| #[trigger] linked::<P,H>(a,d)
    }
    pub proof fn response_attempt(&self)
        requires self.valid(),self.data().events.len()==3,
        ensures exists|a:Attempt<ServerTransport<P>>| #[trigger] linked::<P,H>(a,self.data()),
    {}
    pub fn into_report(self)->(r:effects::Report<Result<(),Error>,ServerTransport<P>>)
        requires self.represents_report(),
        ensures r.result==self.data().result,r.events@==self.data().events,
    {self.report}
    pub closed spec fn represents_report(&self)->bool {self.report.result==self.data().result && self.report.events@==self.data().events}
}
pub fn serve<I:Io,P:server::Primitives,H:Handler>(io:&mut I,primitives:&mut P,handler:&mut H,
    deployment:&[[u8;32];4],maximum_request:u32,maximum_response:u32,
    offer_buffer:&mut[u8],incoming:&mut[u8],request:&mut[u8],response:&mut[u8],encrypted:&mut[u8])
    ->(s:ServiceReturn<P,H>)
    requires old(handler).ready(),
    ensures s.valid(),s.represents_report(), final(handler).ready(), ({
        let d=s.data();
        &&& d.before==*old(handler) && d.after==*final(handler) && d.deployment==*deployment && d.maximum==maximum_response
        &&& d.tx==old(io).observed() && d.tx_after==final(io).observed() && d.rx==old(io).received() && d.rx_after==final(io).received()
        &&& d.flushes==old(io).flushed() && d.flushes_after==final(io).flushed()
    }),
{
    let report=effects::serve(io,primitives,handler,deployment,maximum_request,maximum_response,offer_buffer,incoming,request,response,encrypted);
    let snapshot=Ghost(Data::<P,H>{before:*old(handler),after:*handler,deployment:*deployment,maximum:maximum_response,
        events:report.events@,result:report.result,tx:old(io).observed(),tx_after:io.observed(),rx:old(io).received(),rx_after:io.received(),
        flushes:old(io).flushed(),flushes_after:io.flushed()});
    proof {
        let d=snapshot@;let es=d.events;
        if es.len()==3 {
            let a=choose|a:Attempt<ServerTransport<P>>| #[trigger] recorded::<P,H>(a,es,*deployment,
                old(handler),handler,maximum_response,old(io).observed(),io.observed(),old(io).received(),io.received(),
                old(io).flushed(),io.flushed(),report.result);
            assert(linked::<P,H>(a,d));
        }
    }
    ServiceReturn{report,snapshot}
}
}
