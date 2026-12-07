// Receive, process, write and confirm on one issued session.
use confined_boundary::effects::{self as service_effects,Io as ServiceIo,Hash as ReceiptHash};
use crate::{confirmed,fixed_read};
verus! {
pub enum ServiceResult { Capacity, ShortRead, Refused, Sent(confirmed::Result) }

impl<P:Primitives> Ready<P> {
    pub fn serve<H:handler_composition::Handler,I:ServiceIo,D:ReceiptHash>(self,io:&mut I,handler:&mut H,
        input:&mut[u8],rx:&mut[u8],request:&mut[u8],response:&mut[u8],tx:&mut[u8],wire:&mut[u8])->(end:ServiceResult)
        requires old(handler).ready(),
        ensures final(handler).ready(),
            op::zero(final(rx)@) && op::zero(final(tx)@) && op::zero(final(request)@) && op::zero(final(response)@),
            match end {
                ServiceResult::Capacity=>final(io).received()==old(io).received(),
                ServiceResult::ShortRead=>fixed_read::consumed(old(io).received(),final(io).received(),final(input)@,false)
                    && final(input).len()==self.request_limit()+33,
                ServiceResult::Refused=>final(io).received()==old(io).received()+final(input)@,
                ServiceResult::Sent(status)=>{
                    let inbound=old(io).received()+final(input)@;
                    &&& final(input).len()==self.request_limit()+33
                    &&& match status {
                        confirmed::Result::SealRejected=>final(io).observed()==old(io).observed() && final(io).received()==inbound,
                        confirmed::Result::WriteFailed=>service_effects::extension(old(io).observed(),final(io).observed(),final(wire)@)
                            && final(io).received()==inbound,
                        confirmed::Result::ReceiptRejected=>final(io).observed()==old(io).observed()+final(wire)@,
                        confirmed::Result::Confirmed=>final(io).observed()==old(io).observed()+final(wire)@
                            && final(io).received()==inbound+service_effects::frame(D::digest(final(wire)@.skip(4))@),
                    }
                    &&& final(handler).calls().len()==old(handler).calls().len()+1
                    &&& status!=confirmed::Result::SealRejected ==> ({
                        let e=final(handler).calls().last();
                        exists|s:Pending<P>,record:Seq<u8>| {
                            let m=s.opened_record();
                            let p=s.transport().received().last();
                            &&& s.transport().session()==self.transport().session()
                            &&& s.transport().transcript()==self.transport().transcript()
                            &&& s.response_limit()==self.response_limit()
                            &&& P::open_model(self.transport().receive_key(),0,Seq::empty(),final(input)@.skip(4))==Some(p)
                            &&& p.subrange(4,4+m.len() as int)==m && e.0==m.skip(9)
                            &&& old(handler).allowed(e.0,e.1,e.2)
                            &&& handler_composition::response_for(m,e.1,e.2,record,self.response_limit() as usize)
                            &&& #[trigger] confirmed::issued_frame(s,record,final(wire)@)
                        }
                    })
                }
            },
            !(end is Sent) ==> final(io).observed()==old(io).observed() && final(handler).calls()==old(handler).calls()
                && op::zero(final(wire)@),
    {
        handler_composition::clear(rx); handler_composition::clear(request); handler_composition::clear(response);
        handler_composition::clear(tx); handler_composition::clear(wire);
        if self.request_cap>61440 || input.len()!=self.request_cap as usize+33 { return ServiceResult::Capacity; }
        if !fixed_read::read(io,input) { return ServiceResult::ShortRead; }
        let Some((pending,n))=self.process(handler,input,rx,request,response) else { return ServiceResult::Refused; };
        let ghost state=pending; let ghost record=response@.take(n as int);
        let status=confirmed::respond::<P,I,D>(pending,io,&response[..n],tx,wire);
        handler_composition::clear(response);
        proof {
            assert(state.opened_record().skip(9) =~= state.opened_record().subrange(9,state.opened_record().len() as int));
            if status!=confirmed::Result::SealRejected {assert(confirmed::issued_frame(state,record,wire@));}
        }
        ServiceResult::Sent(status)
    }
}
}
