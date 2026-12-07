// The verification driver appends this specialization to the staged V3 producer
// so the concrete Handler::allowed definition is available to the proof.
use confined_boundary::{composition, confirmed, effects, issued, noise_nk::Primitives};
#[cfg(verus_keep_ghost)]
use confined_boundary::composition::Transport;

verus! {
// Preserves the exact bytes of the authenticated application request, the reached
// pre-call model, and the genuine response relation including cancellation.
pub open spec fn v3_encoded(weights:Seq<f32>,request:Seq<u8>,record:Seq<u8>)->bool {
    &&& confined_boundary::records::response_valid(record,request.subrange(1,9),16)
    &&& if record[9]==0 {
        record.len()==26 && exists|stop:bool| #[trigger] wire::genuine(weights,request.skip(9),record.skip(10),stop)
    } else {record[9]==1 && record.len()==10}
}

proof fn encoded_invocation(weights:Seq<f32>,request:Seq<u8>,output:Seq<u8>,c:Completion,record:Seq<u8>)
    requires permitted(weights,request.skip(9),output,c), composition::response_for(request,output,c,record,16),
    ensures v3_encoded(weights,request,record),
        (record[9]==0)==(request.skip(9).len()==wire::REQUEST_BYTES && output.len()==16),
        record[9]==0 ==> record.skip(10)==output && c==Completion::Complete(16),
{
    if request.skip(9).len()==wire::REQUEST_BYTES && output.len()==16 {
        assert(output.subrange(0,16) =~= output);
        assert(record.skip(10) =~= output);
    }
}

pub fn process_v3<P:Primitives,F:FnMut()->bool>(ready:issued::Ready<P>,producer:&mut Producer<'_,F>,
    input:&[u8],rx:&mut[u8],request:&mut[u8],response:&mut[u8])->(out:Option<(issued::Pending<P>,usize)>)
    requires old(producer).ready(),ready.response_limit()==16,
    ensures final(producer).ready(), confined_boundary::operations::zero(final(request)@),
        confined_boundary::operations::zero(final(rx)@),
        out.is_none() ==> final(producer).calls()==old(producer).calls() && confined_boundary::operations::zero(final(response)@),
        out matches Some((s,n)) ==> {
            let req=s.opened_record(); let record=final(response)@.take(n as int); let event=final(producer).calls().last();
            let plain=s.transport().received().last();
            &&& s.valid() && s.response_limit()==16 && n<=final(response).len()
            &&& s.transport().session()==ready.transport().session() && s.transport().transcript()==ready.transport().transcript()
            &&& s.transport().endpoint()==ready.transport().endpoint() && s.identifier()@==req.subrange(1,9)
            &&& P::open_model(ready.transport().receive_key(),0,Seq::empty(),input@.skip(4))==Some(plain)
            &&& plain.subrange(4,4+req.len() as int)==req
            &&& final(producer).calls()==old(producer).calls().push(event) && event.0==req.skip(9) && event.1.len()==16
            &&& v3_encoded(old(producer).weights(),req,record)
            &&& (record[9]==0)==(req.skip(9).len()==wire::REQUEST_BYTES)
            &&& record[9]==0 ==> record.skip(10)==event.1 && event.2==Completion::Complete(16)
            &&& confined_boundary::operations::zero(final(response)@.skip(n as int))
        },
{
    let out=ready.process(producer,input,rx,request,response);
    proof {
        let ghost outcome=out;
        if let Some((s,n))=outcome {
            let req=s.opened_record(); let e=producer.calls().last(); let record=response@.take(n as int);
            assert(req.skip(9) =~= req.subrange(9,req.len() as int));
            encoded_invocation(old(producer).weights(),req,e.1,e.2,record);
            if record[9]==0 {assert(record.skip(10) =~= e.1);}
        }
    }
    out
}

pub fn serve_v3<P:Primitives,F:FnMut()->bool,I:effects::Io,D:effects::Hash>(ready:issued::Ready<P>,
    io:&mut I,producer:&mut Producer<'_,F>,input:&mut[u8],rx:&mut[u8],request:&mut[u8],
    response:&mut[u8],tx:&mut[u8],wire:&mut[u8])->(end:issued::ServiceResult)
    requires old(producer).ready(),ready.response_limit()==16,
    ensures final(producer).ready(),confined_boundary::operations::zero(final(rx)@),
        confined_boundary::operations::zero(final(tx)@),confined_boundary::operations::zero(final(request)@),
        confined_boundary::operations::zero(final(response)@),
        (end matches issued::ServiceResult::Sent(confirmed::Result::Confirmed)) ==
            (final(io).received()==old(io).received()+final(input)@+
                effects::frame(D::digest(final(wire)@.skip(4))@)),
        final(io).received().len()<=old(io).received().len()+final(input).len()+36,
        !(end is Sent) ==> final(producer).calls()==old(producer).calls() &&
            final(io).observed()==old(io).observed() && confined_boundary::operations::zero(final(wire)@),
        end is Capacity ==> final(io).received()==old(io).received(),
        end is ShortRead ==> confined_boundary::fixed_read::consumed(old(io).received(),final(io).received(),final(input)@,false),
        end is Refused ==> final(io).received()==old(io).received()+final(input)@,
        end matches issued::ServiceResult::Sent(status) ==> {
        &&& final(producer).calls().len()==old(producer).calls().len()+1
        &&& status!=confirmed::Result::SealRejected ==> exists|s:issued::Pending<P>,record:Seq<u8>| {
            let m=s.opened_record(); let p=s.transport().received().last();
            &&& s.transport().session()==ready.transport().session() && s.transport().transcript()==ready.transport().transcript()
            &&& s.response_limit()==16 && P::open_model(ready.transport().receive_key(),0,Seq::empty(),final(input)@.skip(4))==Some(p)
            &&& p.subrange(4,4+m.len() as int)==m && final(producer).calls().last().0==m.skip(9)
            &&& v3_encoded(old(producer).weights(),m,record)
            &&& (record[9]==0)==(m.skip(9).len()==wire::REQUEST_BYTES)
            &&& record[9]==0 ==> record.skip(10)==final(producer).calls().last().1
                && final(producer).calls().last().2==Completion::Complete(16)
            &&& #[trigger] confirmed::issued_frame(s,record,final(wire)@)
        }
        &&& status==confirmed::Result::SealRejected ==> final(io).observed()==old(io).observed() &&
            final(io).received()==old(io).received()+final(input)@ && confined_boundary::operations::zero(final(wire)@)
        &&& status==confirmed::Result::WriteFailed ==> effects::extension(old(io).observed(),final(io).observed(),final(wire)@)
            && final(io).received()==old(io).received()+final(input)@
        &&& (status==confirmed::Result::ReceiptRejected || status==confirmed::Result::Confirmed) ==> ({
            let inbound=old(io).received()+final(input)@;
            let receipt=effects::frame(D::digest(final(wire)@.skip(4))@);
            &&& final(io).observed()==old(io).observed()+final(wire)@
            &&& inbound.is_prefix_of(final(io).received()) && final(io).received().len()<=inbound.len()+36
            &&& (status==confirmed::Result::Confirmed)==(final(io).received()==inbound+receipt)
        })
    },
{
    let end=ready.serve::<_,_,D>(io,producer,input,rx,request,response,tx,wire);
    proof {
        let ghost outcome=end;
        if let issued::ServiceResult::Sent(status)=outcome {
            if status==confirmed::Result::Confirmed {
                let inbound=old(io).received()+input@;
                let digest=effects::frame(D::digest(wire@.skip(4))@);
                assert((inbound+digest).take(inbound.len() as int) =~= inbound);
            }
            if status!=confirmed::Result::SealRejected {
                let e=producer.calls().last();
                let (s,record)=choose|s:issued::Pending<P>,record:Seq<u8>| {
                    let m=s.opened_record(); let p=s.transport().received().last();
                    &&& s.transport().session()==ready.transport().session() && s.transport().transcript()==ready.transport().transcript()
                    &&& s.response_limit()==ready.response_limit() && P::open_model(ready.transport().receive_key(),0,Seq::empty(),input@.skip(4))==Some(p)
                    &&& p.subrange(4,4+m.len() as int)==m && e.0==m.skip(9) && old(producer).allowed(e.0,e.1,e.2)
                    &&& e.1.len()==ready.response_limit()
                    &&& composition::response_for(m,e.1,e.2,record,ready.response_limit() as usize)
                    &&& #[trigger] confirmed::issued_frame(s,record,wire@)
                };
                encoded_invocation(old(producer).weights(),s.opened_record(),e.1,e.2,record);
            }
        }
    }
    end
}
}
