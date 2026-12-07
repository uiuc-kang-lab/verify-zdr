// Candidate extension staged inside the issued responder module.
use confined_boundary::{composition as handler_composition,Gate as HandlerGate,RequestDisposition};

verus! {
impl<P:Primitives> Ready<P> {
    /// The issued response cap determines the handler's writable output span.
    pub fn process<H:handler_composition::Handler>(self,handler:&mut H,wire:&[u8],scratch:&mut[u8],
        request:&mut[u8],response:&mut[u8])->(out:Option<(Pending<P>,usize)>)
        requires old(handler).ready(),
        ensures final(handler).ready(), op::zero(final(scratch)@),op::zero(final(request)@),
            out.is_none() ==> final(handler).calls()==old(handler).calls() && op::zero(final(response)@),
            out matches Some((next,n)) ==> {
                let m=next.opened_record();
                let padded=next.transport().received().last();
                let event=final(handler).calls().last();
                let response_record=final(response)@.take(n as int);
                &&& next.valid() && next.response_limit()==self.response_limit()
                &&& records::request_valid(m,self.request_limit() as usize)
                &&& P::open_model(self.transport().receive_key(),0,Seq::empty(),wire@.skip(4))==Some(padded)
                &&& padded.subrange(4,4+m.len() as int)==m
                &&& next.transport().session()==self.transport().session()
                &&& next.transport().transcript()==self.transport().transcript()
                &&& next.transport().endpoint()==self.transport().endpoint()
                &&& next.transport().received()==self.transport().received().push(padded)
                &&& next.transport().sent()==self.transport().sent()
                &&& next.identifier()@==m.subrange(1,9)
                &&& final(handler).calls()==old(handler).calls().push(event)
                &&& event.0==m.subrange(9,m.len() as int)
                &&& event.1.len()==self.response_limit()
                &&& old(handler).allowed(event.0,event.1,event.2)
                &&& 10<=n<=final(response).len() && op::zero(final(response)@.skip(n as int))
                &&& handler_composition::response_for(m,event.1,event.2,response_record,self.response_limit() as usize)
            },
    {
        handler_composition::clear(response);
        let cap=self.response_cap;
        if cap==0 || cap>61440 || response.len()!=10+cap as usize {
            handler_composition::clear(scratch);
            handler_composition::clear(request);
            return None;
        }
        let Some((next,request_len))=open_request(self,wire,scratch,request) else {return None;};
        let ghost msg=next.opened_record();
        assert(9<=request_len && msg==request@.take(request_len as int));
        let mut gate=HandlerGate::new();
        let admitted=gate.admit(RequestDisposition::DecryptedAndWellFormed);
        let entered=gate.enter_handler();
        assert(admitted && entered);
        let completion=handler.invoke(&request[9..request_len],&mut response[10..]);
        let ghost produced=response@.skip(10);
        proof {
            assert(msg.subrange(9,msg.len() as int) =~= request@.subrange(9,request_len as int));
            assert(handler.calls().last()==(msg.subrange(9,msg.len() as int),produced,completion));
        }
        let n=handler_composition::encode_response(&mut gate,response,&request[..request_len],completion);
        assert(gate.terminal() && gate.valid());
        let ghost encoded=response@.take(n as int);
        proof {assert(handler_composition::response_for(msg,produced,completion,encoded,cap as usize));}
        handler_composition::clear(request);
        handler_composition::clear(&mut response[n..]);
        proof {
            assert(response@.take(n as int) =~= encoded);
            assert(op::zero(response@.skip(n as int)));
        }
        Some((next,n))
    }
}
}
