// Composition with the three production record-processing calls.
use super::*;
use crate::{composition,records,Gate};
use composition::{Handler,Failure};
use vstd::prelude::*;

verus! {
pub struct Delivery {
    pub request_cipher: Vec<u8>, pub response_cipher: Vec<u8>,
    pub plaintext: Vec<u8>, pub status:u8,
}
impl<P:Primitives> Pair<P> {
    // Both directions use the concrete channels from the two finishers.
    pub proof fn peer_packet(&self,request:bool,cipher:Seq<u8>,plain:Seq<u8>)
        requires self.valid(),primitive_laws::<P>(),plain.len()<=65519,
            if request {self.client().outgoing(cipher,plain)} else {self.server().outgoing(cipher,plain)},
        ensures if request {
            self.server().incoming(cipher)==Some(plain) && cipher==P::seal_model(self.client().send_key(),0,Seq::empty(),plain)
        } else {
            self.client().incoming(cipher)==Some(plain) && cipher==P::seal_model(self.server().send_key(),0,Seq::empty(),plain)
        },
    {
        self.client.packet_operations(cipher,plain);
        self.server.packet_operations(cipher,plain);
    }

    /// Successful return joins actual protected construction, handler call and
    /// ID/status validation to the peer keys obtained from these very flights.
    pub fn exchange<H:Handler>(mut self,handler:&mut H,id:&[u8;8],body:&[u8],maximum:usize)->(out:Result<Delivery,Failure>)
        requires self.valid(),self.stage()==Phase::Request,primitive_laws::<P>(),old(handler).ready(),
        ensures final(handler).ready(),out matches Ok(d) ==> {
            let request=seq![1u8]+id@+body@;
            &&& d.request_cipher@==P::seal_model(self.client().send_key(),0,Seq::empty(),request)
            &&& self.server().incoming(d.request_cipher@)==Some(request)
            &&& d.response_cipher@==P::seal_model(self.server().send_key(),0,Seq::empty(),d.plaintext@)
            &&& self.client().incoming(d.response_cipher@)==Some(d.plaintext@)
            &&& records::response_valid(d.plaintext@,id@,maximum) && d.status==d.plaintext@[9]
            &&& exists|produced:Seq<u8>,completion:crate::Completion|
                final(handler).calls()==old(handler).calls().push((body@,produced,completion))
                && old(handler).allowed(body@,produced,completion)
                && composition::response_for(request,produced,completion,d.plaintext@,maximum)
        },
    {
        if body.len()>61440 || maximum>61440 {return Err(Failure::Length);}
        let ghost pair=self;
        let mut record=vec![0u8;9+body.len()];
        let mut request_cipher=vec![0u8;25+body.len()];
        let n=composition::send_request(&mut self.client,id,body,&mut record,&mut request_cipher,61440)?;
        proof {
            assert(request_cipher@.subrange(0,n as int) =~= request_cipher@);
            assert(record@ =~= seq![1u8]+id@+body@) by {
                assert(record@.take(1) =~= seq![1u8]);
                assert(record@ == record@.take(1) + record@.subrange(1,9) + record@.subrange(9,record.len() as int));
            }
            pair.peer_packet(true,request_cipher@,record@);
        }
        let mut gate=Gate::new();
        let mut opened=vec![0u8;record.len()];
        let mut response=vec![0u8;10+maximum];
        let mut response_cipher=vec![0u8;26+maximum];
        let n=composition::serve(&mut gate,&mut self.server,handler,&request_cipher,&mut opened,&mut response,
                                  &mut response_cipher,61440,maximum)?;
        let ciphertext=&response_cipher[..n];
        let ghost selected=response@.take(n as int-16);
        proof {
            assert(selected =~= response@.subrange(0,n as int-16));
            pair.peer_packet(false,ciphertext@,selected);
            assert(self.client.incoming(ciphertext@)==Some(selected));
        }
        let mut plaintext=vec![0u8;n-16];
        let status=composition::receive_response(&mut self.client,ciphertext,id,&mut plaintext,maximum)?;
        let mut emitted=vec![0u8;n];
        emitted.as_mut_slice().copy_from_slice(ciphertext);
        Ok(Delivery{request_cipher,response_cipher:emitted,plaintext,status})
    }
}
}
