use super::*;
use crate::{experiment as e, joint};
use owned_records::Part;

verus! {
pub open spec fn key(a:Address)->e::Address {
    e::Address{context:a.context,attempt:a.attempt,socket:a.socket}
}
pub open spec fn reply(a:Address, bytes:Seq<u8>)->joint::PrivateReply {
    joint::PrivateReply{address:(a.attempt,a.context),reply:joint::Reply::Record(bytes)}
}
// The receipt check is protected. Neither this activation's public return nor
// the simulator's state carries the delivery bit or the private answer.
pub open spec fn poll(s:e::State<()>,a:Address,done:bool)->(e::State<()>,(),Seq<joint::PrivateReply>) {
    let act:joint::Functionality<e::Protected<()>,(),Address,Address,bool,()>=
        |f:e::Protected<()>,_:(),address:Address,d:Address,finished:bool| {
            let k=key(address);
            if address==d && finished && f.awaiting_receipt.contains_key(k) {
                (e::Protected{awaiting_receipt:f.awaiting_receipt.remove(k),..f},(),
                    seq![reply(address,f.awaiting_receipt[k].record)])
            } else {(f,(),Seq::empty())}
        };
    let world=joint::ideal(|_:e::Saved,a:Address,_:()|a,act,|m:e::Saved,_:Address,_:Address,_:(),_:()|(m,()));
    world(s,(),a,(done,()))
}
impl<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>
Sessions<'p,C,G,R,H,P> {
    pub open spec fn receipt_due(&self,a:Address)->bool {
        self.scoped(a) && (self.seats()[a.socket as int].account()->Active_0.receipt_write()
            matches Some(wr) && wr.part()==Part::Done)
    }
    pub fn receipt_poll(&mut self,a:Address,Ghost(s):Ghost<e::State<()>>)->(r:Ghost<Option<PrivateResult<H>>>)
        requires old(self).valid(),e::coherent(s),
            old(self).receipt_due(a) ==> ({
                let k=key(a);
                &&& s.0.awaiting_receipt.contains_key(k)
                &&& s.0.awaiting_receipt[k].record==
                    old(self).seats()[a.socket as int].account()->Active_0.response().unwrap().produced().bytes()
            }),
        ensures final(self).valid(),r@.is_some()==old(self).receipt_due(a),
            ({let next=poll(s,a,r@.is_some());
                &&& e::coherent(next.0) && next.0.1==s.1
                &&& next.0.0.parked==s.0.parked && next.0.0.used==s.0.used
                &&& (r@.is_none() ==> next.0==s && next.2.len()==0 && final(self).seats()==old(self).seats())
                &&& (r@ matches Some(v) ==> {
                    let k=key(a);let record=v.response().produced().bytes();
                    &&& v.valid::<C>() && v.order().ep().context==a.context && v.order().ep().attempt==a.attempt
                    &&& v.order().socket()==a.socket && record==s.0.awaiting_receipt[k].record
                    &&& next.2==seq![joint::PrivateReply{address:(v.order().ep().attempt,v.order().ep().context),reply:joint::Reply::Record(record)}] && next.0.0.awaiting_receipt==s.0.awaiting_receipt.remove(k)
                    &&& final(self).seats()[a.socket as int].port().delivered()==old(self).seats()[a.socket as int].port().delivered().push(record)
                    &&& !final(self).receipt_due(a) && poll(next.0,a,true).2.len()==0
                })
            }),
    {
        if !self.matches_address(a) {return Ghost(None);}
        let (_,r)=self.complete(a.socket);
        r
    }
}
}
