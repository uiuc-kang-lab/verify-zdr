// Included at the root of the registered application scheduler.
pub mod blind_sizes {
use super::*;
use application_frame::Phase;
verus! {
pub open spec fn payload(input:In)->Option<Seq<u8>> {
    match input {
        In::Finish(f)=>Some(f.tag@),
        In::ReceiveResponse(v)|In::ReceiveRequest(v)=>Some(v@),
        _=>None,
    }
}
pub open spec fn allowed(ch:Input,n:nat)->bool {
    match ch {
        Input::ResponderFlight|Input::InitiatorFinish=>n==16,
        Input::InitiatorReceive=>application_frame::record_length(Phase::Response,n as int),
        Input::ResponderReceive=>application_frame::record_length(Phase::Request,n as int),
        _=>false,
    }
}
pub open spec fn row(row:(Call,In,Out))->bool {
    &&& row.0.channel==row.1.channel_spec()
    &&& match payload(row.1) {
        Some(bytes)=>allowed(row.0.channel,bytes.len()),
        None=>true,
    }
}
pub type Log=Seq<(Call,In,Out)>;
pub open spec fn step(before:Log,after:Log)->bool {
    after==before || (after.len()>0 && after==before.push(after.last()) && row(after.last()))
}
pub open spec fn valid(log:Log)->bool {
    forall|i:int| 0<=i<log.len() ==> #[trigger] row(log[i])
}
pub proof fn keep(before:Log,after:Log)
    requires valid(before),step(before,after),
    ensures valid(after),before.len()<=after.len()<=before.len()+1 {
    if before!=after {
        assert forall|i:int| 0<=i<after.len() implies #[trigger] row(after[i]) by {
            if i<before.len() {assert(before[i]==after[i]);}
        }
    }
}
pub proof fn fixed_first<R>(log:Seq<(Call,FirstFlight,Option<R>)>,i:int)
    requires 0<=i<log.len(),
    ensures log[i].1.tag@.len()==16,log[i].1.key@.len()==32,
        allowed(Input::ResponderFlight,log[i].1.tag@.len()) {}
pub proof fn limits(ch:Input,n:nat)
    requires allowed(ch,n),
    ensures (ch==Input::ResponderFlight || ch==Input::InitiatorFinish) ==> n==16,
        ch==Input::InitiatorReceive ==> 26<=n<=61466,
        ch==Input::ResponderReceive ==> 25<=n<=16417 {}
}
} // blind_sizes

verus! {
impl<G:TrafficOracle,P:PublicProjection,H:Digest> Quota<G,P,H> where G::Reply:SecondReply {
    // Repeated callers may choose the next operation adaptively after seeing
    // this original public result. Exhaustion and early stop retain all rows.
    pub fn sized_tick(&mut self,op:Scheduled)->(out:Option<PublicStep<G::Reply>>)
        requires old(self).valid(),blind_sizes::valid(old(self).machine().applications()),
        ensures final(self).valid(),blind_sizes::valid(final(self).machine().applications()),
            blind_sizes::step(old(self).machine().applications(),final(self).machine().applications()),
            out.is_none() ==> final(self).machine()==old(self).machine(),
            out.is_some() ==> may_append(old(self).log(),final(self).log(),old(self).machine().potential(&op)),
            final(self).horizon()==old(self).horizon(),final(self).quotas()==old(self).quotas() {
        let out=self.tick(op);
        proof {blind_sizes::keep(old(self).machine().applications(),self.machine().applications());}
        out
    }
}
}

verus! {
impl<G:TrafficOracle,P:PublicProjection,H:Digest> Scheduler<G,P,H> where G::Reply:SecondReply {
    pub closed spec fn received_flights(&self)->Seq<(Call,FirstFlight,Option<G::Reply>)> {self.sessions.exchanges()}
    pub proof fn first_field(&self,i:int)
        requires 0<=i<self.received_flights().len(),
        ensures self.received_flights()[i].1.key@.len()==32,
            blind_sizes::allowed(Input::ResponderFlight,self.received_flights()[i].1.tag@.len()) {
        blind_sizes::fixed_first(self.sessions.exchanges(),i);
    }
}
}
