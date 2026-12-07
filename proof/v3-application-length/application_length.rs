//! Staged as a child of the comparison application. The notice contains only
//! the public addressed order and the encoded plaintext record's byte count.
use super::*;

verus! {
#[derive(Clone,Copy,PartialEq,Eq)]
pub struct Address {pub context:usize,pub attempt:usize,pub socket:usize}
#[derive(Clone,Copy,PartialEq,Eq)]
pub struct Notice {pub owner:Address,pub record_bytes:usize}

impl<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>
Sessions<'p,C,G,R,H,P> {
    pub open spec fn scoped(&self,a:Address)->bool {
        a.socket<self.seats().len() && (self.seats()[a.socket as int].account() matches Account::Active(w)
            && w.order().socket()==a.socket && w.order().ep().context==a.context && w.order().ep().attempt==a.attempt)
    }
    /// Proof-only projection for the experiment refinement. Record bytes stay
    /// in the functionality and never occur in the executable notice.
    pub open spec fn v3_parked(&self,a:Address)->Option<Seq<u8>> {
        if self.scoped(a) && self.pending(a.socket).is_some()
            && self.seats()[a.socket as int].account()->Active_0.v3_issued() {
            Some(self.pending(a.socket).unwrap().bytes())
        } else {None}
    }
    pub open spec fn released(&self,a:Address)->Option<nat> {
        match self.v3_parked(a) {Some(record)=>Some(record.len()),None=>None}
    }
    pub open spec fn keeps_other_releases(&self,prior:&Self,socket:usize)->bool {
        forall|a:Address| a.socket!=socket ==> #[trigger] self.released(a)==prior.released(a)
    }
    proof fn unchanged_other_seats(&self,prior:&Self,socket:usize)
        requires self.seats().len()==prior.seats().len(),
            forall|i:int| 0<=i<prior.seats().len() && i!=socket ==> #[trigger] self.seats()[i]==prior.seats()[i],
        ensures self.keeps_other_releases(prior,socket),
    {
        assert forall|a:Address| a.socket!=socket implies #[trigger] self.released(a)==prior.released(a) by {
            if a.socket<self.seats().len() {assert(self.seats()[a.socket as int]==prior.seats()[a.socket as int]);}
        }
    }
    fn matches_address(&self,a:Address)->(matched:bool)
        ensures matched==self.scoped(a),
    {
        if a.socket>=self.seats.len() {return false;}
        let Account::Active(w)=&self.seats[a.socket].account else{return false;};
        w.order.socket==a.socket && w.order.ep.context==a.context && w.order.ep.attempt==a.attempt
    }

    pub fn prepare_v3(&mut self,a:Address)->(event:Option<Notice>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).keeps_other_releases(old(self),a.socket),
            event.is_some()==(old(self).scoped(a) && old(self).response_due(a.socket)),
            event.is_none() ==> *final(self)==*old(self),
            event matches Some(n) ==> {
                let w=final(self).seats()[a.socket as int].account()->Active_0;
                let p=final(self).pending(a.socket).unwrap();
                &&& final(self).preparation(old(self),a.socket,true)
                &&& n.owner==a && final(self).scoped(a)
                &&& final(self).released(a)==Some(n.record_bytes as nat) && n.record_bytes==p.bytes().len()
                &&& final(self).v3_parked(a)==Some(p.bytes())
                &&& 10<=n.record_bytes<=10+w.order().ep().response
                &&& certified_grant(w.order(),w.grant().unwrap()) && p.valid(w.order().request(),w.order().ep().response)
                &&& !final(self).response_due(a.socket) && final(self).log()==old(self).log()
                &&& final(self).raw()==old(self).raw()
            },
    {
        if !self.matches_address(a) || !self.prepare_response(a.socket) {return None;}
        let ghost parked=*self;
        let Account::Active(w)=&mut self.seats[a.socket].account else{unreachable!()};
        let Some(record)=&w.prepared else{unreachable!()};
        let count=record.bytes_ref().len();
        w.v3_issued=true;
        proof {self.keep(&parked,Some(a.socket));self.establish();self.unchanged_other_seats(old(self),a.socket);}
        Some(Notice{owner:a,record_bytes:count})
    }

    /// Only the named parked order can spend its issued notice. The original
    /// comparison application still decides whether a raw call publishes.
    pub fn submit_v3(&mut self,n:Notice)->(result:Option<Outcome>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).keeps_other_releases(old(self),n.owner.socket),
            result.is_some()==(old(self).released(n.owner)==Some(n.record_bytes as nat)),
            result.is_none() ==> *final(self)==*old(self),
            result matches Some(out) ==> {
                let a=n.owner;
                let w=final(self).seats()[a.socket as int].account()->Active_0;
                &&& old(self).scoped(a) && final(self).prepared_return(old(self),a.socket,out)
                &&& final(self).v3_parked(a).is_none() && final(self).released(a).is_none() && final(self).pending(a.socket).is_none()
                &&& w.order().prediction().response_body+10==n.record_bytes
                &&& w.order().response_packet().len()==n.record_bytes
                &&& (out==Outcome::Published ==> w.response().unwrap().produced()==old(self).pending(a.socket).unwrap()
                    && w.response().unwrap().ciphertext().len()==n.record_bytes+16)
            },
    {
        let a=n.owner;
        if !self.matches_address(a) {return None;}
        let Account::Active(w)=&self.seats[a.socket].account else{unreachable!()};
        if !w.v3_issued {return None;}
        let Some(p)=&w.prepared else{return None;};
        if p.bytes_ref().len()!=n.record_bytes {return None;}
        let body=(n.record_bytes-10) as u32;
        let out=self.finish_prepared(a.socket,Some(body));
        proof {self.unchanged_other_seats(old(self),a.socket);}
        Some(out)
    }
}
}
