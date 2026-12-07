verus! {
impl<'brand,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>
Ledger<'brand,G,P,H,X,A> where G::Reply:SecondReply {
    pub closed spec fn witness(&self,g:Grant)->Option<Observation<A>> {
        self.inner.view().at(g.seat()).endpoint().producer().last
    }
    pub open spec fn qualified(&self,g:Grant,body:Seq<u8>)->bool {
        if !self.base().matches(g){false}else{
            let at=self.base().view().at(g.seat());
            match (self.witness(g),at.pending()){
                (Some(w),Some(p))=>w.input()==body && p.record.len()>=10 && composition::selected(
                        w.completion(),w.output(),p.record@[9],p.record@.skip(10)),
                _=>false,
            }
        }
    }
    fn check(&self,g:&Grant,body:&[u8])->(yes:bool)
        requires self.valid(),ensures yes==self.qualified(*g,body@),
    {
        if !self.inner.accepts(g){return false;}
        let row=self.inner.store.rows[g.slot].private.as_ref().unwrap();
        let Some(observation)=&row.service.handler.last else{return false;};
        let Some(record)=&row.pending else{return false;};
        observation.selected(body,&record.record)
    }
}
impl<'brand> Account<'brand> {
    pub fn deliver<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
        &mut self,l:&mut Ledger<'brand,G,P,H,X,A>)->(out:Option<Delivered>)
        where G::Reply:SecondReply,
        requires old(l).valid(),old(self).disciplined(),
        ensures final(l).valid(),final(self).disciplined(),final(self).grant()==old(self).grant(),final(self).limit()==old(self).limit(),
            match out {
                None=>*final(self)==*old(self) && final(l).log()==old(l).log() && final(l).base().view()==old(l).base().view(),
                Some(v)=>{
                    let g=old(self).grant();let before=old(l).base().view();let after=final(l).base().view();let at=before.at(g.seat());
                    &&& old(self).phase()==Phase::Submitted && old(l).base().matches(g) && at.released() && !after.active(g.seat())
                    &&& framed(before,after,g) && after.machine()==before.machine()
                    &&& match v {
                        Delivered::Unmatched(p)=>final(self).history()==old(self).history() && final(self).phase()==Phase::ValidatedOnly && at.pending()==Some(p)
                            && !old(l).qualified(g,old(self).body()) && final(l).log()==old(l).log(),
                        Delivered::Qualified(p)=>{
                            let w=old(l).witness(g).unwrap();
                            let e=Event::Complete(g,old(self).body(),p.record@,w.source(),w.output(),w.completion(),at.limit());
                            &&& final(self).history()==old(self).history().push(Kind::Complete)
                            &&& final(self).phase()==Phase::Completed && at.pending()==Some(p) && old(l).qualified(g,old(self).body())
                            &&& final(l).log()==old(l).log().push(e) && e.permitted() && p.status==p.record@[9]
                        },
                    }
                },
            },
    {
        let Local::Submitted(body)=&self.state else{return None;};
        if body.len()>61440 {return None;}
        let g=&self.port.grant;
        let selected=l.check(g,body);
        let ghost hub=l.base();let ghost at=hub.view().at(g.seat());let ghost w=l.witness(*g).unwrap();
        let delivered=self.port.deliver(&mut l.inner)?;
        if !selected{self.state=Local::ValidatedOnly;return Some(Delivered::Unmatched(delivered));}
        proof{
            assert(SharedConversations::fits(hub.view().entries()[g.seat() as int],hub.view().machine()));
            assert(at.valid() && at.endpoint().producer().ready());
            assert(w.valid());
            let request=seq![1u8]+g.request_id()+body@;
            assert(g.request_id().len()==8);
            assert(request.skip(9) =~= body@);
            assert(request.subrange(1,9) =~= g.request_id());
            assert(composition::response_for(request,w.output(),w.completion(),delivered.record@,at.limit()));
            let event=Event::Complete(*g,body@,delivered.record@,w.source(),w.output(),w.completion(),at.limit());
            assert(event.permitted());append_sound(l.events@,event);l.events=Ghost(l.events@.push(event));
        }
        proof{self.history=Ghost(self.history@.push(Kind::Complete));assert(self.history@ =~= seq![Kind::Connect,Kind::Submit,Kind::Complete]);}
        self.state=Local::Completed;Some(Delivered::Qualified(delivered))
    }
}

// Under every history extension from a different row, the selected private
// projection remains byte-for-byte the same.
pub open spec fn projected<A:Handler>(events:Seq<Event<A>>,seat:usize)->Seq<Event<A>> {
    events.filter(|e:Event<A>| e.grant().seat()==seat)
}
pub proof fn append_projection<A:Handler>(prior:Seq<Event<A>>,e:Event<A>,seat:usize)
    ensures projected(prior.push(e),seat)==if e.grant().seat()==seat {projected(prior,seat).push(e)} else {projected(prior,seat)},
{
    prior.lemma_filter_push(e,|v:Event<A>| v.grant().seat()==seat);
}
}
