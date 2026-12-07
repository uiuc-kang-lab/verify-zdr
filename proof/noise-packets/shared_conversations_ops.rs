verus! {
pub enum SharedOutcome { Unavailable, Progress, Wire(Outcome,Option<ReceiptWork>), Request(Outcome) }
impl<'a> SharedOp<'a> {
    pub open spec fn side(&self)->Side {
        match self {Self::Serve(_)=>Side::Server,Self::Wire(s,_)=>*s,_=>Side::Client}
    }
}
pub open spec fn routed_private<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
    prior:Conversation<G,P,H,X,A>,next:Conversation<G,P,H,X,A>,op:SharedOp,result:SharedOutcome)->bool
    where G::Reply:SecondReply,
{
    &&& next.same_identity(&prior)
    &&& next.shared_scheduler().continued(&prior.shared_scheduler())
    &&& next.shared_scheduler().preserves_peers(&prior.shared_scheduler(),op.side(),
        if op.side()==Side::Client {prior.attempt_id()} else {prior.endpoint().id()})
    &&& match (op,result) {
        (SharedOp::Wire(side,event),SharedOutcome::Wire(out,report))=>{
            &&& next.applications()==prior.applications() && next.pending()==prior.pending()
            &&& prior.observed(&next,side,event,report)
            &&& next.released()==(prior.released() || (side==Side::Client && event==Event::Flush(true)
                && prior.position(Side::Client)==Position::Application(Stage::Flushing(application_frame::Phase::Receipt))
                && out==Outcome::Applied(true) && prior.pending().is_some() && next.position(Side::Client)==Position::Application(Stage::Done)))
        },
        (SharedOp::Request(body),SharedOutcome::Request(_))=>{
            &&& next.released()==prior.released() && next.pending()==prior.pending()
            &&& next.applications()!=prior.applications() ==> {
                let e=next.applications().last();
                &&& next.applications()==prior.applications().push(e) && e.0.channel==Input::InitiatorSend
                &&& e.0.session==prior.attempt_id()
                &&& e.1 matches In::Request(v,false) && v@==seq![1u8]+prior.id()+body@
            }
        },
        (SharedOp::Serve(mode),SharedOutcome::Progress)=>next.released()==prior.released()
            && next.pending()==prior.pending() && ProtectedConversation::service_release(&prior,&next,mode),
        (SharedOp::Finish,SharedOutcome::Progress)=>next.released()==prior.released()
            && (next.pending()!=prior.pending() ==> (prior.pending().is_none() && (next.pending() matches Some(p)
                && prior.receiver().incoming(prior.prefix(Side::Client).skip(4))==Some(p.record@)
                && records::response_valid(p.record@,prior.id(),prior.limit()) && p.status==p.record@[9]))),
        _=>false,
    }
}
impl<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>
SharedConversations<G,P,H,X,A> where G::Reply:SecondReply {
    pub open spec fn active(&self,k:usize)->bool {k<self.entries().len() && self.entries()[k as int].row().is_some()}
    pub open spec fn at(&self,k:usize)->Conversation<G,P,H,X,A>
        recommends self.active(k),
    {self.entries()[k as int].row().unwrap().joined(self.machine())}

    // The holder of the private collection may issue the protected events;
    // WireAccess below borrows only public operations for a selected row.
    pub fn apply(&mut self,k:usize,op:SharedOp)->(result:SharedOutcome)
        requires old(self).valid(),
        ensures final(self).valid(),
            if !old(self).active(k) {result is Unavailable && *final(self)==*old(self)} else {
                let e=final(self).entries()[k as int];
                &&& final(self).active(k) && e.addr()==old(self).entries()[k as int].addr()
                &&& final(self).entries()==old(self).entries().update(k as int,e)
                &&& routed_private(old(self).at(k),final(self).at(k),op,result)
            },
    {
        if k>=self.rows.len() || self.rows[k].private.is_none(){return SharedOutcome::Unavailable;}
        let mut entry=Entry{attempt:0,context:0,private:None};
        self.rows.set_and_swap(k,&mut entry);
        let ghost oldrow=entry;
        assert(Self::fits(old(self).entries()[k as int],old(self).machine()));
        let p=entry.private.take().unwrap();
        let mut conv=p.resume(self.scheduler.take().unwrap());
        let ghost prior=conv;
        let result=match op {
            SharedOp::Wire(side,event)=>{
                let mut report=None;
                let out=conv.observed_wire(side,event,&mut report);
                SharedOutcome::Wire(out,report)
            },
            SharedOp::Request(body)=>SharedOutcome::Request(conv.request(body)),
            SharedOp::Serve(mode)=>{conv.serve(mode);SharedOutcome::Progress},
            SharedOp::Finish=>{conv.finish();SharedOutcome::Progress},
        };
        assert(routed_private(prior,conv,op,result));
        let (s,new_row)=Parked::park(conv);
        self.scheduler=Some(s);
        entry.private=Some(new_row);
        let ghost new_entry=entry;
        self.rows.set_and_swap(k,&mut entry);
        assert(self.rows@ =~= old(self).entries().update(k as int,new_entry));
        assert(Self::fits(new_entry,s));
        assert forall|i:int| 0<=i<self.rows.len() implies #[trigger] Self::fits(self.rows@[i],s) by {
            if i!=k {
                let ghost row=old(self).entries()[i];
                assert(Self::fits(row,old(self).machine()));
                if i<k {assert(old(self).entries()[i].apart(&old(self).entries()[k as int]));}
                else {assert(old(self).entries()[k as int].apart(&old(self).entries()[i]));}
                assert(oldrow.addr().0!=row.addr().0 && oldrow.addr().1!=row.addr().1);
                Self::preserve_foreign(row,old(self).machine(),s,op.side(),if op.side()==Side::Client {oldrow.addr().0} else {oldrow.addr().1});
            }
        }
        assert forall|i:int,j:int| 0<=i<j<self.rows.len() implies
            #[trigger] self.rows@[i].apart(&self.rows@[j]) by {
            assert(old(self).entries()[i].apart(&old(self).entries()[j]));
            assert(self.rows@[i].addr()==old(self).entries()[i].addr());
            assert(self.rows@[j].addr()==old(self).entries()[j].addr());
        }
        result
    }

    /// A private delivery consumes just this row's record after its successful
    /// terminal client flush. The address remains reserved for the lifetime.
    pub fn deliver(&mut self,k:usize)->(out:Option<PrivateResponse>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).machine()==old(self).machine(),
            if old(self).active(k) && old(self).at(k).released() {
                let e=final(self).entries()[k as int];
                &&& out==old(self).at(k).pending() && out.is_some()
                &&& final(self).entries()==old(self).entries().update(k as int,e) && e.row().is_none()
                &&& e.addr()==old(self).entries()[k as int].addr()
            } else {out.is_none() && *final(self)==*old(self)},
    {
        if k>=self.rows.len() {return None;}
        match &self.rows[k].private {Some(p) if p.released=>{},_=>return None,}
        assert(Self::fits(old(self).entries()[k as int],self.machine()));
        let mut entry=Entry{attempt:0,context:0,private:None};
        self.rows.set_and_swap(k,&mut entry);
        let p=entry.private.take().unwrap();
        let ghost new_entry=entry;
        self.rows.set_and_swap(k,&mut entry);
        assert(self.rows@ =~= old(self).entries().update(k as int,new_entry));
        assert forall|i:int,j:int| 0<=i<j<self.rows.len() implies
            #[trigger] self.rows@[i].apart(&self.rows@[j]) by {
            assert(old(self).entries()[i].apart(&old(self).entries()[j]));
            assert(self.rows@[i].addr()==old(self).entries()[i].addr());
            assert(self.rows@[j].addr()==old(self).entries()[j].addr());
        }
        p.pending
    }
    pub fn public(&mut self,index:usize)->(w:WireAccess<'_,G,P,H,X,A>)
        ensures w.view()==*old(self),w.index()==index,*final(self)==w.returned(),
    {WireAccess{all:self,index}}
}

pub struct WireAccess<'a,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler> {
    all:&'a mut SharedConversations<G,P,H,X,A>,index:usize,
}
impl<'a,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>
WireAccess<'a,G,P,H,X,A> where G::Reply:SecondReply {
    pub closed spec fn view(&self)->SharedConversations<G,P,H,X,A>{*self.all}
    pub closed spec fn index(&self)->usize {self.index}
    #[verifier::prophetic]
    pub closed spec fn returned(self)->SharedConversations<G,P,H,X,A>{*final(self.all)}
    pub fn wire(&mut self,side:Side,e:Event)->(out:(Outcome,Option<ReceiptWork>))
        requires old(self).view().valid(),
        ensures final(self).view().valid(),final(self).index()==old(self).index(),
            old(self).view().active(old(self).index()) ==> {
                let k=old(self).index();
                &&& final(self).view().entries()==old(self).view().entries().update(k as int,final(self).view().entries()[k as int])
                &&& routed_private(old(self).view().at(k),final(self).view().at(k),SharedOp::Wire(side,e),SharedOutcome::Wire(out.0,out.1))
            },
    {
        match self.all.apply(self.index,SharedOp::Wire(side,e)) {
            SharedOutcome::Wire(o,w)=>(o,w),_=>(Outcome::Unavailable,None),
        }
    }
    pub fn finish(&mut self)
        requires old(self).view().valid(),
        ensures final(self).view().valid(),final(self).index()==old(self).index(),
            old(self).view().active(old(self).index()) ==> {
                let k=old(self).index();
                &&& final(self).view().entries()==old(self).view().entries().update(k as int,final(self).view().entries()[k as int])
                &&& routed_private(old(self).view().at(k),final(self).view().at(k),SharedOp::Finish,SharedOutcome::Progress)
            },
    {self.all.apply(self.index,SharedOp::Finish);}
    pub fn next(&self,side:Side,writing:bool)->Option<usize> requires self.view().valid(),
    {
        if self.index>=self.all.rows.len(){return None;}
        let entry=&self.all.rows[self.index];
        if entry.private.is_none(){return None;}
        let id=if matches!(side,Side::Client){entry.attempt}else{entry.context};
        let s=self.all.scheduler.as_ref().unwrap();
        if writing {s.next_write(side,id)} else {s.next_read(side,id)}
    }
}
}
