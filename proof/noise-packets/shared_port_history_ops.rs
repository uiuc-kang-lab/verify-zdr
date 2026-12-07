verus! {
pub open spec fn foreign<A:Handler>(before:Seq<Row>,after:Seq<Row>,old_log:Seq<PrivateEvent<A>>,new_log:Seq<PrivateEvent<A>>,k:usize)->bool{
    forall|i:int| 0<=i<before.len() && i!=k ==> #[trigger] after[i]==before[i]
        && for_grant(new_log,before[i].binding())==for_grant(old_log,before[i].binding())
}
proof fn foreign_rows<A:Handler>(before:Seq<Row>,after:Seq<Row>,old_log:Seq<PrivateEvent<A>>,log:Seq<PrivateEvent<A>>,k:usize,g:Grant)
    requires audit(before,old_log),g.seat()==k,after.len()>=before.len(),
        forall|i:int| 0<=i<before.len() && i!=k ==> #[trigger] after[i]==before[i],
        log==old_log || (log==old_log.push(log.last()) && log.last().grant()==g),
    ensures foreign(before,after,old_log,log,k),
{
    assert forall|i:int| 0<=i<before.len() && i!=k implies #[trigger] after[i]==before[i]
            && for_grant(log,before[i].binding())==for_grant(old_log,before[i].binding()) by {
        assert(row_ok(before[i],i,old_log));
        if log!=old_log{appended(old_log,log.last(),before[i].binding());}
    }
}
impl<'b> Client<'b> {
    pub fn submit<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
        &self,r:&mut Registry<'b,G,P,H,X,A>,body:&[u8])->(ok:bool)
        where G::Reply:SecondReply,
        requires old(r).valid(),
        ensures final(r).valid(),foreign(old(r).rows(),final(r).rows(),old(r).log(),final(r).log(),self.binding().seat()),
            if ok {
                let g=self.binding();let k=g.seat() as int;let entry=final(r).rows()[k];
                &&& entry.submitted()==Some(body@) && entry.live().is_some() && entry.phase()==Phase::Submitted
                &&& for_grant(final(r).log(),g)==for_grant(old(r).log(),g).push(PrivateEvent::Submit(g,body@))
                &&& final(r).rows()==old(r).rows().update(k,entry)
            } else {old(r).rows()==final(r).rows() && old(r).log()==final(r).log()},
    {
        let g=self.grant;let k=g.slot;
        if !r.located(&g){return false;}
        let ghost before=old(r).rows();let ghost log=old(r).log();proof{old(r).owner_history(k);}
        let mut row=r.replace(k,Registry::<G,P,H,X,A>::placeholder(g));
        let mut account=row.account.take().unwrap();
        let ok=account.submit(&mut r.ledger,body);
        if ok{
            row.body=Ghost(Some(body@));row.phase=Ghost(Phase::Submitted);
            proof{
            let e=PrivateEvent::Submit(g,body@);appended(log,e,g);
            let trace=for_grant(r.ledger.log(),g);
            assert(kinds(trace) =~= seq![Kind::Connect,Kind::Submit]);
        }}
        row.account=Some(account);
        proof {
            assert(row_ok(row,k as int,r.ledger.log()));
            maintain(before,log,k,row,r.ledger.log());
        }
        r.replace(k,row);
        assert(r.rows() =~= before.update(k as int,row));
        proof {foreign_rows(before,r.rows(),log,r.log(),k,g);}
        ok
    }

    pub fn deliver<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
        &self,r:&mut Registry<'b,G,P,H,X,A>)->(out:Option<Delivered>)
        where G::Reply:SecondReply,
        requires old(r).valid(),
        ensures final(r).valid(),foreign(old(r).rows(),final(r).rows(),old(r).log(),final(r).log(),self.binding().seat()),
            match out{
                None=>old(r).rows()==final(r).rows() && old(r).log()==final(r).log(),
                Some(d)=>{
                    let k=self.binding().seat() as int;let row=final(r).rows()[k];
                    &&& final(r).rows()==old(r).rows().update(k,row)
                    &&& old(r).ledger().base().view().at(k as usize).pending()==Some(d.returned())
                    &&& old(r).ledger().base().view().at(k as usize).released()
                    &&& row.submitted()==old(r).rows()[k].submitted()
                    &&& if d is Qualified {
                        row.phase()==Phase::Completed && row.completed()==Some(d.returned().record@)
                            && final(r).log()==old(r).log().push(final(r).log().last())
                    }else{row.phase()==Phase::ValidatedOnly && row.completed().is_none() && final(r).log()==old(r).log()}
                },
            },
    {
        let g=self.grant;let k=g.slot;
        if !r.located(&g){return None;}
        let ghost before=old(r).rows();let ghost log=old(r).log();proof{old(r).owner_history(k);}
        let mut row=r.replace(k,Registry::<G,P,H,X,A>::placeholder(g));let mut account=row.account.take().unwrap();
        let out=account.deliver(&mut r.ledger);
        match &out{
            Some(Delivered::Qualified(p))=>{
                row.phase=Ghost(Phase::Completed);row.record=Ghost(Some(p.record@));
                proof{
                let e=r.ledger.log().last();appended(log,e,g);
                let trace=for_grant(r.ledger.log(),g);
                assert(kinds(trace) =~= seq![Kind::Connect,Kind::Submit,Kind::Complete]);
            }},
            Some(Delivered::Unmatched(_))=>{row.phase=Ghost(Phase::ValidatedOnly);},
            None=>{},
        }
        row.account=Some(account);
        proof{
            assert(row_ok(row,k as int,r.ledger.log()));maintain(before,log,k,row,r.ledger.log());
        }
        r.replace(k,row);assert(r.rows() =~= before.update(k as int,row));
        proof{foreign_rows(before,r.rows(),log,r.log(),k,g);}
        out
    }

    // Drop the actual Account, retaining its immutable proof history. The
    // native service and public wire can still advance their own endpoint.
    pub fn retire<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
        self,r:&mut Registry<'b,G,P,H,X,A>)->(removed:bool) where G::Reply:SecondReply,
        requires old(r).valid(),ensures final(r).valid(),final(r).ledger()==old(r).ledger(),if removed {
            let k=self.binding().seat() as int;let oldrow=old(r).rows()[k];let newrow=final(r).rows()[k];
            &&& oldrow.live().is_some() && newrow.live().is_none() && newrow.phase()==oldrow.phase()
            &&& newrow.submitted()==oldrow.submitted() && newrow.completed()==oldrow.completed()
            &&& newrow.binding()==oldrow.binding() && final(r).rows()==old(r).rows().update(k,newrow)
        }else{*final(r)==*old(r)},
    {
        let g=self.grant;let k=g.slot;
        if !r.located(&g){return false;}
        let ghost before=old(r).rows();let ghost log=old(r).log();proof{old(r).owner_history(k);}
        let mut row=r.replace(k,Registry::<G,P,H,X,A>::placeholder(g));row.account=None;
        proof{maintain(before,log,k,row,log);}
        r.replace(k,row);assert(r.rows() =~= before.update(k as int,row));
        true
    }
}

pub struct Wire<'a,'b,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>{
    r:&'a mut Registry<'b,G,P,H,X,A>,slot:usize,
}
impl<'b,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler> Registry<'b,G,P,H,X,A> where G::Reply:SecondReply {
    pub fn wire_at(&mut self,k:usize,side:Side,e:WireEvent)->(out:(Outcome,Option<ReceiptWork>))
        requires old(self).valid(),ensures final(self).valid(),final(self).rows()==old(self).rows(),final(self).log()==old(self).log(),
    {
        match self.ledger.inner.store.apply(k,SharedOp::Wire(side,e)) {
            SharedOutcome::Wire(out,work)=>(out,work),_=>(Outcome::Unavailable,None),
        }
    }
    pub fn finish_at(&mut self,k:usize)
        requires old(self).valid(),ensures final(self).valid(),final(self).rows()==old(self).rows(),final(self).log()==old(self).log(),
    {self.ledger.inner.store.apply(k,SharedOp::Finish);}
    pub fn public(&mut self,k:usize)->(w:Wire<'_,'b,G,P,H,X,A>)
        ensures w.view()==*old(self),w.index()==k,*final(self)==w.returned(),
    {Wire{r:self,slot:k}}
}
impl<'a,'b,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler> Wire<'a,'b,G,P,H,X,A> where G::Reply:SecondReply {
    pub closed spec fn view(&self)->Registry<'b,G,P,H,X,A>{*self.r}
    pub closed spec fn index(&self)->usize{self.slot}
    #[verifier::prophetic]
    pub closed spec fn returned(self)->Registry<'b,G,P,H,X,A>{*final(self.r)}
    pub fn wire(&mut self,side:Side,e:WireEvent)->(out:(Outcome,Option<ReceiptWork>))
        requires old(self).view().valid(),
        ensures final(self).view().valid(),final(self).view().rows()==old(self).view().rows(),final(self).view().log()==old(self).view().log(),
            final(self).index()==old(self).index(),
    {
        self.r.wire_at(self.slot,side,e)
    }
    pub fn finish(&mut self)
        requires old(self).view().valid(),
        ensures final(self).view().valid(),final(self).view().rows()==old(self).view().rows(),final(self).view().log()==old(self).view().log(),
            final(self).index()==old(self).index(),
    {
        self.r.finish_at(self.slot);
    }
    pub fn next(&mut self,side:Side,writing:bool)->Option<usize>
        requires old(self).view().valid(),
        ensures final(self).view().valid(),final(self).view().rows()==old(self).view().rows(),final(self).view().log()==old(self).view().log(),
            final(self).index()==old(self).index(),
    {self.r.ledger.public(self.slot).next(side,writing)}
}
}
