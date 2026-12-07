// One scheduler owns the wire/game state. A parked owner retains the private
// fields of its admitted protected conversation, including its response origin.
verus! {
pub struct Parked<X:ResidentPrimitives,A:Handler> {
    client:ResidentChannel<X>, service:ServiceEndpoint<ResidentChannel<X>,A>,
    attempt:usize, id:[u8;8], max_request:usize,max_response:usize,
    pending:Option<PrivateResponse>,released:bool,origin:Ghost<Option<int>>,
}
pub struct Entry<X:ResidentPrimitives,A:Handler> { attempt:usize, context:usize, private:Option<Parked<X,A>> }
pub struct SharedConversations<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler> {
    scheduler:Option<Scheduler<G,P,H>>, rows:Vec<Entry<X,A>>,
}
pub enum SharedOp<'a> {Request(&'a [u8]), Serve(ReleaseMode), Finish, Wire(Side,Event<'a>)}
type Conversation<G,P,H,X,A> = ProtectedConversation<G,P,H,ResidentChannel<X>,ResidentChannel<X>,A>;

impl<X:ResidentPrimitives,A:Handler> Parked<X,A> {
    pub closed spec fn attempt(&self)->usize {self.attempt}
    pub closed spec fn context(&self)->usize {self.service.id()}
    pub closed spec fn id(&self)->Seq<u8>{self.id@}
    pub closed spec fn receiver(&self)->ResidentChannel<X>{self.client}
    pub closed spec fn service(&self)->ServiceEndpoint<ResidentChannel<X>,A>{self.service}
    pub closed spec fn pending(&self)->Option<PrivateResponse>{self.pending}
    pub closed spec fn released(&self)->bool{self.released}
    pub closed spec fn origin(&self)->Option<int>{self.origin@}
    pub closed spec fn request_limit(&self)->usize{self.max_request}
    pub closed spec fn response_limit(&self)->usize{self.max_response}
    pub closed spec fn joined<G:TrafficOracle,P:PublicProjection,H:Digest>(&self,s:Scheduler<G,P,H>)->Conversation<G,P,H,X,A> {
        ProtectedConversation{owner:ServiceOwner{inner:s},client:self.client,service:self.service,attempt:self.attempt,request_id:self.id,
            max_request:self.max_request,max_response:self.max_response,pending:self.pending,released:self.released,origin:self.origin}
    }
    fn resume<G:TrafficOracle,P:PublicProjection,H:Digest>(self,s:Scheduler<G,P,H>)->(c:Conversation<G,P,H,X,A>)
        ensures c==self.joined(s),
    {
        ProtectedConversation{owner:ServiceOwner{inner:s},client:self.client,service:self.service,attempt:self.attempt,request_id:self.id,
            max_request:self.max_request,max_response:self.max_response,pending:self.pending,released:self.released,origin:self.origin}
    }
    fn park<G:TrafficOracle,P:PublicProjection,H:Digest>(c:Conversation<G,P,H,X,A>)->(r:(Scheduler<G,P,H>,Self))
        ensures r.1.joined(r.0)==c,
    {
        (c.owner.inner,Self{client:c.client,service:c.service,attempt:c.attempt,id:c.request_id,
            max_request:c.max_request,max_response:c.max_response,pending:c.pending,released:c.released,origin:c.origin})
    }
}
impl<X:ResidentPrimitives,A:Handler> Entry<X,A> {
    pub closed spec fn addr(&self)->(usize,usize){(self.attempt,self.context)}
    pub open spec fn available(&self,a:usize,c:usize)->bool {self.addr().0!=a && self.addr().1!=c}
    pub open spec fn apart(&self,other:&Self)->bool {self.available(other.addr().0,other.addr().1)}
    pub closed spec fn row(&self)->Option<Parked<X,A>>{self.private}
}
impl<G:TrafficOracle,P:PublicProjection,H:Digest,C:Transport,T:Transport,A:Handler>
ProtectedConversation<G,P,H,C,T,A> where G::Reply:SecondReply {
    pub closed spec fn shared_scheduler(&self)->Scheduler<G,P,H>{self.owner.inner}
    pub closed spec fn same_identity(&self,prior:&Self)->bool {
        self.attempt_id()==prior.attempt_id() && self.endpoint().id()==prior.endpoint().id()
            && self.id()==prior.id() && self.request_limit()==prior.request_limit() && self.limit()==prior.limit()
            && self.receiver().session()==prior.receiver().session() && self.receiver().transcript()==prior.receiver().transcript()
            && self.endpoint().crypto().session()==prior.endpoint().crypto().session() && self.endpoint().crypto().transcript()==prior.endpoint().crypto().transcript()
    }
}
impl<G:TrafficOracle,P:PublicProjection,H:Digest> Scheduler<G,P,H> where G::Reply:SecondReply {
    pub open spec fn continued(&self,prior:&Self)->bool {prior.applications().is_prefix_of(self.applications())}
}
impl<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>
SharedConversations<G,P,H,X,A> where G::Reply:SecondReply {
    pub closed spec fn machine(&self)->Scheduler<G,P,H>{self.scheduler.unwrap()}
    pub closed spec fn entries(&self)->Seq<Entry<X,A>>{self.rows@}
    pub open spec fn fits(row:Entry<X,A>,s:Scheduler<G,P,H>)->bool {
        row.row() matches Some(p) ==> p.attempt()==row.addr().0 && p.context()==row.addr().1 && p.joined(s).valid()
    }
    pub open spec fn separated(rows:Seq<Entry<X,A>>)->bool {
        forall|i:int,j:int| 0<=i<j<rows.len() ==> #[trigger] rows[i].apart(&rows[j])
    }
    pub closed spec fn valid(&self)->bool {
        self.scheduler.is_some() && self.machine().valid() && Self::separated(self.entries())
            && forall|i:int| 0<=i<self.entries().len() ==> #[trigger] Self::fits(self.entries()[i],self.machine())
    }
    pub fn new(s:Scheduler<G,P,H>)->(v:Self)
        requires s.valid(), ensures v.valid(),v.machine()==s,v.entries().len()==0,
    {Self{scheduler:Some(s),rows:Vec::new()}}
    fn free(&self,a:usize,c:usize)->(yes:bool)
        ensures yes==(forall|i:int| 0<=i<self.entries().len() ==> #[trigger] self.entries()[i].available(a,c)),
    {
        let mut i=0;
        while i<self.rows.len()
            invariant i<=self.rows.len(),forall|j:int| 0<=j<i ==> #[trigger] self.entries()[j].available(a,c),
            decreases self.rows.len()-i,
        {
            assert(self.entries()[i as int].addr()==(self.rows@[i as int].attempt,self.rows@[i as int].context));
            if self.rows[i].attempt==a || self.rows[i].context==c {
                assert(!self.entries()[i as int].available(a,c));return false;
            }
            assert(self.entries()[i as int].available(a,c));
            i+=1;
        }
        true
    }
    pub fn admit(&mut self,pool:&mut ResidentPool<X>,a:usize,c:usize,handler:A,id:[u8;8],mr:usize,ms:usize)->(out:Option<usize>)
        requires old(self).valid(),old(pool).valid(),handler.ready(),
        ensures final(self).valid(),final(pool).valid(),final(self).machine()==old(self).machine(),
            match out {
                None=>*final(self)==*old(self) && final(pool).rows()==old(pool).rows(),
                Some(k)=>{
                    let e=final(self).entries()[k as int]; let p=e.row().unwrap();
                    &&& k==old(self).entries().len() && final(self).entries()==old(self).entries().push(e)
                    &&& e.addr()==(a,c) && e.row().is_some() && p.id()==id@ && p.service().producer()==handler
                    &&& !p.released() && p.pending().is_none() && p.request_limit()==mr && p.response_limit()==ms
                    &&& a<old(pool).rows().len()
                    &&& old(pool).rows()[a as int] matches Resident::Application(pair)
                        && pair.client()==p.receiver() && pair.server()==p.service().crypto()
                    &&& final(pool).rows()==old(pool).rows().update(a as int,Resident::Closed)
                    &&& old(self).machine().joins(a,c,p.receiver().transcript()) && old(self).machine().protected_context(a)==c
                }
            },
    {
        if !self.free(a,c) {return None;}
        let s=self.scheduler.take().unwrap();
        match admit_resident(s,pool,a,c,handler,id,mr,ms) {
            Err(s)=>{self.scheduler=Some(s);None},
            Ok(ticket)=>{
                let (s,row)=Parked::park(ticket.conversation);
                self.scheduler=Some(s);
                let k=self.rows.len();
                self.rows.push(Entry{attempt:a,context:c,private:Some(row)});
                assert(Self::fits(self.rows@[k as int],s));
                assert forall|i:int| 0<=i<self.rows.len() implies #[trigger] Self::fits(self.rows@[i],s) by {
                    if i<k {assert(Self::fits(old(self).entries()[i],old(self).machine()));}
                }
                assert forall|i:int,j:int| 0<=i<j<self.rows.len() implies #[trigger] self.rows@[i].apart(&self.rows@[j]) by {
                    if j==k {assert(old(self).entries()[i].available(a,c));}
                    else {assert(old(self).entries()[i].apart(&old(self).entries()[j]));}
                }
                Some(k)
            }
        }
    }

    proof fn preserve_foreign(row:Entry<X,A>,before:Scheduler<G,P,H>,after:Scheduler<G,P,H>,side:Side,id:usize)
        requires Self::fits(row,before),before.valid(),after.valid(),after.preserves_peers(&before,side,id),after.continued(&before),
            (side==Side::Client ==> id!=row.addr().0), (side==Side::Server ==> id!=row.addr().1),
        ensures Self::fits(row,after),
    {
        if let Some(p)=row.row() {
            let c=p.context();
            assert(row.addr().1==c);
            if side==Side::Client {assert(before.services==after.services);}
            else {
                assert(side==Side::Server && id!=c);
                if c<before.services.seats.len() {assert(before.services.seats@[c as int]==after.services.seats@[c as int]);}
            }
            assert(after.retained(c)==before.retained(c));
            if let Some(i)=p.origin() {
                let data=before.retained(c).unwrap();
                assert(recorded_response(before.applications(),i,c,data));
                assert(after.applications()[i]==before.applications()[i]);
                assert(recorded_response(after.applications(),i,c,data));
            }
            assert(p.joined(after).origin_valid());
        }
    }
}
}
