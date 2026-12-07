// An owned registry of the actual Account objects. The external capability
// carries the full immutable grant and the same invariant lifetime as its hub.
use super::*;
use super::Event as PrivateEvent;
use crate::Event as WireEvent;
verus! {
pub struct Client<'b>{ grant:Grant, brand:Invariant<'b> }
pub struct Issued<'b>{pub client:Client<'b>,pub service:ServicePort<'b>,pub wire:usize}
pub struct Row<'b>{
    grant:Grant, account:Option<Account<'b>>, phase:Ghost<Phase>,
    body:Ghost<Option<Seq<u8>>>,record:Ghost<Option<Seq<u8>>>,
}
impl<'b> Client<'b>{pub closed spec fn binding(&self)->Grant{self.grant}}
impl<'b> Row<'b>{
    pub closed spec fn binding(&self)->Grant{self.grant}
    pub closed spec fn live(&self)->Option<Account<'b>>{self.account}
    pub closed spec fn phase(&self)->Phase{self.phase@}
    pub closed spec fn submitted(&self)->Option<Seq<u8>>{self.body@}
    pub closed spec fn completed(&self)->Option<Seq<u8>>{self.record@}
}
pub open spec fn for_grant<A:Handler>(log:Seq<PrivateEvent<A>>,g:Grant)->Seq<PrivateEvent<A>> {
    log.filter(|e:PrivateEvent<A>| e.grant()==g)
}
pub open spec fn kinds<A:Handler>(trace:Seq<PrivateEvent<A>>)->Seq<Kind> {
    trace.map(|i:int,e:PrivateEvent<A>| match e {PrivateEvent::Connect(..)=>Kind::Connect,
        PrivateEvent::Submit(..)=>Kind::Submit,PrivateEvent::Complete(..)=>Kind::Complete})
}
pub open spec fn represents<A:Handler>(r:Row,trace:Seq<PrivateEvent<A>>)->bool{
    let g=r.binding();
    &&& trace.len()>=1 && (trace[0] matches PrivateEvent::Connect(gg,_,_) && gg==g)
    &&& if r.phase()==Phase::Connected {trace.len()==1 && r.submitted().is_none() && r.completed().is_none()} else {
        &&& trace.len()>=2 && (trace[1] matches PrivateEvent::Submit(gg,b) && gg==g && r.submitted()==Some(b))
        &&& if r.phase()==Phase::Completed {trace.len()==3 && (trace[2] matches PrivateEvent::Complete(gg,b,rec,_,_,_,_)
            && gg==g && Some(b)==r.submitted() && Some(rec)==r.completed())} else {trace.len()==2 && r.completed().is_none()}
    }
    &&& r.live() matches Some(a) ==> a.grant()==g && a.phase()==r.phase() && a.disciplined() && a.history()==kinds(trace)
        && (a.phase()==Phase::Submitted ==> Some(a.body())==r.submitted())
}
pub open spec fn audit<A:Handler>(rows:Seq<Row>,log:Seq<PrivateEvent<A>>)->bool {
    &&& forall|i:int| 0<=i<rows.len() ==> #[trigger] row_ok(rows[i],i,log)
    &&& forall|j:int| 0<=j<log.len() ==> #[trigger] registered(rows,log[j])
}
pub open spec fn row_ok<A:Handler>(r:Row,i:int,log:Seq<PrivateEvent<A>>)->bool {
    r.binding().seat()==i && represents(r,for_grant(log,r.binding()))
}
pub open spec fn registered<A:Handler>(rows:Seq<Row>,e:PrivateEvent<A>)->bool {
    let k=e.grant().seat() as int;
    0<=k<rows.len() && rows[k].binding()==e.grant()
}
proof fn appended<A:Handler>(log:Seq<PrivateEvent<A>>,e:PrivateEvent<A>,g:Grant)
    ensures for_grant(log.push(e),g)==if e.grant()==g {for_grant(log,g).push(e)} else {for_grant(log,g)},
{log.lemma_filter_push(e,|v:PrivateEvent<A>| v.grant()==g);}
proof fn no_match<A:Handler>(rows:Seq<Row>,log:Seq<PrivateEvent<A>>,g:Grant)
    requires g.seat()>=rows.len(),forall|i:int| 0<=i<log.len() ==> #[trigger] registered(rows,log[i]),
    ensures for_grant(log,g).len()==0,
    decreases log.len(),
{
    if log.len()>0{
        let p=log.drop_last();let e=log.last();
        assert forall|i:int| 0<=i<p.len() implies #[trigger] registered(rows,p[i]) by {assert(registered(rows,log[i]));}
        no_match(rows,p,g);assert(registered(rows,log[log.len() as int-1]));assert(p.push(e) =~= log);appended(p,e,g);
    }else{assert(log =~= Seq::<PrivateEvent<A>>::empty());}
}
proof fn maintain<A:Handler>(rows:Seq<Row>,old_log:Seq<PrivateEvent<A>>,k:usize,row:Row,log:Seq<PrivateEvent<A>>)
    requires audit(rows,old_log),k<=rows.len(),row.binding().seat()==k,
        k<rows.len() ==> rows[k as int].binding()==row.binding(),
        row_ok(row,k as int,log),
        log==old_log || (log==old_log.push(log.last()) && log.last().grant()==row.binding()),
    ensures audit(if k==rows.len(){rows.push(row)}else{rows.update(k as int,row)},log),
{
    let next=if k==rows.len(){rows.push(row)}else{rows.update(k as int,row)};
    assert forall|i:int| 0<=i<next.len() implies #[trigger] row_ok(next[i],i,log) by {
        if i!=k{
            assert(row_ok(rows[i],i,old_log));assert(rows[i].binding()!=row.binding());
            if log!=old_log{appended(old_log,log.last(),rows[i].binding());}
        }
    }
    assert forall|i:int| 0<=i<log.len() implies #[trigger] registered(next,log[i]) by {
        if i<old_log.len(){assert(registered(rows,old_log[i]));assert(log[i]==old_log[i]);}
    }
}
pub struct Registry<'b,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>{
    ledger:Ledger<'b,G,P,H,X,A>,rows:Vec<Row<'b>>,
}
impl<'b,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>
Registry<'b,G,P,H,X,A> where G::Reply:SecondReply {
    pub closed spec fn ledger(&self)->Ledger<'b,G,P,H,X,A>{self.ledger}
    pub closed spec fn rows(&self)->Seq<Row<'b>>{self.rows@}
    pub open spec fn log(&self)->Seq<PrivateEvent<A>>{self.ledger().log()}
    pub open spec fn valid(&self)->bool{
        self.ledger().valid() && self.rows().len()==self.ledger().base().view().entries().len() && audit(self.rows(),self.log())
    }
    pub proof fn owner_history(&self,k:usize)
        requires self.valid(),k<self.rows().len(),
        ensures self.rows()[k as int].binding().seat()==k,
            represents(self.rows()[k as int],for_grant(self.log(),self.rows()[k as int].binding())),
            self.rows()[k as int].live() matches Some(a) ==> a.history()==kinds(for_grant(self.log(),a.grant()))
              && (a.phase()==Phase::Submitted ==> Some(a.body())==self.rows()[k as int].submitted()),
    {assert(row_ok(self.rows()[k as int],k as int,self.log()));}
    pub fn bind(factory:Factory<'b>,s:Scheduler<G,P,H>)->(r:(Self,Registrar<'b>))
        requires s.valid(),ensures r.0.valid(),r.0.rows().len()==0,r.0.log().len()==0,
    {
        let (ledger,registrar)=Ledger::bind(factory,s);
        (Self{ledger,rows:Vec::new()},registrar)
    }
    pub fn connect(&mut self,reg:&Registrar<'b>,pool:&mut ResidentPool<X>,a:usize,c:usize,handler:A,id:[u8;8],mr:usize,ms:usize)
        ->(out:Option<Issued<'b>>)
        requires old(self).valid(),old(pool).valid(),handler.ready(),
        ensures final(self).valid(),final(pool).valid(),match out{
            None=>final(self).rows()==old(self).rows() && final(self).log()==old(self).log() && final(pool).rows()==old(pool).rows(),
            Some(handles)=>{
                let g=handles.client.binding();let added=final(self).rows()[g.seat() as int];
                &&& g==handles.service.binding() && g.seat()==old(self).rows().len() && handles.wire==g.seat()
                &&& foreign(old(self).rows(),final(self).rows(),old(self).log(),final(self).log(),g.seat())
                &&& g.address()==(a,c) && g.request_id()==id@ && added.binding()==g && added.live().is_some()
                &&& final(self).rows()==old(self).rows().push(added) && final(self).log()==old(self).log().push(final(self).log().last())
                &&& for_grant(final(self).log(),g)==seq![final(self).log().last()] && final(self).log().last() is Connect
            }
        },
    {
        let v=self.ledger.connect(reg,pool,a,c,handler,id,mr,ms)?;
        let grant=v.client.port.grant;let k=v.wire;
        let row=Row{grant,account:Some(v.client),phase:Ghost(Phase::Connected),body:Ghost(None),record:Ghost(None)};
        proof {
            let old_log=old(self).log();let e=self.ledger.log().last();
            no_match(old(self).rows(),old_log,grant);
            appended(old_log,e,grant);let t=for_grant(self.ledger.log(),grant);
            assert(t =~= seq![e]);assert(kinds(t) =~= seq![Kind::Connect]);
            assert(row_ok(row,k as int,self.ledger.log()));
            maintain(old(self).rows(),old_log,k,row,self.ledger.log());
        }
        self.rows.push(row);
        proof{foreign_rows(old(self).rows(),self.rows(),old(self).log(),self.log(),k,grant);}
        Some(Issued{client:Client{grant,brand:PhantomData},service:v.service,wire:k})
    }
    fn located(&self,g:&Grant)->(yes:bool)
        ensures yes==(g.seat()<self.rows().len() && self.rows()[g.seat() as int].binding()==*g && self.rows()[g.seat() as int].live().is_some()),
    {
        if g.slot>=self.rows.len(){return false;}
        let r=&self.rows[g.slot];
        let same=policy::same_bytes(&r.grant.id,&g.id);
        if same {assert(r.grant.id==g.id);}
        r.account.is_some() && r.grant.slot==g.slot && r.grant.attempt==g.attempt && r.grant.context==g.context && same
    }
    fn replace(&mut self,k:usize,row:Row<'b>)->(prior:Row<'b>)
        requires k<old(self).rows().len(),
        ensures final(self).ledger()==old(self).ledger(),final(self).rows()==old(self).rows().update(k as int,row),
            prior==old(self).rows()[k as int],
    {let mut prev=row;self.rows.set_and_swap(k,&mut prev);prev}
    fn placeholder(g:Grant)->(r:Row<'b>)
    {Row{grant:g,account:None,phase:Ghost(Phase::Connected),body:Ghost(None),record:Ghost(None)}}
    pub fn serve(&mut self,port:&ServicePort<'b>,mode:ReleaseMode)
        requires old(self).valid(),ensures final(self).valid(),final(self).rows()==old(self).rows(),final(self).log()==old(self).log(),
    {self.ledger.serve(port,mode);}
}
}
