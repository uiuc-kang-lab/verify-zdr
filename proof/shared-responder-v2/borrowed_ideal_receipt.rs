//! Protected experiment-side adapter. Only a genuine, accepted old submission can install this V2 private port.
use vstd::prelude::*;
use ideal_port_boundary::{composition::Handler as IdealHandler,noise_nk::Primitives as Noise,source_transport_handoff::pool::Pool};
use application_scheduler::{SecondReply,PrivateResponse,application_lane::Digest,
    flight_sessions::{TrafficOracle,first_read_pool::flight_stream::flight_history::PublicProjection},
    private_ports::{Registrar,Grant,ServicePort,ideal_port_events::{Account,Ledger,Phase,Event}}};
use super::{Checkpoint,PrivatePort,PrivateResult,Submission,owned_records::{Buffers,Part}};
#[cfg(verus_keep_ghost)] use joint_environment::{PrivateReply,Reply};
#[cfg(verus_keep_ghost)] use joint_port_delivery::{answer,completion_delta};

verus! {
pub struct Connected<'b>{account:Account<'b>,id:[u8;8]}
impl<'b> Connected<'b>{
    pub closed spec fn account(&self)->Account<'b>{self.account}
    pub closed spec fn id(&self)->[u8;8]{self.id}
    pub open spec fn valid(&self)->bool {
        self.account().disciplined() && self.account().phase()==Phase::Connected &&
        self.id()@==self.account().grant().request_id()
    }
}
/// Protected Connect. The old registrar checks the addressed scheduler and resident channel;
/// its returned linear account is the only source of this private handle.
pub fn connect<'b,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler>(
    l:&mut Ledger<'b,G,P,D,X,A>,r:&Registrar<'b>,pool:&mut Pool<X>,a:usize,c:usize,
    handler:A,id:[u8;8],rq:usize,rs:usize)->(res:Option<(Connected<'b>,ServicePort<'b>,usize)>)
    where G::Reply:SecondReply,
    requires old(l).valid(),old(pool).valid(),handler.ready(),
    ensures final(l).valid(),final(pool).valid(),res matches Some((p,s,wire)) ==> ({
        let g=p.account().grant();
        &&& p.valid() && p.id()==id && g.address()==(a,c) && s.binding()==g && wire==g.seat()
        &&& final(l).log().last().grant()==g && final(l).log().last() is Connect
    }),
{
    let row=l.connect(r,pool,a,c,handler,id,rq,rs)?;
    Some((Connected{account:row.client,id},row.service,row.wire))
}

pub struct Accepted<'b>{account:Account<'b>,id:[u8;8],body:Vec<u8>}
impl<'b> Accepted<'b>{
    pub closed spec fn account(&self)->Account<'b>{self.account}
    pub closed spec fn id(&self)->[u8;8]{self.id}
    pub closed spec fn body(&self)->Seq<u8>{self.body@}
    pub open spec fn valid(&self)->bool {self.account().disciplined() &&
        self.account().phase()==Phase::Submitted && self.body().len()<=61440 && self.body()==self.account().body() &&
        self.id()@==self.account().grant().request_id()}
}
impl<'b> Connected<'b>{
    /// The identical private bytes are submitted to the original account and retained for V2.
    pub fn submit<G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler>(mut self,
        l:&mut Ledger<'b,G,P,D,X,A>,body:Vec<u8>)->(res:Result<Accepted<'b>,Self>)
        where G::Reply:SecondReply,
        requires self.valid(),old(l).valid(),ensures final(l).valid(),match res {
            Ok(p)=>p.valid() && p.id()==self.id() && p.body()==body@ &&
                p.account().grant()==self.account().grant() &&
                final(l).log()==old(l).log().push(Event::Submit(self.account().grant(),body@)),
            Err(p)=>p==self && final(l).log()==old(l).log(),
        },
    {
        if !self.account.submit(l,&body){return Err(self);}
        Ok(Accepted{account:self.account,id:self.id,body})
    }
}

// The old ledger stays separately owned and can serve its other rows.
pub struct Port<'b>{
    held:Option<Accepted<'b>>,origin:Ghost<Grant>,id:[u8;8],body:Vec<u8>,buffers:Buffers,read:bool,values:Vec<Vec<u8>>,legacy:Vec<PrivateResponse>,
}
impl<'b> Port<'b>{
    pub closed spec fn held(&self)->Option<Accepted<'b>>{self.held}
    pub closed spec fn grant(&self)->Grant{self.origin@}
    pub closed spec fn id(&self)->[u8;8]{self.id}
    pub closed spec fn body(&self)->Seq<u8>{self.body@}
    pub closed spec fn consumed(&self)->bool{self.read}
    pub closed spec fn legacy_returns(&self)->Seq<PrivateResponse>{self.legacy@}
    pub closed spec fn records(&self)->Seq<Seq<u8>>{self.values@.map(|i:int,v:Vec<u8>|v@)}
    #[verifier::type_invariant]
    spec fn wf(&self)->bool{
        self.grant().request_id()==self.id@ && (self.held matches Some(p) ==> p.valid() &&
            p.account().grant()==self.grant() && p.id()==self.id && p.body()==self.body@)
    }
    pub fn install(accepted:Accepted<'b>,buffers:Buffers)->(p:Self)
        requires accepted.valid(),ensures p.held()==Some(accepted) && p.grant()==accepted.account().grant() && p.id()==accepted.id() &&
          p.body()==accepted.body() && !p.consumed() && p.records().len()==0 && p.legacy_returns().len()==0,
    {
        let mut body=Vec::new();body.extend_from_slice(accepted.body.as_slice());assert(body@ =~= accepted.body());let id=accepted.id;
        let origin=Ghost(accepted.account().grant());
        Self{held:Some(accepted),origin,id,body,buffers,read:false,values:Vec::new(),legacy:Vec::new()}
    }
    pub open spec fn post_receipt<H:Checkpoint>(&self,next:&Self,v:PrivateResult<H>)->bool {
        let g=self.grant();let q=v.order();
        &&& self.legacy_returns()==next.legacy_returns() && self.held()==next.held() && self.grant()==next.grant() && self.id()==next.id() && self.body()==next.body()
        &&& self.id()@==g.request_id() && q.id()==self.id() && q.request()==seq![1u8]+g.request_id()+self.body()
        &&& q.home()==g.seat() && v.flush().part()==Part::Done && next.records()==self.records().push(v.response().produced().bytes())
    }
}

impl<'b,H:Checkpoint> PrivatePort<H> for Port<'b>{
    closed spec fn address(&self)->nat{self.grant().seat() as nat}
    closed spec fn submitted(&self)->Seq<([u8;8],Seq<u8>)>{if self.read{seq![(self.id,self.body@)]}else{Seq::empty()}}
    closed spec fn delivered(&self)->Seq<Seq<u8>>{self.records()}
    closed spec fn completed(&self,next:&Self,v:PrivateResult<H>)->bool{self.post_receipt(next,v)}
    fn read(&mut self)->(r:Option<Submission>){
        proof{use_type_invariant(&*self);}
        if self.read{return None;}
        let mut body=Vec::new();body.extend_from_slice(self.body.as_slice());assert(body@ =~= self.body@);
        assert(seq![(self.id,self.body@)] =~= Seq::<([u8;8],Seq<u8>)>::empty().push((self.id,body@)));
        self.read=true;Some(Submission{id:self.id,body,buffers:self.buffers})
    }
    fn complete(&mut self,value:PrivateResult<H>){
        proof {
            use_type_invariant(&*self);
            let q=value.order();
            assert(q.request().take(9) =~= seq![1u8]+q.id()@);
            assert(q.request()==q.request().take(9)+q.request().skip(9));
        }
        let original=value.record();let mut copy=Vec::new();copy.extend_from_slice(original);assert(copy@ =~= original@);
        let mut values=Vec::new();std::mem::swap(&mut self.values,&mut values);values.push(copy);self.values=values;
        assert(self.values@==old(self).values@.push(copy));
        assert forall|i:int| 0<=i<self.records().len() implies #[trigger] self.records()[i]==old(self).records().push(original@)[i] by {
            if i<old(self).values.len(){assert(self.values@[i]==old(self).values@[i]);}
            else{assert(self.values@[i]==copy);}
        }
        assert(self.records() =~= old(self).records().push(original@));
    }
}

/// A private call receipt contains the actual account after the call and its original return.
pub struct Call<'b>{pub after:Account<'b>,pub response:Option<PrivateResponse>}

pub open spec fn private_cut<'b,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler,H:Checkpoint>(
    port:Port<'b>,next:Port<'b>,prior:Ledger<'b,G,P,D,X,A>,later:Ledger<'b,G,P,D,X,A>,v:PrivateResult<H>,
    called:Option<Call<'b>>)->bool where G::Reply:SecondReply,
{
    let g=port.grant();let record=v.response().produced().bytes();
    let ideal=completion_delta(prior.log(),later.log());
    &&& next.grant()==g && port.id()@==g.request_id()
    &&& v.order().home()==g.seat() && v.order().request()==seq![1u8]+g.request_id()+port.body()
    &&& v.flush().part()==Part::Done && next.records()==port.records().push(record)
    &&& called.is_some()==port.held().is_some() && next.held().is_none()
    &&& match called {
        None=>later==prior && ideal.len()==0 && next.legacy_returns()==port.legacy_returns(),
        Some(c)=>{
            let original=port.held().unwrap().account();
            &&& next.legacy_returns()==match c.response {Some(x)=>port.legacy_returns().push(x),None=>port.legacy_returns()}
            &&& original.grant()==g && original.body()==port.body() && c.after.grant()==g
            &&& c.response.is_some()==(prior.base().matches(g) && prior.base().view().at(g.seat()).released())
            &&& (c.response.is_none() ==> c.after==original && ideal.len()==0)
            &&& ((answer(g,record)!=ideal)==(c.response.is_none() || c.after.phase()==Phase::ValidatedOnly || c.response.unwrap().record@!=record))
            &&& (answer(g,record)==ideal ==> later.log().last().permitted() &&
                (later.log().last() matches Event::Complete(who,body,bytes,_,_,_,_) && who==g && body==port.body() && bytes==record) &&
                ideal==seq![PrivateReply{address:g.address(),reply:Reply::Record(record)}])
        },
    }
}

/// Both sides use their actual completion on this scheduled step. No host getter reaches a port.
/// The independently held ledger is only borrowed during the attempt.
pub fn after_receipt<'c,'b,C:confined_boundary::client::Primitives,N:issued_outputs::RawPort,
    R:run_custody::ApplicationRoute,H:Checkpoint,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler>(
    app:&mut super::Sessions<'c,C,N,R,H,Port<'b>>,socket:usize,l:&mut Ledger<'b,G,P,D,X,A>)
    ->(out:(bool,Ghost<Option<(PrivateResult<H>,Option<Call<'b>>)>>)) where G::Reply:SecondReply,
    requires old(app).valid(),old(l).valid(),
    ensures final(app).valid(),final(l).valid(),final(app).log()==old(app).log(),out.0==out.1@.is_some(),
        out.0==(socket<old(app).seats().len() && (old(app).seats()[socket as int].account() matches super::Account::Active(w)
            && (w.receipt_write() matches Some(wr) && wr.part()==Part::Done))),
        !out.0 ==> final(app).seats()==old(app).seats() && *final(l)==*old(l),
        forall|i:int| 0<=i<old(app).seats().len() && i!=socket ==> #[trigger] final(app).seats()[i]==old(app).seats()[i],
        out.1@ matches Some((v,c)) ==> ({
            let p=old(app).seats()[socket as int].port();let next=final(app).seats()[socket as int].port();
            &&& v.valid::<C>() && v.order().socket()==socket && v.receipt().cut().is_prefix_of(final(app).log())
            &&& private_cut(p,next,*old(l),*final(l),v,c)
        }),
{
    let (completed,Ghost(value))=app.complete(socket);
    if !completed{return (false,Ghost(None));}
    let ghost v=value.unwrap();let ghost before=*app;
    let p=&mut app.seats[socket].port;
    proof {use_type_invariant(&*p);}
    let held=p.held.take();
    let ghost mut saved:Option<Call<'b>>=None;
    if let Some(row)=held {
        let mut account=row.account;
        let actual=joint_port_delivery::deliver(&mut account,l);
        proof {
            let g=account.grant();let record=v.response().produced().bytes();
            let ghost private=actual;
            if let Some(x)=private {
                if account.phase()!=Phase::ValidatedOnly{
                    assert((answer(g,record)==answer(g,x.record@))==(record==x.record@)) by {
                        if answer(g,record)==answer(g,x.record@){assert(answer(g,record)[0]==answer(g,x.record@)[0]);}
                    }
                }
            }
            saved=Some(Call{after:account,response:private});
        }
        if let Some(x)=actual {
            let mut backlog=Vec::new();std::mem::swap(&mut p.legacy,&mut backlog);
            backlog.push(x);p.legacy=backlog;
        }
    }
    proof {
        app.keep(&before,Some(socket));app.establish();
    }
    (true,Ghost(Some((v,saved))))
}
}
