//! Two independently activated private receivers for one already accepted request.
use super::*;
use crate::Sessions;
use joint_environment::PrivateReply;
use confined_boundary::client;
use issued_outputs::RawPort;
use run_custody::ApplicationRoute;

verus! {
pub struct History<'b>{
    pending:Option<Accepted<'b>>,
    records:Vec<PrivateResponse>,
}
impl<'b> History<'b>{
    pub closed spec fn pending(&self)->Option<Accepted<'b>>{self.pending}
    pub closed spec fn records(&self)->Seq<PrivateResponse>{self.records@}
    pub open spec fn valid(&self,g:Grant,id:[u8;8],body:Seq<u8>)->bool{
        &&& g.request_id()==id@
        &&& self.pending() matches Some(p) ==> p.valid() && p.account().grant()==g && p.id()==id && p.body()==body
        &&& self.pending().is_some()==(self.records().len()==0)
        &&& self.records().len()<=1
    }
}
/// All three values are observations of this particular scheduled call.
pub struct LegacyStep{
    pub called:bool,pub phase:Option<Phase>,pub returned:Option<PrivateResponse>,pub observed:Seq<PrivateReply>,pub authorized:Seq<PrivateReply>,
}
pub open spec fn quiet()->LegacyStep{LegacyStep{called:false,phase:None,returned:None,observed:Seq::empty(),authorized:Seq::empty()}}

pub open spec fn attempted<'b,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler>(
    old:History<'b>,next:History<'b>,before:Ledger<'b,G,P,D,X,A>,after:Ledger<'b,G,P,D,X,A>,s:LegacyStep)->bool
    where G::Reply:SecondReply,
{
    &&& s.called==old.pending().is_some()
    &&& s.authorized==completion_delta(before.log(),after.log())
    &&& match old.pending(){
        None=>s==quiet() && old==next && before==after,
        Some(row)=>{
            let g=row.account().grant();
            let available=before.base().matches(g) && before.base().view().at(g.seat()).released();
            &&& s.observed==joint_port_delivery::returned(g,s.returned)
            &&& s.returned.is_some()==available && s.phase.is_some()
            &&& s.observed.len()==if available{1nat}else{0nat}
            &&& if !available {
                &&& s.phase==Some(Phase::Submitted) && old==next && before.base().view()==after.base().view()
                &&& s.authorized.len()==0
            }else{
                let p=next.records().last();
                &&& next.records()==old.records().push(p) && next.pending().is_none()
                &&& s.observed==answer(g,p.record@) && s.returned==Some(p)
                &&& before.base().view().at(g.seat()).pending()==Some(p) && !after.base().view().active(g.seat())
                &&& if s.phase!=Some(Phase::ValidatedOnly) {
                    &&& s.phase==Some(Phase::Completed)
                    &&& s.authorized==s.observed && after.log().last().permitted()
                    &&& after.log().last() matches Event::Complete(who,body,bytes,_,_,_,_) && who==g && body==row.body() && bytes==p.record@
                } else {s.authorized.len()==0 && !before.qualified(g,row.body())}
            }
        }
    }
}
impl<'b> History<'b>{
    /// Borrow the stored account for the original private operation. Only Some removes it.
    fn poll<G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler>(&mut self,l:&mut Ledger<'b,G,P,D,X,A>,
        Ghost(g):Ghost<Grant>,Ghost(id):Ghost<[u8;8]>,Ghost(body):Ghost<Seq<u8>>)->(r:Ghost<LegacyStep>)
        where G::Reply:SecondReply,
        requires old(self).valid(g,id,body),old(l).valid(),
        ensures final(self).valid(g,id,body),final(l).valid(),attempted(*old(self),*final(self),*old(l),*final(l),r@),
    {
        let Some(row)=&mut self.pending else{return Ghost(quiet());};
        let ghost account_before=row.account;
        let response=joint_port_delivery::deliver(&mut row.account,l);
        let ghost returned=response;let ghost after=row.account.phase();
        let ghost log=completion_delta(old(l).log(),l.log());
        let ghost observed=joint_port_delivery::returned(g,response);
        if let Some(p)=response {
            proof {
                assert(old(l).base().matches(g) && old(l).base().view().at(g.seat()).released());
                assert(old(l).base().view().at(g.seat()).pending()==Some(p));
                if after!=Phase::ValidatedOnly{
                    assert(l.log().last() matches Event::Complete(who,b,bytes,_,_,_,_) && who==g && b==body && bytes==p.record@);
                }
            }
            let _finished=self.pending.take();
            self.records.push(p);
        }else{
            assert(self.pending()==old(self).pending());
            assert(!old(l).base().matches(g) || !old(l).base().view().at(g.seat()).released());
            assert(l.base().view()==old(l).base().view());
        }
        Ghost(LegacyStep{called:true,phase:Some(after),returned,observed,authorized:log})
    }
}

/// Each box stays at its own address. A temporary pointer loan lets the selected private operation
/// borrow its receiver without sharing a mutable reference with the independent side.
pub struct Independent<'b>{
    wire:Option<Box<Port<'b>>>,private:Option<Box<History<'b>>>,
    origin:Ghost<(Grant,[u8;8],Seq<u8>)>,
}
impl<'b> Independent<'b>{
    pub closed spec fn client(&self)->Option<Port<'b>>{match self.wire{Some(p)=>Some(*p),None=>None}}
    pub closed spec fn private(&self)->Option<History<'b>>{match self.private{Some(h)=>Some(*h),None=>None}}
    pub closed spec fn origin(&self)->(Grant,[u8;8],Seq<u8>){self.origin@}
    #[verifier::type_invariant]
    spec fn wf(&self)->bool{
        let (g,id,body)=self.origin();
        &&& (self.client() matches Some(p) ==> p.grant()==g && p.id()==id && p.body()==body && p.held().is_none())
        &&& (self.private() matches Some(h) ==> h.valid(g,id,body))
    }
    pub fn install(row:Accepted<'b>,buffers:Buffers)->(p:Self)
        requires row.valid(),ensures p.origin()==(row.account().grant(),row.id(),row.body()),
        p.client().is_some() && p.client().unwrap().held().is_none() && p.client().unwrap().records().len()==0 &&
        p.client().unwrap().id()==row.id() && p.client().unwrap().body()==row.body(),
        p.private().is_some() && p.private().unwrap().pending()==Some(row) && p.private().unwrap().records().len()==0,
    {
        let origin=Ghost((row.account().grant(),row.id(),row.body()));
        let mut client=Port::install(row,buffers);
        let pending=client.held.take();
        Self{wire:Some(Box::new(client)),private:Some(Box::new(History{pending,records:Vec::new()})),origin}
    }
    pub open spec fn client_records(&self)->Seq<Seq<u8>>{
        match self.client(){Some(p)=>p.records(),None=>Seq::empty()}
    }
    pub open spec fn inputs(&self)->Seq<([u8;8],Seq<u8>)>{
        match self.client(){Some(p) if p.consumed()=>seq![(p.id(),p.body())],_=>Seq::empty()}
    }
    pub open spec fn client_return<H:Checkpoint>(&self,next:&Self,v:PrivateResult<H>)->bool{
        &&& next.private()==self.private() && next.origin()==self.origin() && self.client().is_some() && next.client().is_some()
        &&& self.client().unwrap().post_receipt(&next.client().unwrap(),v)
        &&& v.order().home()==self.origin().0.seat() && v.order().id()==self.origin().1 && v.order().request().skip(9)==self.origin().2
    }
}
impl<'b,H:Checkpoint> PrivatePort<H> for Independent<'b>{
    closed spec fn address(&self)->nat{self.origin().0.seat() as nat}
    closed spec fn delivered(&self)->Seq<Seq<u8>>{self.client_records()}
    closed spec fn submitted(&self)->Seq<([u8;8],Seq<u8>)>{self.inputs()}
    closed spec fn same_receiver(&self,next:&Self)->bool{
        next.origin()==self.origin() && next.private()==self.private() && next.client().is_some()==self.client().is_some()
    }
    closed spec fn completed(&self,next:&Self,v:PrivateResult<H>)->bool{self.client_return(next,v)}
    fn read(&mut self)->(r:Option<Submission>){
        proof {use_type_invariant(&*self);}
        let Some(mut p)=self.wire.take() else{return None;};

        let out=p.read_private_input();
        self.wire=Some(p);
        out
    }
    fn complete(&mut self,v:PrivateResult<H>){
        proof {use_type_invariant(&*self);}
        let mut p=self.wire.take().unwrap();
        <Port<'b> as PrivatePort<H>>::complete(&mut p,v);
        self.wire=Some(p);
    }
}
pub open spec fn private_return<'b,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler>(
    port:Independent<'b>,next:Independent<'b>,prior:Ledger<'b,G,P,D,X,A>,after:Ledger<'b,G,P,D,X,A>,s:LegacyStep)->bool
    where G::Reply:SecondReply,
{
    &&& (s.returned.is_none() ==> next==port)
    &&& next.origin()==port.origin() && next.client()==port.client() && next.private().is_some()==port.private().is_some()
    &&& if let Some(h)=port.private(){attempted(h,next.private().unwrap(),prior,after,s)}
        else{s==quiet() && next==port && after==prior}
}
impl<'b> Independent<'b>{
    fn activate_old<G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler>(
        &mut self,l:&mut Ledger<'b,G,P,D,X,A>)->(s:Ghost<LegacyStep>) where G::Reply:SecondReply,
        requires old(l).valid(),ensures final(l).valid(),private_return(*old(self),*final(self),*old(l),*final(l),s@),
    {
        proof {use_type_invariant(&*self);}
        let Some(mut h)=self.private.take() else{return Ghost(quiet());};
        let ghost (g,id,body)=self.origin();
        let step=h.poll(l,Ghost(g),Ghost(id),Ghost(body));
        self.private=Some(h);step
    }
}
}

verus! {
pub fn original<'c,'b,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,
    G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler>(
    app:&mut Sessions<'c,C,N,R,H,Independent<'b>>,socket:usize,l:&mut Ledger<'b,G,P,D,X,A>)
    ->(s:Ghost<LegacyStep>) where G::Reply:SecondReply,
    requires old(app).valid(),old(l).valid(),
    ensures final(app).valid(),final(l).valid(),final(app).hub()==old(app).hub() && final(app).handler()==old(app).handler() &&
        final(app).servers()==old(app).servers() && final(app).seats().len()==old(app).seats().len(),
        s@.authorized==completion_delta(old(l).log(),final(l).log()),
        s@.returned.is_none() ==> final(app).seats()==old(app).seats(),
        forall|i:int| 0<=i<old(app).seats().len() && i!=socket ==> #[trigger] final(app).seats()[i]==old(app).seats()[i],
        if socket<old(app).seats().len() {
            let before=old(app).seats()[socket as int];let after=final(app).seats()[socket as int];
            &&& after.account()==before.account() && after.initial()==before.initial() && after.home()==before.home()
            &&& private_return(before.port(),after.port(),*old(l),*final(l),s@)
        } else {*final(app)==*old(app) && *final(l)==*old(l) && s@==quiet()},
{
    if socket>=app.seats.len(){return Ghost(quiet());}
    let before=Ghost(*app);
    let value=app.seats[socket].port.activate_old(l);
    proof {
        app.keep(&before@,Some(socket));app.establish();
        if value@.returned.is_none() {
            assert(app.seats()[socket as int]==before@.seats()[socket as int]);
            assert(app.seats() =~= before@.seats());
        }
    }
    value
}

pub fn receipt<'c,'b,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint>(
    app:&mut Sessions<'c,C,N,R,H,Independent<'b>>,socket:usize)->(r:(Ghost<Seq<PrivateReply>>,Ghost<Option<PrivateResult<H>>>))
    requires old(app).valid(),
    ensures final(app).valid(),final(app).log()==old(app).log(),final(app).seats().len()==old(app).seats().len(),
        r.1@.is_some()==(socket<old(app).seats().len() && (old(app).seats()[socket as int].account() matches crate::Account::Active(w)
            && (w.receipt_write() matches Some(wr) && wr.part()==Part::Done))),
        r.1@.is_none() ==> final(app).seats()==old(app).seats() && r.0@.len()==0,
        forall|i:int| 0<=i<old(app).seats().len() && i!=socket ==> #[trigger] final(app).seats()[i]==old(app).seats()[i],
        r.1@ matches Some(v) ==> ({
            let p=old(app).seats()[socket as int].port();let next=final(app).seats()[socket as int].port();
            &&& v.valid::<C>() && v.order().socket()==socket && v.receipt().cut().is_prefix_of(final(app).log())
            &&& p.client_return(&next,v) && r.0@==answer(p.origin().0,v.response().produced().bytes())
        }),
{
    let (ok,Ghost(value))=app.complete(socket);
    if !ok{return (Ghost(Seq::empty()),Ghost(None));}
    let ghost p=old(app).seats()[socket as int].port();
    let ghost record=value.unwrap().response().produced().bytes();
    (Ghost(answer(p.origin().0,record)),Ghost(value))
}

/// These are private comparison rounds. Ordinary wire and ledger operations may occur between calls.
#[derive(Copy,Clone,PartialEq,Eq,Debug)]
pub enum Schedule {Pause,Original,Receipt,Together}
pub open spec fn asks_original(s:Schedule)->bool{s==Schedule::Original || s==Schedule::Together}
pub open spec fn asks_receipt(s:Schedule)->bool{s==Schedule::Receipt || s==Schedule::Together}

pub struct Turn{pub client:Seq<PrivateReply>,pub legacy:LegacyStep}
pub struct Comparison{history:Ghost<Seq<Turn>>}
impl Comparison{
    pub closed spec fn history(&self)->Seq<Turn>{self.history@}
    pub fn new()->(s:Self) ensures s.history().len()==0,{Self{history:Ghost(Seq::empty())}}
    pub fn activate<'c,'b,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,
        G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler>(
        &mut self,app:&mut Sessions<'c,C,N,R,H,Independent<'b>>,socket:usize,
        l:&mut Ledger<'b,G,P,D,X,A>,cmd:Schedule)->(out:Ghost<Turn>) where G::Reply:SecondReply,
        requires old(app).valid(),old(l).valid(),
        ensures final(app).valid(),final(l).valid(),final(self).history()==old(self).history().push(out@),
            out@.legacy.authorized==completion_delta(old(l).log(),final(l).log()),
            !asks_original(cmd) ==> out@.legacy==quiet() && *final(l)==*old(l),
            !asks_receipt(cmd) ==> out@.client.len()==0,
            cmd==Schedule::Pause ==> *final(app)==*old(app) && *final(l)==*old(l),
            (out@.client.len()==0 && out@.legacy.returned.is_none()) ==> final(app).seats()==old(app).seats(),
            if socket<old(app).seats().len() {
                let prior=old(app).seats()[socket as int];let after=final(app).seats()[socket as int];
                let p=prior.port();let q=after.port();
                &&& q.origin()==p.origin() && q.private().is_some()==p.private().is_some() && q.client().is_some()==p.client().is_some()
                &&& (!asks_original(cmd) ==> q.private()==p.private())
                &&& (asks_original(cmd) && p.private().is_some() ==>
                    attempted(p.private().unwrap(),q.private().unwrap(),*old(l),*final(l),out@.legacy))
                &&& (out@.client.len()>0)==(asks_receipt(cmd) && (prior.account() matches crate::Account::Active(w) &&
                     w.receipt_write() matches Some(wr) && wr.part()==Part::Done))
                &&& (out@.client.len()>0 ==> q.client().is_some() && out@.client==answer(p.origin().0,q.client_records().last()))
                &&& (out@.client.len()==0 ==> q.client()==p.client())
                &&& (p.private().is_some() && p.private().unwrap().pending().is_some() && out@.legacy.returned.is_none() ==>
                    q.private().unwrap().pending()==p.private().unwrap().pending())
            }else{out@.client.len()==0 && out@.legacy==quiet()},
    {
        let old_value=if matches!(cmd,Schedule::Original|Schedule::Together){original(app,socket,l)}else{Ghost(quiet())};
        let ghost middle=*app;
        let wire=if matches!(cmd,Schedule::Receipt|Schedule::Together){receipt(app,socket).0}else{Ghost(Seq::empty())};
        let ghost row=Turn{client:wire@,legacy:old_value@};
        proof {self.history=Ghost(self.history@.push(row));}
        Ghost(row)
    }
}
pub open spec fn projected(row:Turn,ideal:bool)->Seq<PrivateReply>{
    if ideal{row.legacy.authorized}else{row.legacy.observed}
}
pub open spec fn mismatch(rows:Seq<Turn>,i:int,ideal:bool)->bool{
    0<=i<rows.len() && rows[i].client!=projected(rows[i],ideal)
}
/// The same prefix law applies to actual old private returns and authorized old events.
pub proof fn persists(before:Seq<Turn>,later:Seq<Turn>,i:int,ideal:bool)
    requires before.is_prefix_of(later),mismatch(before,i,ideal),
    ensures mismatch(later,i,ideal),later[i]==before[i],
        later.map(|_:int,t:Turn|t.client)!=later.map(|_:int,t:Turn|projected(t,ideal)),
{
    assert(later.map(|_:int,t:Turn|t.client)[i]!=later.map(|_:int,t:Turn|projected(t,ideal))[i]);
}
}
