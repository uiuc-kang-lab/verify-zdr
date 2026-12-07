pub mod public_context {
use super::*;
use packet_environment::{self as pe,PacketPort,Wire,arguments::{Arguments,Buffers,Value}};
use packet_reduction::{Sealed,Seed,stream};
use query_driver::{Action,Call,Command,Driver,Feedback,Input,PublicQueue,Snapshot};
use confined_boundary::{offer,preimage,packet_game,same_digest};
verus! {

#[derive(Copy,Clone)]
pub struct Claim{
    pub context:usize,pub challenge:[u8;32],pub key:[u8;32],pub deployment:[[u8;32];4],
    pub request:u32,pub response:u32,pub binding:[u8;32],
}
pub enum Operation{Authorize(bool),Document(Option<Bytes>)}
pub struct IssueEvent{pub claim:Claim,pub operation:Operation}
pub trait Issuer{
    type Permit;
    spec fn activity(&self)->Seq<IssueEvent>;
    spec fn digest(input:Seq<u8>)->[u8;32];
    spec fn authorized(claim:Claim)->bool;
    spec fn statement(permit:&Self::Permit)->Claim;
    spec fn issued(claim:Claim,document:Seq<u8>)->bool;
    fn hash(bytes:&[u8])->(out:[u8;32]) ensures out==Self::digest(bytes@);
    fn authorize(&mut self,claim:&Claim)->(out:Option<Self::Permit>)
        ensures final(self).activity()==old(self).activity().push(IssueEvent{claim:*claim,operation:Operation::Authorize(out.is_some())}),
            match out {Some(p)=>Self::authorized(*claim) && Self::statement(&p)==*claim,None=>true};
    fn issue(&mut self,permit:Self::Permit)->(out:Option<Vec<u8>>)
        requires Self::authorized(Self::statement(&permit)),
        ensures final(self).activity()==old(self).activity().push(IssueEvent{claim:Self::statement(&permit),operation:Operation::Document(pe::bytes(out))}),
            match out {Some(d)=>Self::issued(Self::statement(&permit),d@),None=>true};
}
pub struct Offered{pub claim:Claim,pub bytes:Vec<u8>}
impl Offered{
    pub open spec fn valid<I:Issuer>(&self)->bool{
        let c=self.claim;let b=self.bytes@;let ev=b.skip(176);
        &&& I::authorized(c) && I::issued(c,ev)
        &&& 0<c.request<=offer::MAX_APPLICATION && 0<c.response<=offer::MAX_APPLICATION
        &&& c.deployment@[3]==I::digest(preimage::configuration_input(c.request,c.response))
        &&& c.binding==I::digest(preimage::binding_input(&c.challenge,&c.key,&I::digest(preimage::deployment_input(&c.deployment))))
        &&& offer::valid(b) && b.subrange(4,36)==c.key@
        &&& b.subrange(36,68)==c.deployment@[0]@ && b.subrange(68,100)==c.deployment@[1]@
        &&& b.subrange(100,132)==c.deployment@[2]@ && b.subrange(132,164)==c.deployment@[3]@
        &&& offer::word(b,164)==c.request && offer::word(b,168)==c.response
        &&& 0<ev.len()<=offer::MAX_EVIDENCE && b.len()==offer::HEADER+ev.len()
    }
}
pub enum Formation{Denied,Unavailable,BadEvidence,Offered(Offered)}
pub open spec fn requested<I:Issuer>(ctx:usize,challenge:[u8;32],key:[u8;32],deployment:[[u8;32];4],request:u32,response:u32)->Claim{
    Claim{context:ctx,challenge,key,deployment,request,response,
        binding:I::digest(preimage::binding_input(&challenge,&key,&I::digest(preimage::deployment_input(&deployment))))}
}
pub open spec fn issued_events(c:Claim,doc:Option<Bytes>)->Seq<IssueEvent>{
    seq![IssueEvent{claim:c,operation:Operation::Authorize(true)},IssueEvent{claim:c,operation:Operation::Document(doc)}]
}
pub open spec fn document(events:Seq<IssueEvent>)->Option<Bytes>{
    if events.len()==0{None}else{match events.last().operation{Operation::Document(d)=>d,_=>None}}
}
pub open spec fn bad_document(events:Seq<IssueEvent>)->bool{match document(events){Some(ev)=>ev.len()==0 || ev.len()>offer::MAX_EVIDENCE,None=>false}}
pub open spec fn denied_event(c:Claim)->Seq<IssueEvent>{seq![IssueEvent{claim:c,operation:Operation::Authorize(false)}]}
fn form<I:Issuer>(issuer:&mut I,context:usize,challenge:[u8;32],key:[u8;32],deployment:[[u8;32];4],
    request:u32,response:u32)->(out:Formation)
    requires 0<request<=offer::MAX_APPLICATION,0<response<=offer::MAX_APPLICATION,
        deployment@[3]==I::digest(preimage::configuration_input(request,response)),
    ensures ({
        let c=requested::<I>(context,challenge,key,deployment,request,response);let old=old(issuer).activity();let now=final(issuer).activity();
        match out{Formation::Denied=>now==old+denied_event(c),Formation::Unavailable=>now==old+issued_events(c,None),
            Formation::BadEvidence=>bad_document(now) && now==old+issued_events(c,document(now)),
            Formation::Offered(o)=>now==old+issued_events(c,Some(o.bytes@.skip(176)))}
    }),
        match out {Formation::Offered(o)=>o.valid::<I>() && o.claim.context==context && o.claim.challenge==challenge
        && o.claim.key==key && o.claim.deployment==deployment && o.claim.request==request && o.claim.response==response,_=>true},
{
    let identity=I::hash(&preimage::deployment(&deployment));
    let binding=I::hash(&preimage::binding(&challenge,&key,&identity));
    let claim=Claim{context,challenge,key,deployment,request,response,binding};
    let ghost initial=issuer.activity();
    let permit=match issuer.authorize(&claim){None=>{assert(issuer.activity() =~= initial+denied_event(claim));return Formation::Denied;},Some(p)=>p};
    let ev=match issuer.issue(permit){None=>{assert(issuer.activity() =~= initial+issued_events(claim,None));return Formation::Unavailable;},Some(e)=>e};
    assert(issuer.activity() =~= initial+issued_events(claim,Some(ev@)));
    if ev.len()==0 || ev.len()>offer::MAX_EVIDENCE{
        assert(document(issuer.activity())==Some(ev@));
        return Formation::BadEvidence;
    }
    let mut bytes:Vec<u8>=vec![0u8;offer::HEADER+ev.len()];
    let ok=offer::encode(bytes.as_mut_slice(),offer::Offer{key,deployment,max_request:request,max_response:response,evidence:ev.as_slice()});
    assert(ok);assert(bytes@.skip(176) =~= ev@);
    Formation::Offered(Offered{claim,bytes})
}

// Erased bookkeeping. The deployed input is always used as received, including
// repeated nonces. Freshness can be stated separately against the prior list.
pub struct Challenges{pub seen:Ghost<Seq<[u8;32]>>}
impl Challenges{
    pub fn new()->(out:Self) ensures out.seen@.len()==0,{Self{seen:Ghost(Seq::empty())}}
    pub fn record(&mut self,challenge:[u8;32]) ensures final(self).seen@==old(self).seen@.push(challenge),
    {self.seen=Ghost(self.seen@.push(challenge));}
}
pub open spec fn ready_bytes(o:&Offered)->Seq<u8>{
    packet_game::packet_frame(o.claim.challenge@)+packet_game::packet_frame(o.bytes@)
}
// This adapter flattens the two distinguished CV ready outputs in order.
fn framed(payload:&[u8])->(out:Vec<u8>)
    requires payload.len()<=offer::HEADER+offer::MAX_EVIDENCE,
    ensures out@==packet_game::packet_frame(payload@),
{
    let mut head=[0u8;4];offer::write_word(&mut head,0,payload.len() as u32);
    assert(head@.subrange(0,4) =~= head@);
    let mut out=Vec::new();out.extend_from_slice(&head);out.extend_from_slice(payload);out
}
fn identical(a:&[u8],b:&[u8])->(eq:bool) ensures eq==(a@==b@){
    if a.len()!=b.len(){return false;}
    for i in 0..a.len()
        invariant a.len()==b.len(),forall|j:int|0<=j<i ==> (#[trigger]a@[j])==b@[j],
    {if a[i]!=b[i]{return false;}}
    assert(a@ =~= b@);true
}
fn copied(x:&[u8])->(out:Vec<u8>)ensures out@==x@,{let mut v=Vec::new();v.extend_from_slice(x);v}
fn buffers(first:Vec<u8>,second:Vec<u8>,third:Vec<u8>)->(out:Buffers)
    ensures out.data().first==first@,out.data().second==second@,out.data().third==third@,
{Buffers{key:[0u8;32],first,second,third,original:false,counter:0}}
fn unit()->(out:Buffers){buffers(Vec::new(),Vec::new(),Vec::new())}

pub struct Published{pub wire:Wire,pub reply:Option<Bytes>}
// Native public transcript for later observers, including malformed and silent
// replies. It contains exactly the already-public packet arguments and output.
pub struct Observation{pub call:Call,pub body:Arguments,pub reply:Option<Vec<u8>>}
impl Observation{
    pub open spec fn row(&self)->Published{Published{
        wire:Wire{call:self.call,address:pe::destination(self.call),body:self.body.value()},reply:pe::bytes(self.reply)}}
}
pub struct PublicHistory{pub events:Vec<(Command,Action)>,pub packets:Vec<Observation>}
impl PublicHistory{
    pub open spec fn rows(&self)->Seq<Published>{self.packets@.map(|_:int,v:Observation|v.row())}
}
fn duplicate(data:&Buffers)->(b:Buffers) ensures b.data()==data.data(),{
    Buffers{key:data.key,first:copied(&data.first),second:copied(&data.second),third:copied(&data.third),
        original:data.original,counter:data.counter}
}
fn copy_reply(reply:&Option<Vec<u8>>)->(out:Option<Vec<u8>>)
    ensures pe::bytes(out)==pe::bytes(*reply),
{match reply{Some(v)=>Some(copied(v)),None=>None}}
pub type Orders=Seq<(Command,Action)>;
pub open spec fn forwarded(orders:Orders)->Seq<Call> decreases orders.len(){
    if orders.len()==0{Seq::empty()}else{let pre=forwarded(orders.drop_last());
        match orders.last().1{Action::Forward(c)=>pre.push(c),_=>pre}}
}
pub open spec fn schedule(s:Snapshot,orders:Orders)->(Snapshot,bool) decreases orders.len(){
    if orders.len()==0{(s,true)}else{let(prev,ok)=schedule(s,orders.drop_last());let(cmd,a)=orders.last();
        let(next,actual)=prev.eval(cmd);(next,ok && a==actual)}
}
pub open spec fn evolution<G>(game:pe::PacketOracle<G,u64>,s:Seed<G>,rows:Seq<Published>)->(Seed<G>,bool)
    decreases rows.len(){
    if rows.len()==0{(s,true)}else{let(prev,ok)=evolution(game,s,rows.drop_last());let row=rows.last();
        let(next,answer)=stream(game)(prev,row.wire,0u64);(next,ok && row.reply==answer)}
}
pub open spec fn wires(rows:Seq<Published>)->Seq<Wire>{rows.map(|_:int,r:Published|r.wire)}
pub open spec fn calls(rows:Seq<Published>)->Seq<Call>{rows.map(|_:int,r:Published|r.wire.call)}
pub struct Journal<G>{
    pub history:PublicHistory,
    pub orders:Ghost<Orders>,pub rows:Ghost<Seq<Published>>,pub initial:Ghost<Snapshot>,pub seed:Ghost<Seed<G>>,
    pub prior:Ghost<Seq<Wire>>,pub queue:Ghost<Seq<Call>>,
}
impl<G> Journal<G>{
    pub open spec fn linked<P:PacketPort<State=G>>(&self,d:&Driver,q:&PublicQueue,p:&Sealed<P>)->bool{
        &&& forwarded(self.orders@)==calls(self.rows@)
        &&& self.orders@==self.history.events@ && self.rows@==self.history.rows()
        &&& d.valid() && schedule(self.initial@,self.orders@)==(d.snapshot(),true)
        &&& evolution(P::game(),self.seed@,self.rows@)==(p.state(),true)
        &&& p.invocations()==self.prior@+wires(self.rows@)
        &&& q.calls@==self.queue@+calls(self.rows@)
        &&& self.initial@.accounts(self.queue@) ==> d.snapshot().accounts(q.calls@)
    }
    pub fn begin<P:PacketPort<State=G>>(d:&Driver,q:&PublicQueue,p:&Sealed<P>)->(j:Self)
        requires d.valid(),
        ensures j.linked(d,q,p),j.orders@.len()==0,j.rows@.len()==0,j.initial@==d.snapshot(),j.seed@==p.state(),
            j.prior@==p.invocations(),j.queue@==q.calls@,
    {
        let orders=Ghost(Seq::empty());let rows=Ghost(Seq::empty());
        assert(wires(rows@) =~= Seq::empty());assert(calls(rows@) =~= Seq::empty());
        assert(p.invocations()+wires(rows@) =~= p.invocations());assert(q.calls@+calls(rows@) =~= q.calls@);
        let history=PublicHistory{events:Vec::new(),packets:Vec::new()};assert(history.rows() =~= rows@);
        Self{history,orders,rows,initial:Ghost(d.snapshot()),seed:Ghost(p.state()),prior:Ghost(p.invocations()),queue:Ghost(q.calls@)}
    }
    pub open spec fn same(&self,other:&Self)->bool{
        self.initial@==other.initial@ && self.seed@==other.seed@ && self.prior@==other.prior@ && self.queue@==other.queue@
    }
    fn step<P:PacketPort<State=G>>(&mut self,d:&mut Driver,q:&mut PublicQueue,p:&mut Sealed<P>,
        cmd:Command,data:Buffers)->(out:(Action,Option<Vec<u8>>))
        requires old(self).linked(old(d),old(q),old(p)),
        ensures final(self).linked(final(d),final(q),final(p)),final(self).same(old(self)),
            final(self).orders@==old(self).orders@.push((cmd,out.0)),
            final(self).rows@==match pe::wire(out.0,data.data()){Some(w)=>old(self).rows@.push(Published{wire:w,reply:pe::bytes(out.1)}),
                None=>old(self).rows@},
            match (cmd,out.0) {(Command::Ask(ch,id),Action::Forward(c))=>c.channel==ch && (!query_driver::client(ch) ==> c.context==id && c.session==0),
                (Command::Ask(_,_),a)=>a==Action::Refused,(_,Action::Forward(_))=>false,_=>true},
    {
        let ghost old_s=d.snapshot();let ghost old_g=p.state();let ghost body=data.data();let ghost os=self.orders@;let ghost rs=self.rows@;
        proof{query_driver::public_context_label(old_s,cmd);}
        let capture=duplicate(&data);
        let (action,answer)=pe::dispatch(d,q,p,cmd,data,0);
        self.history.events.push((cmd,action));
        self.orders=Ghost(os.push((cmd,action)));
        assert(self.orders@.drop_last() =~= os);
        match action{
            Action::Forward(call)=>{
                let ghost w=pe::wire(action,body).unwrap();let ghost row=Published{wire:w,reply:pe::bytes(answer)};
                let observed=Observation{call,body:capture.select(call.channel),reply:copy_reply(&answer)};
                assert(observed.row()==row);self.history.packets.push(observed);
                self.rows=Ghost(rs.push(row));assert(self.history.rows() =~= self.rows@);assert(self.rows@.drop_last() =~= rs);
                assert(wires(self.rows@) =~= wires(rs).push(w));assert(calls(self.rows@) =~= calls(rs).push(call));
                assert(self.prior@+wires(self.rows@) =~= (self.prior@+wires(rs)).push(w));
                assert(self.queue@+calls(self.rows@) =~= (self.queue@+calls(rs)).push(call));
            },_=>{}
        }
        (action,answer)
    }
    fn local<P:PacketPort<State=G>>(&mut self,d:&mut Driver,q:&mut PublicQueue,p:&mut Sealed<P>,cmd:Command)->(act:Action)
        requires old(self).linked(old(d),old(q),old(p)),cmd is Epoch || cmd is Feedback,
        ensures final(self).linked(final(d),final(q),final(p)),final(self).same(old(self)),final(self).orders@==old(self).orders@.push((cmd,act)),
            final(self).rows@==old(self).rows@,
    {self.step(d,q,p,cmd,unit()).0}
}
pub enum Status{
    InvalidLimits,ConfigurationMismatch,MalformedChallenge,StartRefused,StartSilent,StartFeedback,
    EpochRefused,ContextRefused,ContextSilent,MalformedKey,ContextFeedback,Denied,IssueFailed,BadEvidence,
    PrologueRefused(Offered),PrologueSilent(Offered),MalformedReady(Offered),PrologueFeedback(Offered),Ready(Offered)
}
impl Status{
    pub open spec fn offered(&self)->Option<Offered>{
        match self {Status::PrologueRefused(o)|Status::PrologueSilent(o)|Status::MalformedReady(o)|
            Status::PrologueFeedback(o)|Status::Ready(o)=>Some(*o),_=>None}
    }
    pub open spec fn charges(&self)->nat{
        match self {
            Status::InvalidLimits|Status::ConfigurationMismatch|Status::MalformedChallenge|Status::StartRefused=>0,
            Status::StartSilent|Status::StartFeedback|Status::EpochRefused|Status::ContextRefused=>1,
            Status::ContextSilent|Status::MalformedKey|Status::ContextFeedback|Status::Denied|Status::IssueFailed|Status::BadEvidence|
                Status::PrologueRefused(_)=>2,
            _=>3
        }
    }
}
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Mode{Fresh,Next}
impl Mode{
    pub open spec fn before_context(self)->nat{if self==Mode::Fresh{1}else{0}}
    pub open spec fn charges(self,status:&Status)->nat{
        if self==Mode::Fresh{status.charges()}else if status.charges()==0{0}else{(status.charges()-1) as nat}
    }
}
pub open spec fn ask(ch:Input,id:usize)->Call{Call{channel:ch,context:id,session:0}}
pub open spec fn unit_call(r:Published,ch:Input,id:usize)->bool{
    let c=ask(ch,id);r.wire.call==c && r.wire.address==pe::destination(c) && r.wire.body==Value::Unit
}
pub open spec fn shape_from(mode:Mode,rs:Seq<Published>)->bool{
    let k=mode.before_context() as int;
    &&& rs.len()<=k+2
    &&& k==1 && rs.len()>0 ==> unit_call(rs[0],Input::Start,0)
    &&& rs.len()>k ==> unit_call(rs[k],Input::Context,rs[k].wire.call.context)
    &&& rs.len()>k+1 ==> rs[k+1].wire.call==ask(Input::Prologue,rs[k].wire.call.context)
        && rs[k+1].wire.address==pe::destination(rs[k+1].wire.call)
}
pub open spec fn shape(rs:Seq<Published>)->bool{shape_from(Mode::Fresh,rs)}
pub open spec fn sourced_from<I:Issuer>(mode:Mode,o:Offered,rows:Seq<Published>,ch:Bytes,fields:[[u8;32];4],req:u32,resp:u32)->bool{
    let c=o.claim;let k=mode.before_context() as int;
    &&& o.valid::<I>() && c.challenge@==ch && c.deployment==fields && c.request==req && c.response==resp
    &&& rows.len()>k && rows[k].wire.call==ask(Input::Context,c.context) && rows[k].reply==Some(c.key@)
    &&& rows.len()==k+2 ==> rows[k+1].wire.body==Value::Prologue(c.binding@,ch,o.bytes@)
}
pub open spec fn sourced<I:Issuer>(o:Offered,rows:Seq<Published>,ch:Bytes,fields:[[u8;32];4],req:u32,resp:u32)->bool{
    sourced_from::<I>(Mode::Fresh,o,rows,ch,fields,req,resp)
}
pub open spec fn ready_orders(id:usize)->Seq<Command>{
    seq![Command::Ask(Input::Start,0),Command::Feedback(Input::Start,0,Feedback::Output),Command::Epoch,
         Command::Ask(Input::Context,id),Command::Feedback(Input::Context,id,Feedback::Output),
         Command::Ask(Input::Prologue,id),Command::Feedback(Input::Prologue,id,Feedback::Output)]
}
pub open spec fn ready_path(id:usize)->Orders{
    seq![(Command::Ask(Input::Start,0),Action::Forward(ask(Input::Start,0))),
        (Command::Feedback(Input::Start,0,Feedback::Output),Action::Recorded),(Command::Epoch,Action::Enrolled(id)),
        (Command::Ask(Input::Context,id),Action::Forward(ask(Input::Context,id))),
        (Command::Feedback(Input::Context,id,Feedback::Output),Action::Recorded),
        (Command::Ask(Input::Prologue,id),Action::Forward(ask(Input::Prologue,id))),
        (Command::Feedback(Input::Prologue,id,Feedback::Output),Action::Recorded)]
}
fn key32(bytes:&[u8])->(key:[u8;32]) requires bytes.len()==32,ensures key@==bytes@,
{
    let k=offer::digest(bytes,0);assert(bytes@.subrange(0,32) =~= bytes@);k
}
pub open spec fn report<I:Issuer,G>(mode:Mode,status:&Status,j:&Journal<G>,book:&Challenges,prior:Seq<[u8;32]>,
    challenge:Bytes,deployment:[[u8;32];4],request:u32,response:u32)->bool{
    let k=mode.before_context() as int;
    &&& shape_from(mode,j.rows@) && j.rows@.len()==mode.charges(status) && j.orders@.len()<=2*k+5
    &&& match status.offered(){Some(o)=>sourced_from::<I>(mode,o,j.rows@,challenge,deployment,request,response)
        && book.seen@==prior.push(o.claim.challenge),None=>true}
    &&& match status {Status::Ready(o)=>j.orders@.len()==2*k+5 && j.rows@[k+1].reply==Some(ready_bytes(o))
        && j.orders@.map(|_:int,a:(Command,Action)|a.0)==(if mode==Mode::Fresh{ready_orders(o.claim.context)}
            else{ready_orders(o.claim.context).skip(2)})
        && j.orders@.last().1==Action::Recorded
        && j.orders@==(if mode==Mode::Fresh{ready_path(o.claim.context)}else{ready_path(o.claim.context).skip(2)}),_=>true}
}
// Even on denial, unavailability or malformed evidence, the actual provider
// request came from the published key of the selected context.
pub open spec fn provider_path<I:Issuer>(mode:Mode,out:&Status,rows:Seq<Published>,initial:Seq<IssueEvent>,now:Seq<IssueEvent>,
    challenge:Bytes,deployment:[[u8;32];4],request:u32,response:u32)->bool{
    if !(out is Denied || out is IssueFailed || out is BadEvidence || out.offered().is_some()){now==initial}
    else{
        let k=mode.before_context() as int;let c=now[initial.len() as int].claim;
        &&& rows.len()>k && c.context==rows[k].wire.call.context && c.challenge@==challenge && rows[k].reply==Some(c.key@)
        &&& c==requested::<I>(c.context,c.challenge,c.key,deployment,request,response)
        &&& match out{Status::Denied=>now==initial+denied_event(c),Status::IssueFailed=>now==initial+issued_events(c,None),
            Status::BadEvidence=>bad_document(now) && now==initial+issued_events(c,document(now)),
            _=>c==out.offered().unwrap().claim && now==initial+issued_events(c,Some(out.offered().unwrap().bytes@.skip(176)))}
    }
}
// Public reasons for stopping, including malformed or missing actual replies.
pub open spec fn terminal<I:Issuer,G>(mode:Mode,out:&Status,j:&Journal<G>,nonce:Bytes,deployment:[[u8;32];4],req:u32,resp:u32)->bool{
    let k=mode.before_context() as int;let rs=j.rows@;let last=j.orders@.last();
    let valid=0<req<=offer::MAX_APPLICATION && 0<resp<=offer::MAX_APPLICATION;
    let config=I::digest(preimage::configuration_input(req,resp))==deployment@[3];
    if !valid{out is InvalidLimits}
    else if !config{out is ConfigurationMismatch}
    else if nonce.len()!=32{out is MalformedChallenge}
    else {match out{
        Status::InvalidLimits|Status::ConfigurationMismatch|Status::MalformedChallenge=>false,
        Status::StartRefused=>mode==Mode::Fresh && last==(Command::Ask(Input::Start,0),Action::Refused),
        Status::StartSilent=>mode==Mode::Fresh && rs[0].reply.is_none() && last.0==Command::Feedback(Input::Start,0,Feedback::Abandon),
        Status::StartFeedback=>mode==Mode::Fresh && last.0==Command::Feedback(Input::Start,0,Feedback::Output) && last.1!=Action::Recorded,
        Status::EpochRefused=>last.0==Command::Epoch && !(last.1 is Enrolled),
        Status::ContextRefused=>match last.0{Command::Ask(ch,_)=>ch==Input::Context && last.1==Action::Refused,_=>false},
        Status::ContextSilent=>rs[k].reply.is_none() && last.0==Command::Feedback(Input::Context,rs[k].wire.call.context,Feedback::Abandon),
        Status::MalformedKey=>rs[k].reply.is_some() && rs[k].reply.unwrap().len()!=32
            && last.0==Command::Feedback(Input::Context,rs[k].wire.call.context,Feedback::Abandon),
        Status::ContextFeedback=>last.0==Command::Feedback(Input::Context,rs[k].wire.call.context,Feedback::Output) && last.1!=Action::Recorded,
        Status::PrologueRefused(o)=>last==(Command::Ask(Input::Prologue,o.claim.context),Action::Refused),
        Status::PrologueSilent(o)=>rs[k+1].reply.is_none() && last.0==Command::Feedback(Input::Prologue,o.claim.context,Feedback::Abandon),
        Status::MalformedReady(o)=>rs[k+1].reply.is_some() && rs[k+1].reply!=Some(ready_bytes(o))
            && last.0==Command::Feedback(Input::Prologue,o.claim.context,Feedback::Abandon),
        Status::PrologueFeedback(o)=>rs[k+1].reply==Some(ready_bytes(o)) && last.0==Command::Feedback(Input::Prologue,o.claim.context,Feedback::Output)
            && last.1!=Action::Recorded,
        _=>true,
    }}
}
pub fn bootstrap<I:Issuer,P:PacketPort>(issuer:&mut I,book:&mut Challenges,d:&mut Driver,q:&mut PublicQueue,
    p:&mut Sealed<P>,j:&mut Journal<P::State>,challenge:&[u8],deployment:[[u8;32];4],request:u32,response:u32)->(out:Status)
    requires old(j).linked(old(d),old(q),old(p)),old(j).rows@.len()==0,old(j).orders@.len()==0,old(p).state().words.len()>=3,
    ensures final(j).linked(final(d),final(q),final(p)),final(j).same(old(j)),
        terminal::<I,P::State>(Mode::Fresh,&out,final(j),challenge@,deployment,request,response),
        provider_path::<I>(Mode::Fresh,&out,final(j).rows@,old(issuer).activity(),final(issuer).activity(),challenge@,deployment,request,response),
        report::<I,P::State>(Mode::Fresh,&out,final(j),final(book),old(book).seen@,challenge@,deployment,request,response),
        shape(final(j).rows@),final(j).rows@.len()==out.charges(),final(j).orders@.len()<=7,
        match out.offered() {Some(o)=>sourced::<I>(o,final(j).rows@,challenge@,deployment,request,response)
            && final(book).seen@==old(book).seen@.push(o.claim.challenge),None=>true},
        match out {Status::Ready(o)=>final(j).rows@[2].reply==Some(ready_bytes(&o))
            && final(j).orders@.map(|_:int,a:(Command,Action)|a.0)==ready_orders(o.claim.context)
            && final(j).orders@[6].1==Action::Recorded,_=>true},
{
    bootstrap_from(issuer,book,d,q,p,j,challenge,deployment,request,response,Mode::Fresh)
}
pub fn bootstrap_from<I:Issuer,P:PacketPort>(issuer:&mut I,book:&mut Challenges,d:&mut Driver,q:&mut PublicQueue,
    p:&mut Sealed<P>,j:&mut Journal<P::State>,challenge:&[u8],deployment:[[u8;32];4],request:u32,response:u32,mode:Mode)->(out:Status)
    requires old(j).linked(old(d),old(q),old(p)),old(j).rows@.len()==0,old(j).orders@.len()==0,
        old(p).state().words.len()>=mode.before_context()+2,
    ensures final(j).linked(final(d),final(q),final(p)),final(j).same(old(j)),
        terminal::<I,P::State>(mode,&out,final(j),challenge@,deployment,request,response),
        provider_path::<I>(mode,&out,final(j).rows@,old(issuer).activity(),final(issuer).activity(),challenge@,deployment,request,response),
        report::<I,P::State>(mode,&out,final(j),final(book),old(book).seen@,challenge@,deployment,request,response),
{
    assert(j.rows@ =~= Seq::empty());assert(j.orders@ =~= Seq::empty());
    if !offer::valid_limits(request,response){return Status::InvalidLimits;}
    let cfg=I::hash(&preimage::configuration(request,response));
    if !same_digest(&cfg,&deployment[3]){return Status::ConfigurationMismatch;}
    assert(cfg =~= deployment@[3]);
    if challenge.len()!=32{return Status::MalformedChallenge;}
    let nonce=key32(challenge);
    book.record(nonce);
    if matches!(mode,Mode::Fresh){
    let (ca,start)=j.step(d,q,p,Command::Ask(Input::Start,0),unit());
    if !(matches!(ca,Action::Forward(_))){return Status::StartRefused;}
    if start.is_none(){
        j.local(d,q,p,Command::Feedback(Input::Start,0,Feedback::Abandon));return Status::StartSilent;
    }
    if !matches!(j.local(d,q,p,Command::Feedback(Input::Start,0,Feedback::Output)),Action::Recorded){return Status::StartFeedback;}
    }
    let id=match j.local(d,q,p,Command::Epoch){Action::Enrolled(i)=>i,_=>return Status::EpochRefused};
    let(ca,reply)=j.step(d,q,p,Command::Ask(Input::Context,id),unit());
    if !matches!(ca,Action::Forward(_)){return Status::ContextRefused;}
    let key_bytes=match reply{Some(v)=>v,None=>{
        j.local(d,q,p,Command::Feedback(Input::Context,id,Feedback::Abandon));return Status::ContextSilent;
    }};
    if key_bytes.len()!=32{
        j.local(d,q,p,Command::Feedback(Input::Context,id,Feedback::Abandon));return Status::MalformedKey;
    }
    let key=key32(&key_bytes);
    if !matches!(j.local(d,q,p,Command::Feedback(Input::Context,id,Feedback::Output)),Action::Recorded){return Status::ContextFeedback;}
    let ghost claim=requested::<I>(id,nonce,key,deployment,request,response);let ghost base=issuer.activity();
    let formed=form(issuer,id,nonce,key,deployment,request,response);
    proof{
        match &formed{
            Formation::Denied=>{assert(issuer.activity()[base.len() as int].claim==claim);},
            Formation::Unavailable=>{assert(issuer.activity()[base.len() as int].claim==claim);},
            Formation::Offered(o)=>{assert(issuer.activity()[base.len() as int].claim==claim);},
            Formation::BadEvidence=>{
                assert(issuer.activity()==base+issued_events(claim,document(issuer.activity())));
                assert(issuer.activity()[base.len() as int].claim==claim);
            }
        }
    }
    let offer=match formed{
        Formation::Denied=>return Status::Denied,Formation::Unavailable=>return Status::IssueFailed,
        Formation::BadEvidence=>return Status::BadEvidence,Formation::Offered(o)=>o
    };
    let mut expected=framed(challenge);let encoded=framed(&offer.bytes);
    expected.extend_from_slice(&encoded);
    assert(expected@==ready_bytes(&offer));
    let ghost row_index=mode.before_context() as int+1;
    assert(offer.claim.context==id);
    let body=buffers(copied(&offer.claim.binding),copied(challenge),copied(&offer.bytes));
    let(ca,ready)=j.step(d,q,p,Command::Ask(Input::Prologue,id),body);
    if !matches!(ca,Action::Forward(_)){return Status::PrologueRefused(offer);}
    assert(j.rows@[row_index].reply==pe::bytes(ready));
    let ready=match ready{Some(v)=>v,None=>{
        j.local(d,q,p,Command::Feedback(Input::Prologue,id,Feedback::Abandon));return Status::PrologueSilent(offer);
    }};
    if !identical(&ready,&expected){
        assert(j.rows@[row_index].reply.is_some() && j.rows@[row_index].reply!=Some(ready_bytes(&offer)));
        j.local(d,q,p,Command::Feedback(Input::Prologue,id,Feedback::Abandon));
        assert(j.orders@.last().0==Command::Feedback(Input::Prologue,id,Feedback::Abandon));return Status::MalformedReady(offer);
    }
    assert(j.rows@[row_index].reply==Some(ready_bytes(&offer)));
    let feedback=j.local(d,q,p,Command::Feedback(Input::Prologue,id,Feedback::Output));
    if !matches!(feedback,Action::Recorded){assert(j.orders@.last()==(Command::Feedback(Input::Prologue,id,Feedback::Output),feedback));return Status::PrologueFeedback(offer);}
    if matches!(mode,Mode::Fresh){
        assert(j.orders@ =~= ready_path(id));
        assert(j.orders@.map(|_:int,a:(Command,Action)|a.0) =~= ready_orders(id));
    }else{
        assert(j.orders@ =~= ready_path(id).skip(2));
        assert(j.orders@.map(|_:int,a:(Command,Action)|a.0) =~= ready_orders(id).skip(2));
    }
    let ghost k=mode.before_context() as int;
    assert(j.orders@.len()==2*k+5);
    assert(j.rows@[k+1].reply==Some(ready_bytes(&offer)));
    assert(j.orders@.last().1==Action::Recorded);
    assert(sourced_from::<I>(mode,offer,j.rows@,challenge@,deployment,request,response));
    Status::Ready(offer)
}
pub proof fn word_clock<G>(game:pe::PacketOracle<G,u64>,s:Seed<G>,rows:Seq<Published>)
    requires rows.len()<=s.words.len(),
    ensures evolution(game,s,rows).0.words==s.words.take((s.words.len()-rows.len()) as int),
    decreases rows.len(),
{
    if rows.len()==0{assert(s.words.take(s.words.len() as int) =~= s.words);}
    else{let pre=rows.drop_last();word_clock(game,s,pre);let g=evolution(game,s,pre).0;
        assert(g.words.len()>0);
        assert(g.words.drop_last() =~= s.words.take((s.words.len()-rows.len()) as int));}
}
pub open spec fn named(xs:Seq<Wire>)->Seq<Call>{xs.map(|_:int,w:Wire|w.call)}
pub proof fn handoff_from<P:PacketPort>(j:&Journal<P::State>,d:&Driver,q:&PublicQueue,p:&Sealed<P>,status:&Status,mode:Mode)
    requires j.linked(d,q,p),shape_from(mode,j.rows@),j.rows@.len()==mode.charges(status),j.seed@.words.len()>=mode.before_context()+2,
    ensures p.state().words==j.seed@.words.take((j.seed@.words.len()-mode.charges(status)) as int),
        j.queue@==named(j.prior@) ==> q.calls@==named(p.invocations()),
        forall|ch:Input| #[trigger]query_driver::calls(calls(j.rows@),ch)==(
            if ch==Input::Start && mode==Mode::Fresh && mode.charges(status)>=1 || ch==Input::Context && mode.charges(status)>mode.before_context()
                || ch==Input::Prologue && mode.charges(status)>mode.before_context()+1{1nat}else{0nat}),
{
    let rs=j.rows@;word_clock(P::game(),j.seed@,rs);
    assert(named(j.prior@+wires(rs)) =~= named(j.prior@)+calls(rs));
    let log=calls(rs);
    assert forall|ch:Input| #[trigger]query_driver::calls(log,ch)==(
        if ch==Input::Start && mode==Mode::Fresh && mode.charges(status)>=1 || ch==Input::Context && mode.charges(status)>mode.before_context()
            || ch==Input::Prologue && mode.charges(status)>mode.before_context()+1{1nat}else{0nat}) by{
        reveal_with_fuel(query_driver::calls,4);
        if mode==Mode::Fresh{
            if rs.len()==0{}else if rs.len()==1{assert(log[0].channel==Input::Start);}
            else if rs.len()==2{assert(log[0].channel==Input::Start);assert(log[1].channel==Input::Context);}
            else{assert(log[0].channel==Input::Start);assert(log[1].channel==Input::Context);assert(log[2].channel==Input::Prologue);}
        }else{
            if rs.len()==0{}else if rs.len()==1{assert(log[0].channel==Input::Context);}
            else{assert(log[0].channel==Input::Context);assert(log[1].channel==Input::Prologue);}
        }
    }
}
pub proof fn handoff<P:PacketPort>(j:&Journal<P::State>,d:&Driver,q:&PublicQueue,p:&Sealed<P>,status:&Status)
    requires j.linked(d,q,p),shape(j.rows@),j.rows@.len()==status.charges(),j.seed@.words.len()>=3,
    ensures p.state().words==j.seed@.words.take((j.seed@.words.len()-status.charges()) as int),
        j.queue@==named(j.prior@) ==> q.calls@==named(p.invocations()),
        forall|ch:Input| #[trigger]query_driver::calls(calls(j.rows@),ch)==(
            if ch==Input::Start && status.charges()>=1 || ch==Input::Context && status.charges()>=2
                || ch==Input::Prologue && status.charges()>=3{1nat}else{0nat}),
{
    handoff_from(j,d,q,p,status,Mode::Fresh);
}

}
}
