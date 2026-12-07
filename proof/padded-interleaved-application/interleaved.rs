//! A stopped mixed application that obtains honest views from reached machine emissions.
use vstd::prelude::*;
use confined_boundary::{composition, effects::Hash, packet_game,Completion};
use crate::{actors as a,addressed::{self,Address},application as app,delayed,ideal,joint as g,machine as m,
    confirmation as conf,pending,queue_game as queue,schedule as s,timed,two,wire_port as wire,workers as w};
use roster::{duplex::Frame,selected::Send};
verus! {
pub enum Job {Public,Request(nat),Response(nat,Frame),Decline(nat,m::Direction)}
pub struct ResultRecord {pub produced:Seq<u8>,pub completion:Completion,pub record:Seq<u8>,pub operand:Send}
pub open spec fn response_ok(req:Seq<u8>,r:ResultRecord)->bool{
    let p=r.operand.operand(true);let b=r.record;
    &&& composition::response_for(req,r.produced,r.completion,b,61440)
    &&& r.operand.valid() && !r.operand.known() && r.operand.operand(false)==roster::stock::public_operand(roster::Direction::Responder,61440)
    &&& p.len()==61454 && p[0]==0 && p[1]==0 && 256*(p[2] as int)+p[3] as int==b.len()
    &&& p.subrange(4,4+b.len() as int)==b && forall|i:int|4+b.len()<=i<p.len() ==> #[trigger] p[i]==0
}
pub struct Seat {pub view:two::View,pub phase:m::Phase,pub request:Option<Seq<u8>>}
pub struct State<B,C> {
    pub inconsistent:bool,pub seats:Seq<Seat>,pub app:s::State,pub actor:a::System<B>,pub history:a::Full,pub tape:Seq<C>,
}
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(C)]
pub struct Setup<B,C>{
    pub idx:Seq<Address>,pub config:a::Config,pub observer:a::Observer,pub ports:spec_fn(w::Views,Seq<m::Phase>)->a::Ports<B,C>,
    // The route sees reached public history and the public action.
    // Only the protected handler gets the submitted cleartext.
    pub route:spec_fn(Seq<m::Phase>,g::HostHistory<a::Event>,timed::Action<a::Command>)->Job,
    pub handler:spec_fn(Address,Seq<u8>)->Option<ResultRecord>,
}
pub open spec fn initial<B,C>(z:Setup<B,C>,q:queue::State<()>,backend:B,tape:Seq<C>)->State<B,C>{
    State{inconsistent:false,seats:seq![],app:s::initial(q),actor:(backend,a::initial(z.config)),history:seq![],tape}
}
pub open spec fn views<B,C>(u:State<B,C>)->w::Views{u.seats.map(|_:int,r:Seat|r.view)}
pub open spec fn phases<B,C>(u:State<B,C>)->Seq<m::Phase>{u.seats.map(|_:int,r:Seat|r.phase)}
pub open spec fn core<B,C>(z:Setup<B,C>,u:State<B,C>)->app::State{(views(u),z.idx,u.app)}
pub open spec fn turn<B,C>(z:Setup<B,C>,u:State<B,C>)->Option<(g::Bytes,g::Bytes,timed::Action<a::Command>)>{
    if u.tape.len()==0 {None}else{
        let protocol=a::protocol(z.config,z.observer);
        match timed::environment(protocol,z.idx.len())(u.history) {
            None=>None,Some((input,signal))=>{let act=(protocol.host)(g::host_history(u.history),signal);
                if (act matches timed::Action::Ordinary(s::Action::NextLaunch)) && u.seats.len()>=z.idx.len(){None}else{Some((input,signal,act))}},
        }
    }
}
pub enum Plan {Show,Launch(nat),Request(nat,Option<Send>,Option<Seq<u8>>),Response(nat,Option<ResultRecord>)}
pub open spec fn plan<B,C>(z:Setup<B,C>,u:State<B,C>,input:g::Bytes,act:timed::Action<a::Command>)->Plan{
    if act is Halt {Plan::Show}else if act matches timed::Action::Ordinary(s::Action::NextLaunch) {Plan::Launch(u.seats.len())}else{
        let job=(z.route)(phases(u),g::host_history(u.history),act);
        match job {
            Job::Request(i) if i<u.seats.len() && u.seats[i as int].phase is Request=>{
                let op=delayed::stock_operand(16392,input);
                Plan::Request(i,op,if op.is_some(){Some(packet_game::request(roster::stock::zero_id(),input))}else{None})
            },
            Job::Response(i,presented) if i<u.seats.len() && i<z.idx.len() && u.seats[i as int].phase is Response=>{
                let seat=u.seats[i as int];let addr=z.idx[i as int];let key=addressed::key(addr);
                let req=seat.request;
                if addr.socket!=i || !seat.view.traffic.is_some() || presented.is_none() || presented!=seat.view.traffic.unwrap().0 ||
                    req.is_none() || u.app.queue.0.0.used.contains(key) || u.app.queue.0.0.awaiting_receipt.contains_key(key) || u.app.queue.0.0.parked.contains_key(key) || u.app.queue.1.contains_key(key){Plan::Response(i,None)}else{
                    let reply=(z.handler)(addr,req.unwrap().skip(9));
                    match reply {Some(r) if response_ok(req.unwrap(),r)=>Plan::Response(i,Some(r)),_=>Plan::Response(i,None)}
                }
            },
            Job::Decline(i,m::Direction::Request) if i<u.seats.len() && u.seats[i as int].phase is Request=>Plan::Request(i,None,None),
            Job::Decline(i,m::Direction::Response) if i<u.seats.len() && u.seats[i as int].phase is Response=>Plan::Response(i,None),
            _=>Plan::Show,
        }
    }
}
pub open spec fn command(p:Plan)->m::Command{
    match p {Plan::Show=>m::Command::Local,Plan::Launch(i)=>m::Command::Launch(i),Plan::Request(i,op,_)=>m::Command::Submit(i,m::Direction::Request,op),
        Plan::Response(i,r)=>m::Command::Submit(i,m::Direction::Response,match r{Some(x)=>Some(x.operand),None=>None})}
}
pub open spec fn unavailable<B,C>(u:State<B,C>,k:wire::Read)->bool{
    k.socket<u.seats.len() && {
        let p=u.seats[k.socket as int].phase;
        (k.phase==3 && p is Request) || (k.phase==4 && (p is Request || p is Response))
    }
}
pub open spec fn visible<D:Hash,B,C>(z:Setup<B,C>,u:State<B,C>,input:g::Bytes,signal:g::Bytes,act:timed::Action<a::Command>)->State<B,C>{
    let policy=a::policy(z.config,(z.ports)(views(u),phases(u)));
    let src=timed::lift(conf::source_world::<D>(),|x:app::State|ideal::project(x.2),policy,true);
    let args=(core(z,u),u.actor);let coin=((),u.tape[0]);
    let(n,p,private)=src(args,input,act,coin);
    let reference=timed::source::<D,_,_,_,_>(policy)(args,input,act,coin);
    let bad=match p {timed::Visible::Returned(k,_)=>unavailable(u,k) || p!=reference.1,_=>false};
    State{inconsistent:u.inconsistent || bad,app:n.0.2,actor:n.1,history:u.history.push(g::Round{signal,public:p,private}),tape:u.tape.skip(1),..u}
}
pub open spec fn opened<B,C>(u:State<B,C>,h:roster::stopped::History,open:bool)->State<B,C>{
    let row=Seat{view:two::View{history:h,traffic:if open{Some((None,None))}else{None}},
        phase:if open{m::Phase::Request}else{m::Phase::Ended},request:None};
    State{seats:u.seats.push(row),..u}
}
// Only the exact protected return associated with the frame enters this address.
pub open spec fn sent_request<B,C>(u:State<B,C>,i:nat,frame:Frame,req:Option<Seq<u8>>)->State<B,C>{
    let r=u.seats[i as int];
    let seat=Seat{view:two::View{traffic:Some((frame,None)),..r.view},phase:m::Phase::Response,request:if frame.is_some(){req}else{None}};
    State{seats:u.seats.update(i as int,seat),..u}
}
pub open spec fn sent_response<B,C>(z:Setup<B,C>,u:State<B,C>,i:nat,frame:Frame,original:Option<ResultRecord>)->State<B,C>{
    let r=u.seats[i as int];let seat=Seat{view:two::View{traffic:Some((r.view.traffic.unwrap().0,frame)),..r.view},phase:m::Phase::Ended,..r};
    let q=match original {Some(o) if frame.is_some()=>crate::native_return::queued(u.app.queue.0,z.idx[i as int],o.record),_=>u.app.queue.0};
    State{seats:u.seats.update(i as int,seat),app:s::State{queue:(q,u.app.queue.1),..u.app},..u}
}
pub open spec fn take<D:Hash,B,C>(z:Setup<B,C>,u:State<B,C>,e:m::Event)->State<B,C>{
    match turn(z,u){None=>u,Some((input,signal,act))=>match (plan(z,u,input,act),e) {
        (Plan::Launch(i),m::Event::Launched(j,h,ok)) if i==j && i==u.seats.len()=>visible::<D,_,_>(z,opened(u,h,ok),input,signal,act),
        (Plan::Request(i,_,req),m::Event::Sent(j,m::Direction::Request,frame)) if i==j=>sent_request(u,i,frame,req),
        (Plan::Response(i,reply),m::Event::Sent(j,m::Direction::Response,frame)) if i==j=>sent_response(z,u,i,frame,reply),
        (Plan::Show,m::Event::Local)=>visible::<D,_,_>(z,u,input,signal,act),
        _=>u,
    }}
}
pub open spec fn driver<D:Hash,B,C>(z:Setup<B,C>)->m::Driver<State<B,C>> {
    m::Driver{choose:|u:State<B,C>|match turn(z,u){Some((input,_,a))=>Some(command(plan(z,u,input,a))),None=>None},
        receive:|u:State<B,C>,e:m::Event|take::<D,B,C>(z,u,e),
        vote:|u:State<B,C>|(z.observer.vote)(u.history,u.actor.1.saved,u.actor.1.inbox).0}
}
pub proof fn visible_actor<D:Hash,B,C>(z:Setup<B,C>,u:State<B,C>,input:g::Bytes,signal:g::Bytes,act:timed::Action<a::Command>)
    requires u.actor.1==a::replay(z.config,u.history),
    ensures ({let v=visible::<D,_,_>(z,u,input,signal,act);v.actor.1==a::replay(z.config,v.history)}),
{
    let mem=|x:app::State|ideal::project(x.2);
    a::reached(z.config,(z.ports)(views(u),phases(u)),conf::source_world::<D>(),mem,core(z,u),u.actor,act,input,((),u.tape[0]),u.history,true);
    let v=visible::<D,_,_>(z,u,input,signal,act);
    let row=v.history.last();let other=g::Round{signal:input,..row};
    assert(v.history.drop_last() =~= u.history);
    assert(u.history.push(other).drop_last() =~= u.history);
    assert(a::next(z.config,u.actor.1,row)==a::next(z.config,u.actor.1,other));
}
pub proof fn take_actor<D:Hash,B,C>(z:Setup<B,C>,u:State<B,C>,e:m::Event)
    requires u.actor.1==a::replay(z.config,u.history),
    ensures ({let v=take::<D,_,_>(z,u,e);v.actor.1==a::replay(z.config,v.history)}),
{
    if let Some((input,signal,act))=turn(z,u) {match (plan(z,u,input,act),e){
        (Plan::Launch(i),m::Event::Launched(j,h,ok)) if i==j && i==u.seats.len()=>visible_actor::<D,_,_>(z,opened(u,h,ok),input,signal,act),
        (Plan::Show,m::Event::Local)=>visible_actor::<D,_,_>(z,u,input,signal,act),_=>{}
    }}
}
pub proof fn replayed<D:Hash,B,C>(cs:Seq<m::Channel>,z:Setup<B,C>,s:m::State<State<B,C>>,fuel:nat)
    requires s.local.actor.1==a::replay(z.config,s.local.history),
    ensures ({let v=m::run(cs,driver::<D,_,_>(z),s,fuel);v.actor.1==a::replay(z.config,v.history)}),decreases fuel,
{
    let d=driver::<D,_,_>(z);
    if fuel>0 {if let Some(cmd)=(d.choose)(s.local){
        assert forall|e:m::Event| {let v=#[trigger] take::<D,_,_>(z,s.local,e);v.actor.1==a::replay(z.config,v.history)} by { take_actor::<D,_,_>(z,s.local,e); }
        match cmd {m::Command::Launch(i)=>{},m::Command::Submit(i,dir,op)=>{},m::Command::Local=>{}}
        replayed::<D,_,_>(cs,z,m::step(cs,d,s,cmd),(fuel-1) as nat);
    }}
}
// The direct interpreter retains channel secrets in cs; neither routing nor the observer gets this table.
pub open spec fn aligned<B,C>(cs:Seq<m::Channel>,s:m::State<State<B,C>>)->bool{
    &&& s.phases.len()==cs.len() && s.local.seats.len()<=cs.len()
    &&& forall|i:int|0<=i<cs.len() ==> #[trigger] s.phases[i]==if i<s.local.seats.len(){s.local.seats[i].phase}else{m::Phase::Waiting}
}
pub open spec fn direct<D:Hash,B,C>(cs:Seq<m::Channel>,z:Setup<B,C>,u:State<B,C>,input:g::Bytes,signal:g::Bytes,act:timed::Action<a::Command>)->State<B,C>{
    match plan(z,u,input,act) {
        Plan::Show=>visible::<D,_,_>(z,u,input,signal,act),
        Plan::Launch(i)=>if i==u.seats.len() && i<cs.len(){
            let c=cs[i as int].state;visible::<D,_,_>(z,opened(u,c.history,c.keys.is_some()),input,signal,act)
        }else{u},
        Plan::Request(i,op,body)=>sent_request(u,i,m::seal(cs[i as int],m::Direction::Request,op),body),
        Plan::Response(i,r)=>sent_response(z,u,i,m::seal(cs[i as int],m::Direction::Response,match r{Some(x)=>Some(x.operand),None=>None}),r),
    }
}
pub proof fn single<D:Hash,B,C>(cs:Seq<m::Channel>,z:Setup<B,C>,s:m::State<State<B,C>>,input:g::Bytes,signal:g::Bytes,act:timed::Action<a::Command>)
    requires aligned(cs,s),turn(z,s.local)==Some((input,signal,act)),
    ensures ({let next=m::step(cs,driver::<D,_,_>(z),s,command(plan(z,s.local,input,act)));
        aligned(cs,next) && next.local==direct::<D,_,_>(cs,z,s.local,input,signal,act)}),
{
    let u=s.local;let p=plan(z,u,input,act);
    match p {Plan::Show=>{},Plan::Launch(i)=>{},Plan::Request(i,_,_)=>{assert(s.phases[i as int] is Request);},
        Plan::Response(i,_)=>{assert(s.phases[i as int] is Response);}}
}
pub open spec fn run<D:Hash,B,C>(cs:Seq<m::Channel>,z:Setup<B,C>,u:State<B,C>,fuel:nat)->State<B,C> decreases fuel{
    if fuel==0{u}else{match turn(z,u){None=>u,Some((input,signal,act))=>run::<D,_,_>(cs,z,direct::<D,_,_>(cs,z,u,input,signal,act),(fuel-1) as nat)}}
}
pub proof fn correspondence<D:Hash,B,C>(cs:Seq<m::Channel>,z:Setup<B,C>,s:m::State<State<B,C>>,fuel:nat)
    requires aligned(cs,s),
    ensures m::run(cs,driver::<D,_,_>(z),s,fuel)==run::<D,_,_>(cs,z,s.local,fuel),decreases fuel,
{
    if fuel>0 {if let Some((input,signal,act))=turn(z,s.local){
        single::<D,_,_>(cs,z,s,input,signal,act);let cmd=command(plan(z,s.local,input,act));
        correspondence::<D,_,_>(cs,z,m::step(cs,driver::<D,_,_>(z),s,cmd),(fuel-1) as nat);
    }}
}
pub proof fn stopped<D:Hash,B,C>(cs:Seq<m::Channel>,z:Setup<B,C>,q:queue::State<()>,backend:B,tape:Seq<C>,fuel:nat)
    ensures ({
        let u=initial(z,q,backend,tape);let d=driver::<D,_,_>(z);let v=m::run(cs,d,m::initial(u,cs.len()),fuel);
        &&& v==run::<D,_,_>(cs,z,u,fuel)
        &&& v.actor.1==a::replay(z.config,v.history)
        &&& (d.vote)(v)==(a::protocol(z.config,z.observer).test)(v.history)
    }),
{
    let s=m::initial(initial(z,q,backend,tape),cs.len());
    replayed::<D,_,_>(cs,z,s,fuel);correspondence::<D,_,_>(cs,z,s,fuel);
}
pub open spec fn remaining(p:m::Phase)->nat{
    match p{m::Phase::Waiting|m::Phase::Request=>2,m::Phase::Response=>1,m::Phase::Ended=>0}
}
pub open spec fn slots(ps:Seq<m::Phase>)->nat decreases ps.len(){
    if ps.len()==0{0}else{slots(ps.drop_last())+remaining(ps.last())}
}
pub proof fn slot_update(ps:Seq<m::Phase>,i:int,p:m::Phase)
    requires 0<=i<ps.len(),
    ensures slots(ps.update(i,p))+remaining(ps[i])==slots(ps)+remaining(p),decreases ps.len(),
{
    if i==ps.len()-1{assert(ps.update(i,p).drop_last() =~= ps.drop_last());}
    else{assert(ps.update(i,p).drop_last() =~= ps.drop_last().update(i,p));slot_update(ps.drop_last(),i,p);}
}
pub proof fn progress<D:Hash,B,C>(cs:Seq<m::Channel>,z:Setup<B,C>,s:m::State<State<B,C>>,input:g::Bytes,signal:g::Bytes,act:timed::Action<a::Command>)
    requires cs.len()==z.idx.len(),aligned(cs,s),turn(z,s.local)==Some((input,signal,act)),
    ensures ({let n=m::step(cs,driver::<D,_,_>(z),s,command(plan(z,s.local,input,act)));slots(n.phases)+n.local.tape.len()<slots(s.phases)+s.local.tape.len()}),
{
    let u=s.local;let p=plan(z,u,input,act);
    match p {
        Plan::Show=>{},
        Plan::Launch(i)=>{assert(i==u.seats.len() && i<cs.len());slot_update(s.phases,i as int,if cs[i as int].state.keys.is_some(){m::Phase::Request}else{m::Phase::Ended});},
        Plan::Request(i,_,_)=>{assert(s.phases[i as int] is Request);slot_update(s.phases,i as int,m::Phase::Response);},
        Plan::Response(i,_)=>{assert(s.phases[i as int] is Response);slot_update(s.phases,i as int,m::Phase::Ended);}
    }
}
pub proof fn terminated<D:Hash,B,C>(cs:Seq<m::Channel>,z:Setup<B,C>,s:m::State<State<B,C>>,fuel:nat)
    requires cs.len()==z.idx.len(),aligned(cs,s),fuel>=slots(s.phases)+s.local.tape.len(),
    ensures turn(z,m::run(cs,driver::<D,_,_>(z),s,fuel)).is_none(),decreases fuel,
{
    if let Some((input,signal,act))=turn(z,s.local){
        let d=driver::<D,_,_>(z);let cmd=command(plan(z,s.local,input,act));
        single::<D,_,_>(cs,z,s,input,signal,act);progress::<D,_,_>(cs,z,s,input,signal,act);
        terminated::<D,_,_>(cs,z,m::step(cs,d,s,cmd),(fuel-1) as nat);
    }
}
pub proof fn empty_slots(n:nat) ensures slots(Seq::new(n,|_:int|m::Phase::Waiting))==2*n,decreases n,{
    if n>0 {let ps=Seq::new(n,|_:int|m::Phase::Waiting);
        assert(ps.drop_last() =~= Seq::new((n-1) as nat,|_:int|m::Phase::Waiting));empty_slots((n-1) as nat);}
}
pub proof fn horizon<D:Hash,B,C>(cs:Seq<m::Channel>,z:Setup<B,C>,q:queue::State<()>,backend:B,tape:Seq<C>,fuel:nat)
    requires cs.len()==z.idx.len(),fuel>=2*cs.len()+tape.len(),
    ensures turn(z,m::run(cs,driver::<D,_,_>(z),m::initial(initial(z,q,backend,tape),cs.len()),fuel)).is_none(),
{
    empty_slots(cs.len());terminated::<D,_,_>(cs,z,m::initial(initial(z,q,backend,tape),cs.len()),fuel);
}
pub fn prepare_response(record:&[u8],Ghost(req):Ghost<Seq<u8>>,Ghost(produced):Ghost<Seq<u8>>,Ghost(completion):Ghost<Completion>)->(s:Send)
    requires req.subrange(1,9)==roster::stock::zero_id(),composition::response_for(req,produced,completion,record@,61440),
    ensures response_ok(req,ResultRecord{produced,completion,record:record@,operand:s}),
{roster::selected::prepare(roster::Direction::Responder,61440,record,false)}
pub proof fn publication<B,C>(z:Setup<B,C>,u:State<B,C>,i:nat,frame:Frame,r:ResultRecord)
    requires i<u.seats.len(),i<z.idx.len(),frame.is_some(),u.seats[i as int].view.traffic.is_some(),
    ensures ({
        let v=sent_response(z,u,i,frame,Some(r));let k=addressed::key(z.idx[i as int]);let row=v.seats[i as int];
        &&& row.view.traffic==Some((u.seats[i as int].view.traffic.unwrap().0,frame))
        &&& v.app.queue.0.0.awaiting_receipt==u.app.queue.0.0.awaiting_receipt.insert(k,queue::Parked{owner:k,record:r.record})
        &&& v.app.queue.0.0.parked==u.app.queue.0.0.parked && v.app.queue.1==u.app.queue.1
        &&& forall|j:int|0<=j<u.seats.len() && j!=i ==> #[trigger] v.seats[j]==u.seats[j]
        &&& v.history==u.history && v.actor==u.actor
    }),
{}
pub proof fn protected_admission<B,C>(z:Setup<B,C>,u:State<B,C>,input:g::Bytes,act:timed::Action<a::Command>,i:nat,r:ResultRecord)
    requires plan(z,u,input,act) matches Plan::Response(j,Some(v)) && j==i && v==r,
    ensures ({
        let row=u.seats[i as int];let addr=z.idx[i as int];let k=addressed::key(addr);
        &&& i<u.seats.len() && i<z.idx.len() && addr.socket==i && row.phase is Response
        &&& row.request.is_some() && row.view.traffic.is_some() && row.view.traffic.unwrap().0.is_some()
        &&& (z.route)(phases(u),g::host_history(u.history),act) matches Job::Response(j,p) && j==i && p==row.view.traffic.unwrap().0
        &&& !u.app.queue.0.0.used.contains(k) && !u.app.queue.0.0.awaiting_receipt.contains_key(k)
        &&& !u.app.queue.0.0.parked.contains_key(k) && !u.app.queue.1.contains_key(k)
        &&& (z.handler)(addr,row.request.unwrap().skip(9))==Some(r) && response_ok(row.request.unwrap(),r)
    }),
{}
pub proof fn request_at_cut<B,C>(z:Setup<B,C>,u:State<B,C>,input:g::Bytes,act:timed::Action<a::Command>,i:nat,op:Send,record:Seq<u8>)
    requires plan(z,u,input,act) matches Plan::Request(j,Some(v),Some(b)) && j==i && v==op && b==record,
    ensures delayed::matches_body(op,16392,input), record==packet_game::request(roster::stock::zero_id(),input),
        op.operand(true).subrange(4,4+record.len() as int)==record,
{}
pub proof fn physical_return<D:Hash,B,C>(z:Setup<B,C>,u:State<B,C>,input:g::Bytes,signal:g::Bytes,act:timed::Action<a::Command>,k:wire::Read,v:pending::Returned)
    requires act==timed::Action::Begin(k) || act==timed::Action::Poll(k),
        wire::query(ideal::project(u.app),pending::query(k))==Some(k),v.fits(k),
        ({let mode=if act is Begin{timed::Mode::Begin}else{timed::Mode::Poll};
        let p=a::policy(z.config,(z.ports)(views(u),phases(u)));(p.call)(u.actor,mode,k,u.tape[0]).1==pending::Event::Complete(k,v)}),
    ensures ({let t=visible::<D,_,_>(z,u,input,signal,act);
        &&& t.history.last().public==timed::Visible::Returned(k,s::Public::Read(pending::query(k),v.answer()))
        &&& unavailable(u,k) ==> t.inconsistent
        &&& t.history.last().signal==signal
    }),
{}
pub proof fn receive_own<D:Hash,B,C>(z:Setup<B,C>,u:State<B,C>,addr:Address,p:crate::joint_view::Policy,
    offered:crate::service::Input,input:g::Bytes,signal:g::Bytes)
    requires u.app.queue.0.0.awaiting_receipt.contains_key(addressed::key(addr)),
        !u.app.queue.1.contains_key(addressed::key(addr)),crate::delivery::bound(z.idx,s::published(u.app),addr),
        s::eligible(u.app,z.idx,addr) || crate::order::exact(u.app,addr.socket as nat),
        ({let policy=s::through(p);let(q,r)=crate::delivery::packets(s::published(u.app)[addr.socket as int],policy);
            crate::service::observe::<D>(policy,offered,q,r).1}),
    ensures ({
        let out=visible::<D,_,_>(z,u,input,signal,timed::Action::Ordinary(s::Action::Receive(addr,p,offered)));
        let k=addressed::key(addr);let record=u.app.queue.0.0.awaiting_receipt[k].record;
        &&& out.history.last().private==seq![addressed::reply(addr,record)]
        &&& out.app.queue.0.0.awaiting_receipt==u.app.queue.0.0.awaiting_receipt.remove(k)
    }),
{crate::native_return::confirmed_delivery::<D>(core(z,u),addr,p,offered,input);}
pub proof fn source_counts<D:Hash>(l:app::State,b:g::Bytes,act:s::Action)
    requires !(act is NextLaunch) || l.2.c.len()<l.0.len(),
    ensures ({let (next,p,_)=conf::source_world::<D>()(l,b,act,());
        next.2.c.len()==l.2.c.len()+(if act is NextLaunch {1nat}else{0nat}) &&
        (p is Launched)==(act is NextLaunch)}),
{
    match act {s::Action::NextLaunch=>{},s::Action::Read(q)=>{},s::Action::Receive(_,_,_)=>{},s::Action::Confirm(_,_)=>{},s::Action::Poll(_)=>{}}
}
pub proof fn counted<D:Hash,B,C>(z:Setup<B,C>,u:State<B,C>,input:g::Bytes,signal:g::Bytes,act:timed::Action<a::Command>)
    requires u.app.c.len()+(if act matches timed::Action::Ordinary(s::Action::NextLaunch){1nat}else{0nat})==u.seats.len(),
        timed::launched(u.history)==u.app.c.len(),
    ensures ({let v=visible::<D,_,_>(z,u,input,signal,act);
        timed::launched(v.history)==v.app.c.len() && v.app.c.len()==v.seats.len()}),
{
    let v=visible::<D,_,_>(z,u,input,signal,act);assert(v.history.drop_last() =~= u.history);
    match act {timed::Action::Ordinary(x)=>source_counts::<D>(core(z,u),input,x),
        timed::Action::Begin(k)|timed::Action::Poll(k)=>source_counts::<D>(core(z,u),input,s::Action::Read(pending::query(k))),_=>{}}
}
pub proof fn launch_accounting<D:Hash,B,C>(cs:Seq<m::Channel>,z:Setup<B,C>,u:State<B,C>,fuel:nat)
    requires cs.len()==z.idx.len(),timed::launched(u.history)==u.app.c.len(),u.app.c.len()==u.seats.len(),
    ensures ({let v=run::<D,_,_>(cs,z,u,fuel);timed::launched(v.history)==v.seats.len() && v.app.c.len()==v.seats.len()}),decreases fuel,
{
    if fuel>0 {if let Some((input,signal,act))=turn(z,u){
        match plan(z,u,input,act){
            Plan::Launch(i)=>{let c=cs[i as int].state;counted::<D,_,_>(z,opened(u,c.history,c.keys.is_some()),input,signal,act);},
            Plan::Show=>counted::<D,_,_>(z,u,input,signal,act),_=>{}
        }
        launch_accounting::<D,_,_>(cs,z,direct::<D,_,_>(cs,z,u,input,signal,act),(fuel-1) as nat);
    }}
}
pub open spec fn backed(z:Setup<crate::frame_backend::Tickets,crate::frame_backend::Permit>)->Setup<crate::frame_backend::Tickets,crate::frame_backend::Permit>{
    Setup{ports:|v:w::Views,p:Seq<m::Phase>|crate::frame_backend::ports(v,p),..z}
}
pub proof fn clean_frames<D:Hash>(cs:Seq<m::Channel>,z:Setup<crate::frame_backend::Tickets,crate::frame_backend::Permit>,
    u:State<crate::frame_backend::Tickets,crate::frame_backend::Permit>,fuel:nat)
    requires z==backed(z),cs.len()==z.idx.len(),timed::launched(u.history)==u.app.c.len(),u.app.c.len()==u.seats.len(),
    ensures run::<D,_,_>(cs,z,u,fuel).inconsistent==u.inconsistent,decreases fuel,
{
    if fuel>0 {if let Some((input,signal,act))=turn(z,u){
        match plan(z,u,input,act){
            Plan::Launch(i)=>{let c=cs[i as int].state;counted::<D,_,_>(z,opened(u,c.history,c.keys.is_some()),input,signal,act);},
            Plan::Show=>{counted::<D,_,_>(z,u,input,signal,act);crate::frame_backend::visible_agrees::<D>(z,u,input,signal,act);},_=>{}
        }
        clean_frames::<D>(cs,z,direct::<D,_,_>(cs,z,u,input,signal,act),(fuel-1) as nat);
    }}
}
pub proof fn clean_stopped<D:Hash>(cs:Seq<m::Channel>,z:Setup<crate::frame_backend::Tickets,crate::frame_backend::Permit>,
    q:queue::State<()>,tape:Seq<crate::frame_backend::Permit>,fuel:nat)
    requires cs.len()==z.idx.len(),
    ensures ({let cfg=backed(z);let u=initial(cfg,q,crate::frame_backend::initial(),tape);
        let v=m::run(cs,driver::<D,_,_>(cfg),m::initial(u,cs.len()),fuel);
        !v.inconsistent && v.app.c.len()==v.seats.len() && v.seats.len()==timed::launched(v.history)}),
{
    let cfg=backed(z);let u=initial(cfg,q,crate::frame_backend::initial(),tape);
    stopped::<D,_,_>(cs,cfg,q,crate::frame_backend::initial(),tape,fuel);
    clean_frames::<D>(cs,cfg,u,fuel);launch_accounting::<D,_,_>(cs,cfg,u,fuel);
}
}
