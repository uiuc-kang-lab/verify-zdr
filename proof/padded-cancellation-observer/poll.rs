//! An ordinal is issued at entry. A terminal event is constructed only for that invocation.
use crate::{actors as a,ideal,joint as g,mixed as m,schedule,timed as t};
use vstd::{prelude::*,bytes::spec_u64_to_le_bytes};
verus! {
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Mode {Hidden,Class,Decision}
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Code {Enter,Error,Zero,Ready,Continue,Cancel}
pub open spec fn tag(code:Code)->u8{match code{Code::Enter=>0,Code::Error=>1,Code::Zero=>2,Code::Ready=>3,Code::Continue=>4,Code::Cancel=>5}}
pub open spec fn selected(rc:i32,revents:i16)->bool{rc<0 || (revents & 0x2038i16)!=0i16}
pub open spec fn terminal(mode:Mode,rc:i32,revents:i16)->Option<Code>{
    match mode{Mode::Hidden=>None,Mode::Class=>Some(if rc<0{Code::Error}else if rc==0{Code::Zero}else{Code::Ready}),
        Mode::Decision=>Some(if selected(rc,revents){Code::Cancel}else{Code::Continue})}
}
pub struct Notice {who:u64,serial:u64,code:Code}
impl Notice{
    pub closed spec fn fields(&self)->(u64,u64,Code){(self.who,self.serial,self.code)}
    pub open spec fn command(&self)->a::Command{
        let w=self.fields();a::Command{id:w.0 as nat,data:spec_u64_to_le_bytes(w.1).push(tag(w.2))}
    }
}
pub struct Worker {who:u64,fd:i32,serial:u64,mode:Mode}
pub struct Pending {worker:Worker}
impl Worker{
    pub closed spec fn route(&self)->(u64,i32){(self.who,self.fd)}
    pub closed spec fn serial(&self)->u64{self.serial}
    pub closed spec fn mode(&self)->Mode{self.mode}
}
impl Pending{pub closed spec fn source(&self)->Worker{self.worker}}
pub fn enroll(who:u64,fd:i32,mode:Mode)->(w:Worker)
    requires fd>=0,
    ensures w.route()==(who,fd) && w.serial()==0 && w.mode()==mode,
{Worker{who,fd,serial:0,mode}}
pub fn enter(w:Worker)->(out:(Pending,Option<Notice>))
    requires w.serial()<u64::MAX,
    ensures out.0.source()==w, out.1.is_some()==(w.mode()!=Mode::Hidden),
        out.1 matches Some(n) ==> n.fields()==(w.route().0,w.serial(),Code::Enter),
{
    let event=if matches!(w.mode,Mode::Hidden){None}else{Some(Notice{who:w.who,serial:w.serial,code:Code::Enter})};
    (Pending{worker:w},event)
}
pub fn returned(p:Pending,rc:i32,revents:i16)->(out:(Worker,bool,Option<Notice>))
    requires p.source().serial()<u64::MAX,-1<=rc<=1,
    ensures out.0.route()==p.source().route() && out.0.mode()==p.source().mode() && out.0.serial()==p.source().serial()+1,
        out.1==selected(rc,revents),out.2.is_some()==(p.source().mode()!=Mode::Hidden),
        out.2 matches Some(n) ==> n.fields().0==p.source().route().0 && n.fields().1==p.source().serial()
            && Some(n.fields().2)==terminal(p.source().mode(),rc,revents),
{
    let w=p.worker;
    let cancel=rc<0 || (revents & 0x2038i16)!=0i16;
    let code=match w.mode{
        Mode::Hidden=>None,
        Mode::Class=>Some(if rc<0{Code::Error}else if rc==0{Code::Zero}else{Code::Ready}),
        Mode::Decision=>Some(if cancel{Code::Cancel}else{Code::Continue})};
    let notice=match code{Some(code)=>Some(Notice{who:w.who,serial:w.serial,code}),None=>None};
    (Worker{serial:w.serial+1,..w},cancel,notice)
}
// Kernel boundary for the existing zero-timeout single-descriptor callback.
pub trait Kernel{
    spec fn calls(&self)->Seq<(i32,i32,i16)>;
    fn poll_zero(&mut self,fd:i32)->(out:(i32,i16))
        ensures -1<=out.0<=1,final(self).calls()==old(self).calls().push((fd,out.0,out.1));
}
pub fn sample<D:Kernel>(p:Pending,device:&mut D)->(out:(Worker,bool,Option<Notice>))
    requires p.source().serial()<u64::MAX,
    ensures {
        let w=p.source();let record=final(device).calls().last();
        &&& final(device).calls()==old(device).calls().push(record) && record.0==w.route().1
        &&& out.0.route()==w.route() && out.0.serial()==w.serial()+1 && out.0.mode()==w.mode()
        &&& out.1==selected(record.1,record.2) && out.2.is_some()==(w.mode()!=Mode::Hidden)
        &&& out.2 matches Some(n) ==> n.fields().0==w.route().0 && n.fields().1==w.serial()
            && Some(n.fields().2)==terminal(w.mode(),record.1,record.2)
    },
{
    let (rc,revents)=device.poll_zero(p.worker.fd);
    returned(p,rc,revents)
}
// Reserve a public reporter in the static corrupt roster. No private payload is returned.
pub open spec fn reporter()->m::Party{
    m::Party{input:seq![],authorize:|_:m::Bytes,_:m::Bytes,_:m::History|(None,seq![m::Op::Local]),
        step:|own:m::Bytes,_:m::Bytes,_:Option<m::Bytes>,_:m::History|m::Move{next:own,out:None,work:seq![]}}
}
pub open spec fn visible(n:Notice)->a::Event{t::Visible::Extra(a::Output::Ran(n.command(),None))}
// A reserved signal prefix transports an already-public monitor notice to the host.
pub open spec fn signal(n:Notice)->g::Bytes{seq![0xd7u8]+spec_u64_to_le_bytes(n.fields().0)+n.command().data}
pub open spec fn forward(z:a::Observer,who:u64)->a::Observer{
    a::Observer{host:|h:g::HostHistory<a::Event>,msg:g::Bytes|
        if msg.len()==18 && msg[0]==0xd7 && msg.subrange(1,9)==spec_u64_to_le_bytes(who) && msg[17]<=5{
            t::Action::Extra(a::Command{id:who as nat,data:msg.skip(9)})
        }else{(z.host)(h,msg)},..z}
}
pub proof fn dispatch(z:a::Observer,n:Notice,h:g::HostHistory<a::Event>)
    ensures (forward(z,n.fields().0).host)(h,signal(n))==t::Action::Extra(n.command()),
{
    vstd::bytes::lemma_auto_spec_u64_to_from_le_bytes();
    assert(signal(n)[0]==0xd7);assert(signal(n)[17]==tag(n.fields().2));
    assert(signal(n).subrange(1,9) =~= spec_u64_to_le_bytes(n.fields().0));
    assert(signal(n).skip(9) =~= n.command().data);
}
pub proof fn delivered<S,K,B,C>(n:Notice,config:a::Config,ports:a::Ports<B,C>,core:g::World<S,K,schedule::Public,g::Bytes,schedule::Action>,
    mem:spec_fn(S)->ideal::Memory,physical:bool,original:a::Observer,h:a::Full,s:S,b:B,input:g::Bytes,coin:(K,C),quota:nat)
    requires config.parties.corrupt.contains_key(n.command().id),config.parties.corrupt[n.command().id]==reporter(),
        a::replay(config,h).saved.contains_key(n.command().id),a::mail(a::replay(config,h),n.command().id).len()==0,
        t::environment(a::protocol(config,forward(original,n.fields().0)),quota)(h)==Some((input,signal(n))),
    ensures {
        let z=forward(original,n.fields().0);let cmd=(input,signal(n));
        let local=a::replay(config,h);let state=(s,(b,local));let w=t::lift(core,mem,a::policy(config,ports),physical);
        let (next,row)=g::advance(w,z.host,state,h,cmd,coin);
        let reached=g::run(w,t::environment(a::protocol(config,z),quota),z.host,state,h,seq![coin]);
        &&& reached==h.push(row) && row.public==visible(n) && row.private.len()==0
        &&& g::host_history(reached)==g::host_history(h).push((cmd.1,visible(n)))
        &&& next.1.1.saved==local.saved && next.1.1.inbox==local.inbox && next.1.1==a::replay(config,reached)
    },
{
    reveal_with_fuel(g::run,2);dispatch(original,n,g::host_history(h));
    let z=forward(original,n.fields().0);let cmd=(input,signal(n));
    let local=a::replay(config,h);let w=t::lift(core,mem,a::policy(config,ports),physical);
    let (next,row)=g::advance(w,z.host,(s,(b,local)),h,cmd,coin);
    a::reached(config,ports,core,mem,s,(b,local),t::Action::Extra(n.command()),cmd.0,coin,h,physical);
    assert(local.saved.insert(n.command().id,local.saved[n.command().id]) =~= local.saved);
    assert(h.push(row).drop_last() =~= h);
    assert(g::host_history(h.push(row)) =~= g::host_history(h).push((cmd.1,row.public)));
    assert(seq![coin].skip(1) =~= seq![]);
    let actual=w((s,(b,local)),cmd.0,t::Action::Extra(n.command()),coin);
    let row0=g::Round{signal:cmd.0,public:row.public,private:row.private};
    assert(h.push(row0).drop_last() =~= h);
    assert(a::next(config,local,row0)==a::next(config,local,row));
    assert(next.1.1==a::replay(config,h.push(row)));
    assert(row.public==visible(n));
    assert(g::run(w,t::environment(a::protocol(config,z),quota),z.host,(s,(b,local)),h,seq![coin])==h.push(row));
}
// Reserve the reporter's own Extra command as a local public turn of the rich packet scheduler.
pub open spec fn monitored<B,C>(base:crate::interleaved::Setup<B,C>,who:u64)->crate::interleaved::Setup<B,C>{
    crate::interleaved::Setup{
        observer:forward(base.observer,who),
        route:|phases:Seq<crate::machine::Phase>,history:g::HostHistory<a::Event>,act:t::Action<a::Command>|
            if act matches t::Action::Extra(c) && c.id==who {crate::interleaved::Job::Public}
            else{(base.route)(phases,history,act)},..base}
}
pub proof fn rich<D:confined_boundary::effects::Hash,B,C>(base:crate::interleaved::Setup<B,C>,u:crate::interleaved::State<B,C>,
    n:Notice,input:g::Bytes)
    requires u.tape.len()>0,u.actor.1==a::replay(base.config,u.history),
        base.config.parties.corrupt.contains_key(n.command().id),base.config.parties.corrupt[n.command().id]==reporter(),
        u.actor.1.saved.contains_key(n.command().id),a::mail(u.actor.1,n.command().id).len()==0,
        t::environment(a::protocol(base.config,forward(base.observer,n.fields().0)),base.idx.len())(u.history)==Some((input,signal(n))),
    ensures {
        let z=monitored(base,n.fields().0);let d=crate::interleaved::driver::<D,B,C>(z);
        let next=(d.receive)(u,crate::machine::Event::Local);
        &&& (d.choose)(u)==Some(crate::machine::Command::Local)
        &&& next.history==u.history.push(g::Round{signal:signal(n),public:visible(n),private:seq![]})
        &&& next.seats==u.seats && next.app==u.app && next.inconsistent==u.inconsistent
        &&& next.actor.1==a::replay(z.config,next.history) && next.actor.1.saved==u.actor.1.saved
        &&& next.tape==u.tape.skip(1)
    },
{
    let z=monitored(base,n.fields().0);let h=u.history;
    dispatch(base.observer,n,g::host_history(h));
    let act=t::Action::Extra(n.command());
    assert(crate::interleaved::turn(z,u)==Some((input,signal(n),act)));
    assert(crate::interleaved::plan(z,u,input,act) is Show);
    crate::interleaved::visible_actor::<D,B,C>(z,u,input,signal(n),act);
    let own=u.actor.1.saved;assert(own.insert(n.command().id,own[n.command().id]) =~= own);
}
pub proof fn class_keeps_mask_private()
    ensures terminal(Mode::Class,1,0)==terminal(Mode::Class,1,0x2000),
        selected(1,0)!=selected(1,0x2000),terminal(Mode::Hidden,-1i32,0).is_none(),
{assert((0i16 & 0x2038i16)==0i16) by(bit_vector);assert((0x2000i16 & 0x2038i16)==0x2000i16) by(bit_vector);}
}
