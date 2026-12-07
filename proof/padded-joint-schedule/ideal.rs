//! Split public receipt processing from the protected addressed return queue.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::{self,Address},delivery as d,duplex::Frame,joint,joint_view as j,
    queue_game as e,routing as r,schedule as s,service,stopped,two,workers as w};
verus! {
pub enum Command {Receive(Address,j::Policy,service::Input),Poll(Address),Confirm(Address,service::Input)}
pub struct Memory {
    pub cursors:Seq<r::Cursor>,pub seen:Seq<s::Frames>,pub writers:Map<e::Address,bool>,
    pub pending:Map<e::Address,(j::Policy,Frame,Frame)>,
}
pub struct Plan {pub next:Memory,pub visible:s::Public,pub poll:Option<(Address,bool)>}
pub open spec fn project(s:s::State)->Memory {
    Memory{cursors:s.c,seen:s.seen,writers:s.queue.1,pending:s.pending}
}
pub open spec fn empty()->Memory {
    Memory{cursors:seq![],seen:seq![],writers:Map::empty(),pending:Map::empty()}
}
pub open spec fn adapt(a:Command)->s::Action {
    match a {Command::Receive(a,p,i)=>s::Action::Receive(a,p,i),Command::Poll(a)=>s::Action::Poll(a),
        Command::Confirm(a,i)=>s::Action::Confirm(a,i)}
}
pub open spec fn refused(m:Memory,a:Address)->Plan {
    Plan{next:m,visible:s::Public::Delivery(d::Public::Refused(a)),poll:None}
}
pub open spec fn plan<D:Hash>(idx:Seq<Address>,m:Memory,a:Command)->Plan {
    let addr=match a {Command::Receive(a,_,_)=>a,Command::Poll(a)=>a,Command::Confirm(a,_)=>a};
    let key=addressed::key(addr);let i=addr.socket as int;
    let bound=i<m.seen.len() && i<idx.len() && idx[i]==addr;
    let complete=bound && i<m.cursors.len() && m.cursors[i].phase==5;
    match a {
        Command::Receive(_,p,input)=>if !complete || m.writers.contains_key(key) {refused(m,addr)}else{
            let policy=s::through(p);
            let view=two::View{history:stopped::History{offer:None,first:None,second:None},traffic:Some(m.seen[i])};
            let(q,r)=d::packets(view,policy);
            let(o,done)=service::observe::<D>(policy,input,q,r);
            let pending=if r.is_some() && input(o.request,o.response,o.written).is_none() {
                m.pending.insert(key,(policy,q,r))
            }else{m.pending};
            Plan{next:Memory{writers:m.writers.insert(key,done),pending,..m},
                visible:s::Public::Delivery(d::Public::Receive(addr,o)),poll:Some((addr,done))}
        },
        Command::Poll(_)=>if !bound || !m.writers.contains_key(key) {refused(m,addr)}else{
            Plan{next:m,visible:s::Public::Delivery(d::Public::Poll(addr)),poll:Some((addr,m.writers[key]))}
        },
        Command::Confirm(_,input)=>if !complete || !m.pending.contains_key(key){refused(m,addr)}else{
            let(p,q,r)=m.pending[key];let o=service::observe::<D>(p,input,q,r).0;
            if input(o.request,o.response,o.written).is_none(){refused(m,addr)}else{
                Plan{next:Memory{pending:m.pending.remove(key),..m},
                    visible:s::Public::Confirmation(addr,o.received,o.confirmed),poll:None}
            }
        },
    }
}
pub open spec fn world<D:Hash>(idx:Seq<Address>)->joint::World<(e::State<()>,Memory),((),()),s::Public,(),Command> {
    joint::ideal(
        |m:Memory,a:Command,_:()|plan::<D>(idx,m,a),
        |f:e::State<()>,_:(),_:Command,p:Plan,_:()|match p.poll {
            Some((a,done))=>addressed::poll(f,a,done),None=>(f,(),seq![]),
        },
        |_:Memory,_:Command,p:Plan,_:(),_:()|(p.next,p.visible))
}
pub proof fn receipt<D:Hash>(v:w::Views,idx:Seq<Address>,s:s::State,signal:Seq<u8>,a:Command)
    ensures ({
        let t=s::advance::<D>(v,idx,s,signal,adapt(a));
        let (state,public,private)=world::<D>(idx)((s.queue.0,project(s)),(),a,((),()));
        &&& t.queue.0==state.0 && project(t)==state.1
        &&& t.h==s.h.push(joint::Round{signal,public,private})
    }),
{
    match a {Command::Receive(_,_,_)=>{},Command::Poll(_)=>{},Command::Confirm(_,_)=>{}}
}
pub proof fn isolation<D:Hash>(idx:Seq<Address>,f:e::State<()>,g:e::State<()>,m:Memory,a:Command)
    ensures ({
        let x=world::<D>(idx)((f,m),(),a,((),()));
        let y=world::<D>(idx)((g,m),(),a,((),()));
        &&& x.0.1==y.0.1 && x.1==y.1
    }),
{}
// Launched notices and addressed answers are externally supplied public events.
pub open spec fn ingest(m:Memory,event:s::Public)->Memory {
    match event {
        s::Public::Launched(_)=>Memory{cursors:m.cursors.push(r::origin()),seen:m.seen.push((None,None)),..m},
        s::Public::Read(q,a)=>{
            let pos=if q.address<m.cursors.len(){m.cursors[q.address as int]}else{r::origin()};
            Memory{cursors:r::next(m.cursors,q,a),seen:s::record(m.seen,pos,q,a),..m}
        },
        _=>m,
    }
}
pub proof fn public_step<D:Hash>(v:w::Views,idx:Seq<Address>,s:s::State,signal:Seq<u8>,a:s::Action)
    requires a is Read || (a is NextLaunch && s.c.len()<v.len()),
    ensures ({
        let t=s::advance::<D>(v,idx,s,signal,a);
        &&& t.queue.0==s.queue.0 && project(t)==ingest(project(s),t.h.last().public)
        &&& t.h==s.h.push(joint::Round{signal,public:t.h.last().public,private:seq![]})
    }),
{}
pub proof fn initialized(q:e::State<()>)
    ensures project(s::initial(q))==empty(),s::initial(q).queue.0==q,
{}

// The environment retains the genuine joint history and may use earlier private
// replies to decide its next public signal. The host sees its original public projection.
pub open spec fn receipt_schedule(env:joint::Env<s::Public,()>,host:joint::Host<s::Public,Command>)->s::Schedule {
    s::Schedule{env,host:|h:joint::HostHistory<s::Public>,b:Seq<u8>|adapt(host(h,b)),test:|_:s::Trace|true}
}
pub proof fn histories<D:Hash>(v:w::Views,idx:Seq<Address>,s:s::State,env:joint::Env<s::Public,()>,
    host:joint::Host<s::Public,Command>,tape:Seq<((),())>)
    ensures s::walk::<D>(v,idx,s,receipt_schedule(env,host),tape.len()).state.h==
        joint::run(world::<D>(idx),env,host,(s.queue.0,project(s)),s.h,tape),
    decreases tape.len(),
{
    if tape.len()>0 {if let Some((_,signal))=env(s.h) {
        let a=host(joint::host_history(s.h),signal);
        receipt::<D>(v,idx,s,signal,a);
        let t=s::advance::<D>(v,idx,s,signal,adapt(a));
        histories::<D>(v,idx,t,env,host,tape.skip(1));
    }}
}
}
