//! Scheduled fragment reads over frames emitted by the reached packet machine.
use vstd::prelude::*;
use crate::{actors as a,machine::Phase,pending::{Event,Returned},routing as r,timed,wire_port as wire,workers as w};
verus! {
pub enum Permit {Wait,Read,Fault}
pub struct Tickets {pub pending:Map<usize,wire::Read>,pub failed:Set<usize>}
pub open spec fn initial()->Tickets { Tickets{pending:Map::empty(),failed:Set::empty()} }
pub enum Availability {NotYet,Absent,NoApplication,Frame(Seq<u8>),Invalid}
pub open spec fn available(views:w::Views,phases:Seq<Phase>,k:wire::Read)->Availability {
    let i=k.socket as int;
    if i>=views.len() || i>=phases.len() || k.phase<1 || k.phase>4 || k.budget==0 {Availability::Invalid}
    else if (k.phase==3 && phases[i] is Request) || (k.phase==4 && (phases[i] is Request || phases[i] is Response)) {
        Availability::NotYet
    }else{
        match r::slot(views[i],k.phase as nat) {
            r::Slot::Present(bytes)=>if k.offset<=bytes.len(){Availability::Frame(bytes)}else{Availability::Invalid},
            r::Slot::Absent=>Availability::Absent,r::Slot::NoApplication=>Availability::NoApplication,
        }
    }
}
pub open spec fn backed(k:wire::Read,bytes:Seq<u8>,v:Returned)->bool {
    v.fits(k) && v.answer()==wire::slice(bytes,k)
}
pub open spec fn result(k:wire::Read,a:Availability)->Event {
    match a {
        Availability::NotYet=>Event::Wait(k),
        Availability::Absent=>Event::Complete(k,Returned::Absent),
        Availability::NoApplication=>Event::Complete(k,Returned::NoApplication),
        Availability::Frame(bytes)=>if exists|v:Returned|backed(k,bytes,v) {
            Event::Complete(k,choose|v:Returned|backed(k,bytes,v))
        }else{Event::Fault(k)},
        Availability::Invalid=>Event::Fault(k),
    }
}
pub open spec fn admitted(t:Tickets,mode:timed::Mode,k:wire::Read)->bool {
    !t.failed.contains(k.socket) && match mode {
        timed::Mode::Begin=>!t.pending.contains_key(k.socket),
        timed::Mode::Poll=>t.pending.contains_key(k.socket) && t.pending[k.socket]==k,
    }
}
pub open spec fn call(views:w::Views,phases:Seq<Phase>,t:Tickets,mode:timed::Mode,k:wire::Read,c:Permit)->(Tickets,Event) {
    if !admitted(t,mode,k) {(t,Event::Denied)}else{
        let e=match c {Permit::Wait=>Event::Wait(k),Permit::Fault=>Event::Fault(k),Permit::Read=>result(k,available(views,phases,k))};
        let p=if e is Wait{t.pending.insert(k.socket,k)}else{t.pending.remove(k.socket)};
        let failed=if e is Fault{t.failed.insert(k.socket)}else{t.failed};
        (Tickets{pending:p,failed},e)
    }
}
pub open spec fn ports(views:w::Views,phases:Seq<Phase>)->a::Ports<Tickets,Permit> {
    a::Ports{call:|t:Tickets,m:timed::Mode,k:wire::Read,c:Permit|call(views,phases,t,m,k,c),
        observe:|t:Tickets,_:a::Event|t}
}
pub proof fn outstanding(views:w::Views,phases:Seq<Phase>,t:Tickets,m:timed::Mode,k:wire::Read)
    requires admitted(t,m,k),available(views,phases,k) is NotYet,
    ensures ({let(n,e)=call(views,phases,t,m,k,Permit::Read);
        &&& e==Event::Wait(k) && n.pending.contains_key(k.socket) && n.pending[k.socket]==k && n.failed==t.failed
        &&& !admitted(n,timed::Mode::Begin,k) && admitted(n,timed::Mode::Poll,k)
    }),
{}
pub proof fn decoded(views:w::Views,phases:Seq<Phase>,t:Tickets,m:timed::Mode,k:wire::Read,c:Permit,cursors:Seq<r::Cursor>)
    requires cursors.len()==views.len(),k.socket<views.len(),k.phase==cursors[k.socket as int].phase,k.offset==cursors[k.socket as int].offset,
    ensures call(views,phases,t,m,k,c).1 matches Event::Complete(j,v) ==> j==k && v.fits(k)
        && v.answer()==r::answer(views,cursors,crate::pending::query(k)) && !call(views,phases,t,m,k,c).0.pending.contains_key(k.socket),
{
    if k.socket<phases.len() {
        match r::slot(views[k.socket as int],k.phase as nat) {
            r::Slot::Present(bytes)=>{},r::Slot::Absent=>{},r::Slot::NoApplication=>{}
        }
    }
}
/// A concrete completed frame supplies the byte witness. Neither the timing coin
/// nor a pre-recorded response carries a predicted ciphertext.
pub fn copy_frame(complete:&[u8],k:wire::Read)->(v:Returned)
    requires k.budget>0,k.offset<=complete.len(),
    ensures backed(k,complete@,v),
{
    let remaining=complete.len()-k.offset;
    let end=remaining<k.budget;
    let length=if end{remaining}else{k.budget};
    let slice=vstd::slice::slice_subrange(complete,k.offset,k.offset+length);
    let bytes=vstd::slice::slice_to_vec(slice);
    proof {
        let rest=complete@.skip(k.offset as int);
        assert(bytes@ =~= (if end{rest}else{rest.take(k.budget as int)}));
    }
    Returned::Data(bytes,end)
}
pub fn completed_frame(complete:&[u8],k:wire::Read,Ghost(views):Ghost<w::Views>,Ghost(phases):Ghost<Seq<Phase>>,
    Ghost(t):Ghost<Tickets>,Ghost(mode):Ghost<timed::Mode>)->(out:Returned)
    requires k.budget>0,k.offset<=complete.len(),admitted(t,mode,k),available(views,phases,k)==Availability::Frame(complete@),
    ensures call(views,phases,t,mode,k,Permit::Read).1 matches Event::Complete(j,v) && j==k && v.answer()==out.answer()
        && v.answer()==wire::slice(complete@,k),
{
    let v=copy_frame(complete,k);
    proof {assert(exists|w:Returned|backed(k,complete@,w));}
    v
}

pub proof fn returned_agrees<D:confined_boundary::effects::Hash>(z:crate::interleaved::Setup<Tickets,Permit>,
    u:crate::interleaved::State<Tickets,Permit>,input:crate::joint::Bytes,k:wire::Read,mode:timed::Mode)
    requires u.tape.len()>0,u.app.c.len()==u.seats.len(),
        (z.ports)(crate::interleaved::views(u),crate::interleaved::phases(u))==ports(crate::interleaved::views(u),crate::interleaved::phases(u)),
        wire::query(crate::ideal::project(u.app),crate::pending::query(k))==Some(k),
    ensures ({
        let policy=a::policy(z.config,ports(crate::interleaved::views(u),crate::interleaved::phases(u)));
        let state=crate::interleaved::core(z,u);
        let (_,e)=(policy.call)(u.actor,mode,k,u.tape[0]);
        match e {Event::Complete(j,v)=>j==k && v.fits(k) && !crate::interleaved::unavailable(u,k)
            && crate::confirmation::source_world::<D>()(state,input,crate::schedule::Action::Read(crate::pending::query(k)),()).1
                ==crate::schedule::Public::Read(crate::pending::query(k),v.answer()),_=>true}
    }),
{
    let views=crate::interleaved::views(u);let phases=crate::interleaved::phases(u);
    wire::representable(crate::ideal::project(u.app),crate::pending::query(k));
    decoded(views,phases,u.actor.0,mode,k,u.tape[0],u.app.c);
    assert(views.take(u.app.c.len() as int) =~= views);
}
pub proof fn visible_agrees<D:confined_boundary::effects::Hash>(z:crate::interleaved::Setup<Tickets,Permit>,
    u:crate::interleaved::State<Tickets,Permit>,input:crate::joint::Bytes,signal:crate::joint::Bytes,act:timed::Action<a::Command>)
    requires u.tape.len()>0,u.app.c.len()==u.seats.len(),
        (z.ports)(crate::interleaved::views(u),crate::interleaved::phases(u))==ports(crate::interleaved::views(u),crate::interleaved::phases(u)),
    ensures crate::interleaved::visible::<D,_,_>(z,u,input,signal,act).inconsistent==u.inconsistent,
{
    match act {
        timed::Action::Begin(k)=>if wire::query(crate::ideal::project(u.app),crate::pending::query(k))==Some(k) {
            returned_agrees::<D>(z,u,input,k,timed::Mode::Begin);
        },
        timed::Action::Poll(k)=>if wire::query(crate::ideal::project(u.app),crate::pending::query(k))==Some(k) {
            returned_agrees::<D>(z,u,input,k,timed::Mode::Poll);
        },
        _=>{}
    }
}
}
