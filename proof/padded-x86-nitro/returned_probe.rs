// Staged with the retained stopped reader and the adaptive application observer.
#[derive(PartialEq, Eq)]
pub enum ReturnClass { One, Zero, Again }

pub open spec fn outcome(c:ReturnClass)->ResultAtCut {
    match c { ReturnClass::One=>ResultAtCut::Byte(0),
        ReturnClass::Zero=>ResultAtCut::Eof, ReturnClass::Again=>ResultAtCut::WouldBlock }
}

fn classify(raw:i64)->(answer:Option<ResultAtCut>)
    ensures answer==match raw {
        1=>Some(outcome(ReturnClass::One)), 0=>Some(outcome(ReturnClass::Zero)),
        -11=>Some(outcome(ReturnClass::Again)), _=>None,
    },
{
    match raw { 1=>Some(ResultAtCut::Byte(0)), 0=>Some(ResultAtCut::Eof),
        -11=>Some(ResultAtCut::WouldBlock), _=>None }
}

// The numeric return carries no byte value. The value comes from the public
// first request-header octet at the current cursor.
pub open spec fn at_return(l:Local,c:ReturnClass)->bool {
    &&& l.used<=l.sent.len()
    &&& match c {
        ReturnClass::One=>l.used<l.sent.len() && l.sent[l.used as int]==0u8,
        ReturnClass::Zero=>l.used==l.sent.len() && l.shut,
        ReturnClass::Again=>l.used==l.sent.len() && !l.shut,
    }
}
pub type Returns<T> = spec_fn(History<T>,T,Route)->ReturnClass;

pub open spec fn from_returns<T>(act:Schedule<T>,classes:Returns<T>,past:History<T>,fuel:nat)
    ->History<T> decreases fuel {
    if fuel==0 {past} else {match act(past) {
        Move::Stop=>past,
        Move::Other(v)=>from_returns(act,classes,past.push(Mark::Other(v)),(fuel-1) as nat),
        Move::Read(v,p)=>from_returns(act,classes,
            past.push(Mark::Read(v,p.route,outcome(classes(past,v,p.route)))),(fuel-1) as nat),
    }}
}

pub open spec fn qualified<T>(act:Schedule<T>,classes:Returns<T>,past:History<T>,fuel:nat)
    ->bool decreases fuel {
    fuel==0 || match act(past) {
        Move::Stop=>true,
        Move::Other(v)=>qualified(act,classes,past.push(Mark::Other(v)),(fuel-1) as nat),
        Move::Read(v,p)=>at_return(p.read,classes(past,v,p.route))
            && qualified(act,classes,past.push(Mark::Read(v,p.route,result(p.read))),(fuel-1) as nat),
    }
}

pub proof fn completed_reads<T>(act:Schedule<T>,classes:Returns<T>,past:History<T>,fuel:nat)
    requires qualified(act,classes,past,fuel),
    ensures from_returns(act,classes,past,fuel)==walk(act,past,fuel,true),
    decreases fuel,
{
    if fuel>0 {match act(past) {
        Move::Stop=>{},
        Move::Other(v)=>completed_reads(act,classes,past.push(Mark::Other(v)),(fuel-1) as nat),
        Move::Read(v,p)=>{
            match classes(past,v,p.route) { ReturnClass::One=>{},ReturnClass::Zero=>{},ReturnClass::Again=>{} }
            assert(outcome(classes(past,v,p.route))==result(p.read));
            completed_reads(act,classes,past.push(Mark::Read(v,p.route,result(p.read))),(fuel-1) as nat);
        }
    }}
}

// Linux pairs syscall entry and exit by task. Capture the route at entry;
// the raw return record has no descriptor. A later entry may reuse the task.
pub enum Cut { Enter(nat,Route), Other(nat), Exit(nat,Route,Local,ReturnClass) }
pub enum Seen { Enter(nat,Route), Other(nat), Done(nat,Route,ResultAtCut) }
pub type InFlight = Map<nat,Route>;

pub open spec fn allowed(m:InFlight,e:Cut)->bool {
    match e {
        Cut::Enter(t,_)=>!m.contains_key(t),
        Cut::Exit(t,r,l,c)=>m.contains_key(t) && m[t]==r && at_return(l,c),
        Cut::Other(_)=>true,
    }
}
pub open spec fn advance(m:InFlight,e:Cut)->InFlight {
    match e { Cut::Enter(t,r)=>m.insert(t,r), Cut::Exit(t,_,_,_)=>m.remove(t), _=>m }
}
pub enum Metadata { Enter(nat,Route), Other(nat), Exit(nat,ReturnClass) }
pub open spec fn metadata(e:Cut)->Metadata {
    match e { Cut::Enter(t,r)=>Metadata::Enter(t,r), Cut::Other(v)=>Metadata::Other(v),
              Cut::Exit(t,_,_,c)=>Metadata::Exit(t,c) }
}
pub open spec fn dispatch(m:InFlight,e:Metadata)->(Seen,InFlight) {
    match e {
        Metadata::Enter(t,r)=>(Seen::Enter(t,r),m.insert(t,r)),
        Metadata::Other(v)=>(Seen::Other(v),m),
        Metadata::Exit(t,c)=>(Seen::Done(t,m[t],outcome(c)),m.remove(t)),
    }
}
pub open spec fn physical_event(e:Cut)->Seen {
    match e {
        Cut::Enter(t,r)=>Seen::Enter(t,r), Cut::Other(v)=>Seen::Other(v),
        Cut::Exit(t,r,l,_)=>Seen::Done(t,r,result(l)),
    }
}
pub enum Next { Stop, Step(Cut) }
pub type Driver = spec_fn(Seq<Seen>)->Next;
pub open spec fn pending_run(d:Driver,h:Seq<Seen>,m:InFlight,fuel:nat,physical:bool)
    ->(Seq<Seen>,InFlight) decreases fuel {
    if fuel==0 {(h,m)} else {match d(h) {
        Next::Stop=>(h,m),
        Next::Step(e)=>{
            let (seen,next)=if physical {(physical_event(e),advance(m,e))} else {dispatch(m,metadata(e))};
            pending_run(d,h.push(seen),next,(fuel-1) as nat,physical)
        },
    }}
}
pub open spec fn returns_linked(d:Driver,h:Seq<Seen>,m:InFlight,fuel:nat)->bool decreases fuel {
    fuel==0 || match d(h) {
        Next::Stop=>true,
        Next::Step(e)=>allowed(m,e) && returns_linked(d,h.push(physical_event(e)),advance(m,e),(fuel-1) as nat),
    }
}
pub proof fn pending_prefix(d:Driver,h:Seq<Seen>,m:InFlight,fuel:nat)
    requires returns_linked(d,h,m,fuel),
    ensures pending_run(d,h,m,fuel,true)==pending_run(d,h,m,fuel,false),
    decreases fuel,
{
    if fuel>0 {match d(h) {
        Next::Stop=>{},
        Next::Step(e)=>{
            match e { Cut::Exit(_,_,_,c)=>{match c {ReturnClass::One=>{},ReturnClass::Zero=>{},ReturnClass::Again=>{}}}, _=>{} }
            assert(dispatch(m,metadata(e))==(physical_event(e),advance(m,e)));
            pending_prefix(d,h.push(physical_event(e)),advance(m,e),(fuel-1) as nat);
        }
    }}
}

// At a Linux restart marker the attempt has left the kernel, but the user
// still has no recv result. A handler can itself make or interrupt a call.
// On x86_64 the saved syscall number for recvfrom is 45. Interpret the
// restored register only in an enrolled rt_sigreturn for a suspended peek.
fn restore_x86(raw:i64)->(retry:Option<bool>)
    ensures retry==if raw==45 {Some(true)} else if raw== -4 {Some(false)} else {None},
{
    match raw {45=>Some(true), -4=>Some(false), _=>None}
}
pub struct SigState { pub live:InFlight, pub parked:Map<nat,Seq<Route>> }
pub enum SigCut { Ordinary(Cut), Suspend(nat,Route), Restore(nat,Route,bool) }
pub enum SigMeta { Ordinary(Metadata), Suspend(nat), Restore(nat,bool) }
pub enum SigSeen { Ordinary(Seen), Suspended(nat,Route), Restored(nat,Route,bool) }

pub open spec fn stack(s:SigState,t:nat)->Seq<Route> {
    if s.parked.contains_key(t) {s.parked[t]} else {seq![]}
}
pub open spec fn signal_allowed(s:SigState,e:SigCut)->bool {
    match e {
        SigCut::Ordinary(x)=>allowed(s.live,x),
        SigCut::Suspend(t,r)=>s.live.contains_key(t) && s.live[t]==r,
        SigCut::Restore(t,r,_)=>!s.live.contains_key(t) && stack(s,t).len()>0 && stack(s,t).last()==r,
    }
}
pub open spec fn sigmeta(e:SigCut)->SigMeta {
    match e {SigCut::Ordinary(x)=>SigMeta::Ordinary(metadata(x)), SigCut::Suspend(t,_)=>SigMeta::Suspend(t),
             SigCut::Restore(t,_,retry)=>SigMeta::Restore(t,retry)}
}
pub open spec fn signal_decode(s:SigState,x:SigMeta)->(SigSeen,SigState) {
    match x {
        SigMeta::Ordinary(e)=>{
            let (v,next)=dispatch(s.live,e);
            (SigSeen::Ordinary(v),SigState{live:next,..s})
        },
        SigMeta::Suspend(t)=>{
            let r=s.live[t];
            (SigSeen::Suspended(t,r),SigState{live:s.live.remove(t),parked:s.parked.insert(t,stack(s,t).push(r))})
        },
        SigMeta::Restore(t,retry)=>{
            let frames=stack(s,t);
            (SigSeen::Restored(t,frames.last(),retry),SigState{parked:s.parked.insert(t,frames.drop_last()),..s})
        },
    }
}
pub open spec fn signal_actual(s:SigState,e:SigCut)->(SigSeen,SigState) {
    match e {
        SigCut::Ordinary(x)=>(SigSeen::Ordinary(physical_event(x)),SigState{live:advance(s.live,x),..s}),
        SigCut::Suspend(t,r)=>(SigSeen::Suspended(t,r),
            SigState{live:s.live.remove(t),parked:s.parked.insert(t,stack(s,t).push(r))}),
        SigCut::Restore(t,r,retry)=>(SigSeen::Restored(t,r,retry),
            SigState{parked:s.parked.insert(t,stack(s,t).drop_last()),..s}),
    }
}
pub type SigDriver = spec_fn(Seq<SigSeen>)->Option<SigCut>;
pub open spec fn signal_run(d:SigDriver,h:Seq<SigSeen>,s:SigState,n:nat,physical:bool)
    ->(Seq<SigSeen>,SigState) decreases n {
    if n==0 {(h,s)} else {match d(h) {
        None=>(h,s), Some(e)=>{
            let (v,next)=if physical {signal_actual(s,e)} else {signal_decode(s,sigmeta(e))};
            signal_run(d,h.push(v),next,(n-1) as nat,physical)
        }
    }}
}
pub open spec fn signal_linked(d:SigDriver,h:Seq<SigSeen>,s:SigState,n:nat)->bool decreases n {
    n==0 || match d(h) {None=>true,Some(e)=>{
        let (v,next)=signal_actual(s,e);
        signal_allowed(s,e) && signal_linked(d,h.push(v),next,(n-1) as nat)
    }}
}
pub proof fn signal_prefix(d:SigDriver,h:Seq<SigSeen>,s:SigState,n:nat)
    requires signal_linked(d,h,s,n),
    ensures signal_run(d,h,s,n,true)==signal_run(d,h,s,n,false), decreases n,
{
    if n>0 {if let Some(e)=d(h) {
        match e { SigCut::Ordinary(Cut::Exit(_,_,_,c))=>{match c {
            ReturnClass::One=>{}, ReturnClass::Zero=>{}, ReturnClass::Again=>{}
        }}, _=>{} }
        let (v,next)=signal_actual(s,e);
        assert(signal_decode(s,sigmeta(e))==(v,next));
        signal_prefix(d,h.push(v),next,(n-1) as nat);
    }}
}
