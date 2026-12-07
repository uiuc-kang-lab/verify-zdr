//! Pipe projection of the signed diagnostic syscall census. Public descriptor
//! classes summarize identities checked by the tracer; the returned stdin dup
//! is the one numeric descriptor needed at the private read.
#[path="startup_descriptor_table.rs"]
pub mod table;
use vstd::prelude::*;
verus! {
pub type Row=(u16,u8,u8);
pub enum File { Input, Alias(int), Frame, Maps, Policy, Random, Network, Image }
pub enum Op {
    Exec, Local(u16), Open(File), Socket, MissingSsl, Close(File), Use(u16,File),
    Dup(int), Read(File), Submit(File), Invalid
}
pub open spec fn class(f:File)->u8 {
    match f {File::Input|File::Alias(_)=>1,File::Frame=>3,File::Maps=>4,File::Policy=>5,
        File::Random=>6,File::Network=>7,File::Image=>8}
}
pub open spec fn file(c:u8)->Option<File> {
    match c {1=>Some(File::Input),3=>Some(File::Frame),4=>Some(File::Maps),5=>Some(File::Policy),
        6=>Some(File::Random),7=>Some(File::Network),8=>Some(File::Image),_=>None}
}
pub open spec fn local(n:u16)->bool {
    n==12 || n==158 || n==218 || n==273 || n==334 || n==302 || n==267 || n==318
    || n==10 || n==7 || n==13 || n==204 || n==131 || n==9 || n==186 || n==202 || n==39
}
pub open spec fn decode(r:Row,alias:int)->Op {
    let (n,c,o)=r;
    if r==(322u16,8u8,1u8) {Op::Exec}
    else if r==(257u16,9u8,0u8) {Op::MissingSsl}
    else if r==(0u16,1u8,2u8) {Op::Submit(File::Alias(alias))}
    else if o!=1 {Op::Invalid}
    else if c==0 && local(n) {Op::Local(n)}
    else if file(c) is None {Op::Invalid}
    else {
        let f=file(c).unwrap();
        if n==257 {Op::Open(f)} else if n==41 && c==7 {Op::Socket}
        else if n==72 && c==1 {Op::Dup(alias)}
        else if n==0 {Op::Read(f)} else if n==3 {Op::Close(f)}
        else if n==5 || n==332 || n==42 || n==54 || n==44 || n==45 || n==72 {Op::Use(n,f)}
        else {Op::Invalid}
    }
}
pub open spec fn encode(op:Op)->Row {
    match op {
        Op::Exec=>(322,8,1),Op::Local(n)=>(n,0,1),Op::Open(f)=>(257,class(f),1),
        Op::Socket=>(41,7,1),Op::MissingSsl=>(257,9,0),Op::Close(f)=>(3,class(f),1),
        Op::Use(n,f)=>(n,class(f),1),Op::Dup(_)=>(72,1,1),Op::Read(f)=>(0,class(f),1),
        Op::Submit(f)=>(0,class(f),2),Op::Invalid=>(65535,255,255)
    }
}
pub open spec fn private_file(f:File)->bool { f is Input || f is Alias }
pub struct State {
    pub live:ISet<File>, pub unread:Seq<u8>, pub returned:Seq<u8>,
    pub submitted:Option<File>, pub report:Seq<Row>,
}
pub open spec fn live_at(k:nat,d:int)->ISet<File> {
    ISet::new(|f:File| match f {
        File::Input|File::Frame=>true, File::Alias(x)=>k>=72 && x==d, File::Image=>k==0,
        File::Maps=>16<k<=20, File::Policy=>31<k<=35, File::Network=>36<k,
        File::Random=>40<k<=42 || 43<k,
    })
}
pub open spec fn enabled(s:State,op:Op)->bool {
    s.submitted is None && match op {
        Op::Exec=>s.live.contains(File::Image),
        Op::Open(f)=>!s.live.contains(f) && (f is Maps || f is Policy || f is Random),
        Op::Socket=>!s.live.contains(File::Network),
        Op::Close(f)|Op::Use(_,f)|Op::Read(f)|Op::Submit(f)=>s.live.contains(f),
        Op::Dup(d)=>3<=d<1024 && s.live.contains(File::Input) && !s.live.contains(File::Alias(d)),
        Op::Local(_)|Op::MissingSsl=>true, Op::Invalid=>false,
    }
}
// A completed read on an input descriptor can consume bytes. A syscall-entry
// stop registers an outstanding read and leaves pipe bytes with the writer's pipe.
pub open spec fn step(s:State,op:Op,amount:nat)->State {
    let live=match op {
        Op::Exec=>s.live.remove(File::Image),Op::Open(f)=>s.live.insert(f),
        Op::Socket=>s.live.insert(File::Network),Op::Close(f)=>s.live.remove(f),
        Op::Dup(d)=>s.live.insert(File::Alias(d)),_=>s.live,
    };
    let count=if let Op::Read(f)=op {
        if private_file(f) { if amount<=s.unread.len() {amount} else {s.unread.len()} } else {0}
    } else {0};
    State { live, unread:s.unread.skip(count as int), returned:s.returned+s.unread.take(count as int),
        submitted:if let Op::Submit(f)=op {Some(f)} else {s.submitted}, report:s.report.push(encode(op)) }
}
pub open spec fn run(payload:Seq<u8>,alias:int,amounts:spec_fn(nat)->nat,k:nat)->State
    decreases k,
{
    if k==0 {State {live:live_at(0,alias),unread:payload,returned:Seq::empty(),submitted:None,report:Seq::empty()}}
    else {let i=(k-1) as nat; step(run(payload,alias,amounts,i),decode(table::row(i),alias),amounts(i))}
}
pub open spec fn report(k:nat)->Seq<Row> {Seq::new(k,|i:int| table::row(i as nat))}
pub proof fn prefix(payload:Seq<u8>,d:int,amounts:spec_fn(nat)->nat,k:nat)
    requires payload.len()==65,3<=d<1024,k<=73,
    ensures ({
        let s=run(payload,d,amounts,k);
        &&& s.unread==payload && s.returned.len()==0 && s.live==live_at(k,d)
        &&& s.report==report(k)
        &&& s.submitted==if k==73 {Some(File::Alias(d))} else {None}
        &&& k<73 ==> enabled(s,decode(table::row(k),d))
    }),
    decreases k,
{
    if k>0 {
        let i=(k-1) as nat;
        prefix(payload,d,amounts,i);
        let prev=run(payload,d,amounts,i);
        let op=decode(table::row(i),d);
        assert(prev.live==live_at(i,d));
        assert(step(prev,op,amounts(i)).live =~= live_at(k,d));
        assert(encode(op)==table::row(i));
        assert(!(op is Read && private_file(op->Read_0)));
        assert(payload.skip(0) =~= payload);
        assert(report(i).push(table::row(i)) =~= report(k));
    }
}
pub proof fn coupled_cut(left:Seq<u8>,right:Seq<u8>,a:int,b:int,
    ea:spec_fn(nat)->nat,eb:spec_fn(nat)->nat,k:nat)
    requires left.len()==65,right.len()==65,3<=a<1024,3<=b<1024,k<=73,
    ensures run(left,a,ea,k).report==run(right,b,eb,k).report,
        run(left,a,ea,k).unread==left,run(right,b,eb,k).unread==right,
        run(left,a,ea,k).returned.len()==0,run(right,b,eb,k).returned.len()==0,
{
    prefix(left,a,ea,k);prefix(right,b,eb,k);
}
// A reader of this finite disclosure may decide when to stop from the entire
// observed prefix, without giving it private payloads or a guessed cut index.
pub open spec fn stop(p:Seq<u8>,d:int,a:spec_fn(nat)->nat,
    decide:spec_fn(Seq<Row>)->bool,k:nat)->nat decreases 73-k {
    if k>=73 || decide(run(p,d,a,k).report) {k}
    else {stop(p,d,a,decide,k+1)}
}
pub proof fn coupled_stop(left:Seq<u8>,right:Seq<u8>,a:int,b:int,ea:spec_fn(nat)->nat,
    eb:spec_fn(nat)->nat,decide:spec_fn(Seq<Row>)->bool,k:nat)
    requires left.len()==65,right.len()==65,3<=a<1024,3<=b<1024,k<=73,
    ensures k<=stop(left,a,ea,decide,k)<=73,
        stop(left,a,ea,decide,k)==stop(right,b,eb,decide,k),
        run(left,a,ea,stop(left,a,ea,decide,k)).unread==left,
        run(right,b,eb,stop(right,b,eb,decide,k)).unread==right,
    decreases 73-k,
{
    coupled_cut(left,right,a,b,ea,eb,k);
    if k<73 && !decide(run(left,a,ea,k).report) {coupled_stop(left,right,a,b,ea,eb,decide,k+1);}
}

}

#[cfg(shared_record)]
use crate::{retired_epoch as epoch,instruction_count_game as game,sidecar_instruction_count as gate};
#[cfg(shared_record)]
verus! {
// The signed syscall rows do not contain retired PCs. The separate condition
// on the actual capture supplies the native reader position and run ownership.
pub open spec fn reader(s:State)->game::preload::Trace {
    if s.submitted is Some {
        seq![game::preload::Attempt{mode:game::preload::Mode::Single,result:game::preload::Result::Submitted}]
    } else {Seq::empty()}
}
pub proof fn at_authenticated_read(payload:Seq<u8>,alias:int,counts:spec_fn(nat)->nat,
    profile:gate::Profile,reg:epoch::Registry,v:epoch::Capture,
    w:game::genuine::Window,e:game::entry::Window)
    requires payload.len()==65,3<=alias<1024,epoch::matches_windows(profile,reg,v),
        v.cut.entry==Some(e),e.begin==0,e.end==game::entry::total(e.input),
        epoch::in_input_reader(reg,v,w,reader(run(payload,alias,counts,73))),
    ensures run(payload,alias,counts,73).unread==payload && run(payload,alias,counts,73).returned.len()==0,
        epoch::amount(reg,v.runs,Some(epoch::Component::AuthenticatedEntry))
        +epoch::amount(reg,v.runs,Some(epoch::Component::GenuineRequest))
        +epoch::amount(reg,v.runs,Some(epoch::Component::Tokenizer))==game::entry::total(e.input)+92,
{
    prefix(payload,alias,counts,73);
    epoch::authenticated_input_boundary(profile,reg,v,w,e,false);
}
}
