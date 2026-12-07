pub mod generated_commit {
use super::*;
use crate::generated_flight::Flight;
use crate::online_prefix::{Cursor,Turn,End,initial,pick,perm};
use crate::common_driver::Driver;
use crate::bounded::{Lane,Outcome,backlog};
use crate::cursor::Input;
use crate::observer::{Route,Local,Notice,change};
use crate::ring_driver::Gate;

verus! {
pub struct Writer<'a> {
    driver:&'a Driver, flight:Flight, cursor:Cursor, dest:u8, held:Option<u32>, halted:bool,
}
#[derive(PartialEq,Eq,Debug)]
pub enum Result {Stopped,Finished,Exhausted,Unsupported,Closed,Full,Committed(usize)}
pub open spec fn code(d:u8,n:nat)->u32 {native_receipt::pack(1,1,0,d,n as u16)}
fn word(d:u8,n:u16)->(x:u32)
    ensures x==native_receipt::pack(1,1,0,d,n),
{((1u32)<<25)|((1u32)<<22)|((0u32)<<19)|((d as u32)<<16)|(n as u32)}
impl<'a> Writer<'a> {
    pub closed spec fn wire(&self)->Seq<u8>{self.flight.bytes()}
    pub closed spec fn offset(&self)->nat{self.flight.sent()}
    pub closed spec fn owner(&self)->Route{self.flight.owner()}
    pub closed spec fn destination(&self)->u8{self.dest}
    pub closed spec fn held(&self)->Option<u32>{self.held}
    pub closed spec fn finished(&self)->bool{self.halted}
    pub closed spec fn location(&self)->(usize,u32,u32){(self.cursor.id,self.cursor.width,self.cursor.rank)}
    pub closed spec fn plan(&self)->Driver{*self.driver}

    pub fn enroll(driver:&'a Driver,flight:Flight,dest:u8,draw:u32)->(o:Option<Self>)
        requires flight.sent()==0,
        ensures o.is_some()==(!flight.owner().to_service && (dest==1 || dest==3) &&
            driver.total>0 && (draw as nat)<((0x100000000nat/driver.total as nat)*driver.total as nat)),
            o matches Some(w) ==> w.wire()==flight.bytes() && w.offset()==0 && w.owner()==flight.owner() &&
                w.destination()==dest && w.held()==None && !w.finished() && w.plan()==*driver &&
                w.location()==(0usize,driver.total,(draw%driver.total) as u32),
    {
        if flight.address().to_service || (dest!=1 && dest!=3) {return None;}
        let rank=match initial(draw,driver.total){None=>return None,Some(k)=>k};
        Some(Self{driver,flight,cursor:Cursor{id:0,width:driver.total,rank},dest,held:None,halted:false})
    }
    // A pending code owns its rank decision. Absent capacity can be retried after a real drain.
    pub fn tick<G:Gate>(&mut self,lane:&mut Lane,gate:&G,flip:bool,Ghost(l):Ghost<Local>)->(out:Result)
        requires old(lane).holds(l), old(lane).owner()==old(self).owner(), old(self).offset()<=52,old(self).wire().len()==52,
        ensures final(self).wire()==old(self).wire(), final(self).owner()==old(self).owner(),
            final(self).plan()==old(self).plan(),final(self).destination()==old(self).destination(),
            final(lane).owner()==old(lane).owner(),final(lane).capacity()==old(lane).capacity(),
            gate.state().done() ==> out==Result::Stopped && *final(self)==*old(self),
            old(self).held().is_some() ==> final(self).location()==old(self).location(),
            match out {
                Result::Committed(n)=>{let k=old(self).offset();let group=old(self).wire().subrange(k as int,k+n);
                    &&& !gate.state().done() && !old(self).finished() && 0<n && k+n<=52
                    &&& final(self).offset()==k+n && final(self).held()==None
                    &&& final(lane).holds(change(l,old(lane).owner(),Notice::Commit(old(lane).owner(),group)))
                    &&& old(self).authorized(flip,code(old(self).destination(),n as nat))
                },
                _=>final(self).offset()==old(self).offset() && *final(lane)==*old(lane)
                    && (out==Result::Full ==> final(self).held().is_some() &&
                        old(self).authorized(flip,final(self).held().unwrap()) && !final(self).finished() &&
                        (final(self).held().unwrap()&65535) as nat+backlog(l).len()>old(lane).capacity())
                    && (out==Result::Closed ==> l.shut)
                    && ((out==Result::Unsupported || out==Result::Closed || out==Result::Exhausted) ==> final(self).finished()),
            },
    {
        if gate.done(){return Result::Stopped;}
        let off=self.flight.position();
        if self.halted || off==52{return Result::Finished;}
        let token=match self.held {
            Some(t)=>t,
            None=>{
                if !self.cursor.ready(self.driver.levels.len()){self.halted=true;return Result::Unsupported;}
                match self.cursor.advance(&self.driver.levels,flip).0 {
                    Turn::End(End::Exhausted)=>{self.halted=true;return Result::Exhausted;}
                    Turn::Item(i) if !i.terminal=>i.token,
                    _=>{self.halted=true;return Result::Unsupported;}
                }
            }
        };
        assert(old(self).authorized(flip,token));
        let size=(token&65535) as u16;
        assert((token&65535) as u32 == size as u32) by(bit_vector)
            requires size==(token&65535) as u16;
        let n=size as usize;
        let expected=word(self.dest,size);
        if n==0 || n>52-off || token!=expected {self.halted=true;return Result::Unsupported;}
        assert(expected==code(self.dest,n as nat));
        let b=self.flight.fragment(n);
        assert(b.len()==n);
        let r=self.flight.address();
        let mut scratch:[u8;0]=[];
        match lane.apply(&Input::Commit(r,b),&mut scratch,Ghost(l)).0 {
            Outcome::Accepted=>{self.flight.consume(n);self.held=None;Result::Committed(n)}
            Outcome::NoRoom=>{self.held=Some(token);Result::Full}
            _=>{self.halted=true;Result::Closed}
        }
    }
    pub closed spec fn authorized(&self,flip:bool,t:u32)->bool {
        if self.held.is_some(){self.held==Some(t)} else {
            let c=self.cursor;
            c.id<self.driver.levels.len() && c.rank<c.width &&
                match pick(self.driver.levels@[c.id as int]@,perm(c.width as nat,c.rank as nat,flip)).0 {
                    Some((b,_))=>b.present && !b.terminal && b.token==t,None=>false,
                }
        }
    }
}
// Freeze the model's local key material, public route, table and ticket before receiving the first flight.
pub struct Setup<'a>{table:&'a Driver,static_key:[u8;32],ephemeral:[u8;32],binding:[u8;32],route:Route,dest:u8,draw:u32}
pub enum Start<'a>{Stopped,NoFlight,NoRank,Live(Writer<'a>)}
impl<'a> Setup<'a>{
    pub closed spec fn wire(&self,first:Seq<u8>)->(Seq<u8>,Seq<u8>,Seq<u8>,Seq<u8>) {
        (self.static_key@,self.ephemeral@,self.binding@,first)
    }
    pub closed spec fn admitted(&self)->bool {
        self.table.total>0 && (self.draw as nat)<(0x100000000nat/self.table.total as nat)*self.table.total as nat
    }
    pub closed spec fn context(&self)->(Route,u8,Driver){(self.route,self.dest,*self.table)}
    pub closed spec fn ready(&self)->bool{!self.route.to_service && (self.dest==1 || self.dest==3)}
    pub fn new(table:&'a Driver,s:[u8;32],e:[u8;32],b:[u8;32],r:Route,dest:u8,draw:u32)->(cfg:Self)
        requires !r.to_service,dest==1 || dest==3,
        ensures cfg.ready(),cfg.context()==(r,dest,*table),forall|f:Seq<u8>|#[trigger] cfg.wire(f)==(s@,e@,b@,f),
            cfg.admitted()==(table.total>0 && (draw as nat)<(0x100000000nat/table.total as nat)*table.total as nat),
    { Self{table,static_key:s,ephemeral:e,binding:b,route:r,dest,draw} }
    pub fn receive<P:noise_nk::Primitives,G:Gate>(self,p:&mut P,gate:&G,first:&[u8])->(out:Start<'a>)
        requires self.ready(),
        ensures ({let (s,e,b,f)=self.wire(first@);let generated=generated_flight::make::<P>(s,e,b,f);
            match out{
                Start::Stopped=>gate.state().done(),
                Start::NoFlight=>!gate.state().done() && generated.is_none(),
                Start::NoRank=>!gate.state().done() && generated.is_some() && !self.admitted(),
                Start::Live(w)=>!gate.state().done() && self.admitted() && generated.is_some() &&
                    w.wire()==generated_flight::framed(generated.unwrap()) && w.offset()==0 &&
                    (w.owner(),w.destination(),w.plan())==self.context()
            }}),
    {
        if gate.done(){return Start::Stopped;}
        let made=match generated_flight::generate(p,&self.static_key,&self.ephemeral,&self.binding,first,self.route){
            Some(f)=>f,None=>return Start::NoFlight
        };
        match Writer::enroll(self.table,made,self.dest,self.draw){Some(w)=>Start::Live(w),None=>Start::NoRank}
    }
}
// An actual pending receive can drain exactly the already generated portion.
// Earlier bytes on this connection must have been consumed to the stated offset.
pub fn read<G:Gate>(writer:&Writer,lane:&mut Lane,gate:&mut G,count:usize,out:&mut[u8],
    Ghost(l):Ghost<Local>,Ghost(before):Ghost<Seq<u8>>,Ghost(at):Ghost<nat>)->(published:bool)
    requires old(lane).owner()==writer.owner(), old(lane).holds(l),writer.offset()<=writer.wire().len(),
        l.sent==before+writer.wire().take(writer.offset() as int),l.used==before.len()+at,
        count>0,count<=l.pending,at+count<=writer.offset(),count<=old(out).len(),
    ensures final(gate).rule()==old(gate).rule(),published==!old(gate).state().done(),
        final(lane).owner()==old(lane).owner(),final(lane).capacity()==old(lane).capacity(),
        !published ==> *final(lane)==*old(lane) && final(out)@==old(out)@ && final(gate).state()==old(gate).state(),
        published ==> {let contents=writer.wire().subrange(at as int,at as int+count);
            &&& final(out)@.take(count as int)==contents
            &&& final(gate).state()==stopped_public_observer::step((),old(gate).rule(),old(gate).state(),fragment_driver::event(contents))
            &&& final(lane).holds(change(l,writer.owner(),Notice::Read(writer.owner(),count as nat)))},
{
    if gate.done(){return false;}
    let r=writer.flight.address();
    assert(l.sent.subrange(l.used as int,l.used+count) =~= writer.wire().subrange(at as int,at as int+count));
    let result=lane.apply(&Input::Read(r,count),&mut out[..count],Ghost(l));
    match result.0{
        Outcome::Returned(n)=> {gate.publish(&out[..n]);true}
        _=>{assert(false);false}
    }
}
// The exact classification used by the previously selected first-discrepancy population theorem.
pub proof fn classify(w:&Writer,source:Seq<u8>,at:nat,count:nat,stopped:bool,model_label:Option<stopped_public_observer::Item<u32>>)
    requires at+count<=w.offset()<=w.wire().len(),at+count<=source.len(),0<count<=52,
    ensures ({let a=fragment_driver::event(source.subrange(at as int,at as int+count));
        let g=fragment_driver::event(w.wire().subrange(at as int,at as int+count));
        let outcome=schedule_loss::unit(stopped,Some(a),model_label,Some(g.token));
        outcome==if stopped {None} else if model_label.is_none(){Some(schedule_loss::Cause::MissingReturn)}
        else if model_label!=Some(literal_observation::item(a)){Some(schedule_loss::Cause::Label)}
        else if a.token.bytes!=g.token.bytes {Some(schedule_loss::Cause::Payload)}else{None} }),
{}
// Applies on a pair of reached write-prefixes at the same public route and grouping.
pub proof fn payload_charge(candidate:Seq<u8>,source:Seq<u8>,k:nat,test:spec_fn(Seq<u8>)->bool,w:nat)
    requires k<=candidate.len(),k<=source.len(),
    ensures ({let a=candidate.take(k as int);let b=source.take(k as int);let loss=if a==b{0nat}else{w};
        (if test(a){w}else{0})<=(if test(b){w}else{0})+loss &&
        (if test(b){w}else{0})<=(if test(a){w}else{0})+loss &&
        (loss==0)==(w==0 || a==b) }),
{}
}
}
