pub mod feedback_reader {
use super::*;
use application_prefix::Word;
use bounded::{Lane,Outcome};
use cursor::Input;
use generated_commit::{Writer,Setup,Start,Result as WriteResult};
use literal_decoder::LiteralRule;
use literal_observation::{Full,raw};
use observer::{Local,Notice,Route,change};
use ring_driver::{Gate,Retained};
use stopped_public_observer::{Cut,Item,Rule,Transfer,step};
verus! {

#[derive(Clone,Copy,PartialEq,Eq)]
pub struct Choice {pub flip:bool,pub cap:u8}
pub trait Feedback {
    spec fn choice(&self,h:Word<Full>)->Choice;
    fn decide(&self,h:&[Item<Transfer>])->(v:Choice)
        ensures v==self.choice(raw(h@)),1<=v.cap<=52;
}
// The most recent positive return supplies the discriminator. All other inputs use the default branch.
pub struct LastByte {pub marker:u8,pub yes:u8,pub no:u8}
impl Feedback for LastByte {
    open spec fn choice(&self,h:Word<Full>)->Choice {
        let k=h.len()>0 && h.last().token.bytes.len()>0 && h.last().token.bytes.last()==self.marker;
        let v=if k {self.yes} else {self.no};
        Choice{flip:k,cap:if v==0 {1} else if v>52 {52} else {v}}
    }
    fn decide(&self,h:&[Item<Transfer>])->(v:Choice){
        let flip=if h.len()==0{false}else{
            let prev=&h[h.len()-1].token.bytes;
            proof{assert(raw(h@).last()==Item{token:literal_observation::view(&h@[h.len()-1].token),terminal:h@[h.len()-1].terminal});}
            prev.len()>0 && prev[prev.len()-1]==self.marker
        };
        let n=if flip{self.yes}else{self.no};
        Choice{flip,cap:if n==0{1}else if n>52{52}else{n}}
    }
}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum Reply {Stopped,Finished,Pending,Eof,Data(usize)}
pub open spec fn demand(at:nat)->nat{if at<4 {(4-at) as nat}else{(52-at) as nat}}
pub open spec fn min(a:nat,b:nat)->nat{if a<b{a}else{b}}
pub open spec fn predicted(done:bool,end:bool,at:nat,upto:nat,shut:bool,cap:nat)->Reply {
    if done{Reply::Stopped}else if end || at==52{Reply::Finished}
    else if at==upto{if shut{Reply::Eof}else{Reply::Pending}}
    else{Reply::Data(min(min(demand(at),cap),(upto-at) as nat) as usize)}
}
pub open spec fn visible(reply:Reply,wire:Seq<u8>,at:nat)->Option<Item<Full>>{
    match reply{Reply::Eof=>Some(fragment_driver::event(Seq::empty())),
        Reply::Data(n)=>Some(fragment_driver::event(wire.subrange(at as int,at+n))),_=>None}
}
pub open spec fn view(r:Rule<(),Full>,base:Cut<Full>,e:Option<Item<Full>>)->Cut<Full>{
    match e {Some(x)=>step((),r,base,x),None=>base}
}
pub struct Session<'a>{
    writer:Writer<'a>,lane:Lane,owner:Route,upto:usize,at:usize,pending:usize,shut:bool,end:bool,
}
pub enum Open<'a>{Stopped,NoFlight,NoRank,Ready(Session<'a>)}
impl<'a> Session<'a>{
    pub closed spec fn wire(&self)->Seq<u8>{self.writer.wire()}
    pub closed spec fn addr(&self)->Route{self.owner}
    pub closed spec fn committed(&self)->nat{self.upto as nat}
    pub closed spec fn offset(&self)->nat{self.at as nat}
    pub closed spec fn issued(&self)->nat{self.pending as nat}
    pub closed spec fn closed(&self)->bool{self.shut}
    pub closed spec fn ended(&self)->bool{self.end}
    pub closed spec fn cursor(&self)->(usize,u32,u32){self.writer.location()}
    pub closed spec fn local(&self)->Local{
        Local{sent:self.wire().take(self.upto as int),used:self.at as nat,pending:self.pending as nat,
            shut:self.shut,end:self.end}
    }
    pub closed spec fn valid(&self)->bool{
        &&& self.wire().len()==52 && self.at<=self.upto<=52 && self.upto==self.writer.offset()
        &&& self.lane.holds(self.local()) && self.lane.owner()==self.owner && self.writer.owner()==self.owner
        &&& self.pending==0 || (self.at<52 && self.pending==demand(self.at as nat))
        &&& self.end ==> self.shut && self.pending==0 && self.at==self.upto
    }
    pub open spec fn model_next(&self,done:bool,cap:nat)->Reply {
        predicted(done,self.ended(),self.offset(),self.committed(),self.closed(),cap)
    }
    pub fn begin<P:noise_nk::Primitives,R:LiteralRule>(cfg:Setup<'a>,p:&mut P,g:&Retained<R>,first:&[u8],
        owner:Route,store:Vec<u8>)->(result:Open<'a>)
        requires store.len()>0,cfg.ready(),owner==cfg.context().0,cfg.admitted()==(cfg.context().2.total>0),
            cfg.admitted() ==> online_entropy::rank(common_driver::WORDS as nat,cfg.context().2.total as nat,
                cfg.ticket() as nat)==Some(cfg.ticket() as nat),
        ensures ({let (s,e,b,f)=cfg.wire(first@);let made=generated_flight::make::<P>(s,e,b,f);match result{
            Open::Stopped=>g.state().done(),Open::NoFlight=>!g.state().done() && made.is_none(),
            Open::NoRank=>!g.state().done()&&made.is_some()&&!cfg.admitted(),
            Open::Ready(x)=>!g.state().done() && cfg.admitted() && made.is_some() && x.valid() && x.addr()==owner &&
                x.wire()==generated_flight::framed(made.unwrap()) && x.offset()==0 && x.committed()==0 &&
                !x.closed() && !x.ended() && x.issued()==0 && x.cursor()==(0usize,cfg.context().2.total,cfg.ticket())}}),
    {
        let writer=match enrollment::receive(cfg,p,g,first){
            Start::Stopped=>return Open::Stopped,Start::NoFlight=>return Open::NoFlight,
            Start::NoRank=>return Open::NoRank,Start::Live(w)=>w,
        };
        proof{writer.frame_width();}
        let session=Self{writer,lane:Lane::new(owner,store),owner,upto:0,at:0,pending:0,shut:false,end:false};
        assert(session.wire().take(0) =~= Seq::<u8>::empty());
        assert(session.local()==observer::empty());
        assert(session.valid());
        Open::Ready(session)
    }

    // Hidden enqueues never publish to the normalized read observer.
    pub fn write<F:Feedback,R:LiteralRule>(&mut self,g:&Retained<R>,policy:&F)->(o:WriteResult)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).wire()==old(self).wire(),final(self).addr()==old(self).addr(),
            final(self).offset()==old(self).offset(),final(self).issued()==old(self).issued(),
            final(self).closed()==old(self).closed(),final(self).ended()==old(self).ended(),
            g.state().done() ==> o==WriteResult::Stopped && *final(self)==*old(self),
            match o{WriteResult::Committed(n)=>final(self).committed()==old(self).committed()+n && n>0 &&
                old(self).permitted(policy.choice(g.state().seen).flip,n),
                _=>final(self).committed()==old(self).committed()},
    {
        if g.done(){return WriteResult::Stopped;}
        let choice=policy.decide(g.items());let ghost l=self.local();
        let o=self.writer.tick(&mut self.lane,g,choice.flip,Ghost(l));
        if let WriteResult::Committed(n)=o{
            self.upto+=n;
            assert(self.wire().take(self.upto as int) =~= l.sent+
                self.wire().subrange(old(self).upto as int,self.upto as int));
        }
        assert(self.lane.holds(self.local()));
        assert(self.valid());
        o
    }
    pub closed spec fn permitted(&self,flip:bool,n:usize)->bool{
        self.writer.authorized(flip,generated_commit::code(self.writer.destination(),n as nat))
    }
    // The caller supplies an admitted peer half-close on this connection. The public EOF can occur later.
    pub fn peer_close<R:LiteralRule>(&mut self,g:&Retained<R>)->(applied:bool)
        requires old(self).valid(),
        ensures final(self).valid(),applied==(!g.state().done() && !old(self).closed()),
            !applied==>(*final(self)==*old(self)),final(self).closed()==(old(self).closed()||applied),
            final(self).wire()==old(self).wire(),final(self).addr()==old(self).addr(),
            final(self).offset()==old(self).offset(),final(self).committed()==old(self).committed(),
            final(self).issued()==old(self).issued(),final(self).ended()==old(self).ended(),
    {
        if g.done() || self.shut{return false;}
        let ghost l=self.local();
        let (o,_)=self.lane.apply(&Input::Shut(self.owner),&mut [],Ghost(l));assert(o is Accepted);
        self.shut=true;true
    }
    pub fn request(&self)->(n:usize)
        requires self.valid(), ensures n==demand(self.offset()),n==fragment_driver::want(self.offset() as int),
    {if self.at<4{4-self.at}else{52-self.at}}
    pub fn next<F:Feedback,R:LiteralRule>(&mut self,g:&mut Retained<R>,policy:&F,scratch:&mut [u8;52])->(o:Reply)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).addr()==old(self).addr(),final(self).wire()==old(self).wire(),
            final(self).committed()==old(self).committed(),final(self).closed()==old(self).closed(),
            final(self).cursor()==old(self).cursor(),final(g).rule()==old(g).rule(),
            o==old(self).model_next(old(g).state().done(),policy.choice(old(g).state().seen).cap as nat),
            final(g).state()==view(old(g).rule(),old(g).state(),visible(o,old(self).wire(),old(self).offset())),
            match o{
                Reply::Data(n)=>0<n<=52 && old(self).offset()+n<=old(self).wire().len() && n<=demand(old(self).offset()) && final(self).offset()==old(self).offset()+n
                    && final(self).issued()==0 && !final(self).ended() &&
                    final(scratch)@.take(n as int)==old(self).wire().subrange(old(self).offset() as int,old(self).offset()+n),
                Reply::Eof=>final(self).ended() && final(self).issued()==0 && final(self).offset()==old(self).offset()
                    && final(scratch)@==old(scratch)@,
                Reply::Pending=>final(self).issued()==demand(old(self).offset()) && !final(self).ended()
                    && final(self).offset()==old(self).offset() && final(scratch)@==old(scratch)@,
                _=>*final(self)==*old(self) && final(scratch)@==old(scratch)@
            },
    {
        if g.done(){return Reply::Stopped;}
        if self.end || self.at==52{return Reply::Finished;}
        let choice=policy.decide(g.items());
        let need=self.request();
        if self.pending==0{
            let ghost l=self.local();
            let (o,_)=self.lane.apply(&Input::Issue(self.owner,need),&mut [],Ghost(l));assert(o is Accepted);
            self.pending=need;
        }
        if self.upto==self.at{
            if !self.shut{return Reply::Pending;}
            let ghost l=self.local();assert(bounded::backlog(l) =~= Seq::<u8>::empty());
            let (o,_)=self.lane.apply(&Input::Eof(self.owner),&mut [],Ghost(l));assert(o is Accepted);
            self.end=true;self.pending=0;let empty:&[u8]=&[];assert(empty@ =~= Seq::<u8>::empty());g.publish(empty);
            return Reply::Eof;
        }
        let q=if need<choice.cap as usize{need}else{choice.cap as usize};
        let avail=self.upto-self.at;let n=if avail<q{avail}else{q};
        let ghost l=self.local();let ghost at=self.at as nat;
        proof{assert(Seq::<u8>::empty()+self.wire().take(self.upto as int) =~= l.sent);}
        let ok=generated_commit::read(&self.writer,&mut self.lane,g,n,&mut scratch[..],
            Ghost(l),Ghost(Seq::<u8>::empty()),Ghost(at));assert(ok);
        self.at+=n;self.pending=0;Reply::Data(n)
    }
}
}
}
