use vstd::prelude::*;
use crate::{bridge::{Local,Live}, composition::{Handler,Transport},effects::Hash,issued_experiment as ex,
    noise_nk::Primitives,nitro_client::Initiator,private_peer::PrivateWait};
use crate::{header::{self,Header,Monitor,WriteResult},header_source as src,
    effects::Io,stream::{Checked,Raw,Step}};

verus! {
pub type Bytes=Seq<u8>;
pub enum Action {Stop, Pending, Returned(Step)}
pub enum End {Stop, Pending(nat), Exhausted, Complete, Failed}
// A fixed random tape makes this public feedback strategy deterministic.
// Its arguments are the already returned transfers and the next demand.
pub type Rule=spec_fn(Seq<src::Call>,nat)->Action;

pub open spec fn live(r:Step)->bool {
    match r {Step::Interrupted=>true,Step::Progress(n)=>n>0,Step::Failed=>false}
}
pub open spec fn cursor(base:nat,log:Seq<src::Call>)->nat {
    if log.len()==0 {base} else {log.last().at+log.last().accepted.len()}
}
pub open spec fn issued(h:Header,s:Step)->src::Call {
    let k=h.done() as int;
    src::Call{at:h.base().len()+h.done() as nat,demand:(4-k) as nat,result:s,
              accepted:h.wire().subrange(k,k+src::amount(s))}
}
/// The erased program invokes the same single Raw as the production stream and
/// returns an affine continuation only for progress or interruption.
pub fn one<S:Raw,M:Monitor>(h:Header,io:&mut Checked<S>,m:&mut M)
    ->(r:(WriteResult,Step,Ghost<src::Call>))
    requires h.cursor(old(io).observed()),h.done()<4,
    ensures ({
        let c=r.2@;
        &&& c==issued(h,r.1) && src::writes(h.wire(),h.base().len(),c)
        &&& c.at==old(io).observed().len() && final(io).observed()==old(io).observed()+c.accepted
        &&& final(m).events()==old(m).events().push(header::TransferEvent::Issue(h.owner(),c.demand as usize))
                  .push(header::TransferEvent::Return(h.owner(),c.result))
        &&& match r.0 {
            WriteResult::Failed=>!live(c.result),
            WriteResult::Continue(next)=>live(c.result) && next.cursor(final(io).observed())
                && header::same_header(h,next) && next.done()==h.done()+c.accepted.len() && next.done()<4,
            WriteResult::Complete(next)=>next.cursor(final(io).observed()) && header::same_header(h,next)
                && next.done()==4 && h.done()+c.accepted.len()==4,
        }
    }),
{
    let ghost old=h;
    let (next,step)=header::write_return(h,io,m);
    proof {
        assert(src::amount(step)==header::count(step));
        let c=issued(old,step);
        assert(old.wire().len()==4);
        assert(old.wire().take(old.done() as int)+c.accepted =~= old.wire().take((old.done()+c.accepted.len()) as int));
    }
    (next,step,Ghost(issued(old,step)))
}

/// This is the original retry body specialized only to record its Raw returns.
/// The strengthened interior-return invariant is checked on every loop branch.
pub fn original<S:Raw>(raw:S,word:&[u8;4])->(r:(bool,src::Writer<S>))
    ensures legal(word@,raw.observed().len(),r.1.log()),r.1.valid(),r.1.initial()==raw.observed().len(),
        src::piece(word@,r.1.initial(),r.1.log(),0),
        forall|i:int| 0<=i<r.1.log().len()-1 ==> #[trigger] live(r.1.log()[i].result),
        r.0 ==> r.1.observed()==raw.observed()+word@,
        !r.0 ==> r.1.log().len()>0 && !live(r.1.log().last().result),
{
    let mut w=src::Writer::new(raw);
    let ok=src::retry(&mut w,word);
    (ok,w)
}

pub open spec fn legal(word:Bytes,base:nat,log:Seq<src::Call>)->bool {
    &&& word.len()==4
    &&& src::linked(log,base,cursor(base,log))
    &&& src::piece(word,base,log,0)
    &&& forall|i:int| 0<=i<log.len()-1 ==> #[trigger] live(log[i].result)
}
/// Only start and a successful raw transition can construct this ticket.
pub struct Active { h:Header, history:Ghost<Seq<src::Call>> }
pub enum Round { Again(Active), Done(Active), Failed }
impl Active {
    pub closed spec fn head(&self)->Header {self.h}
    pub closed spec fn log(&self)->Seq<src::Call> {self.history@}
    pub open spec fn valid(&self,bytes:Bytes)->bool {
        let h=self.head(); let l=self.log(); let base=h.base().len();
        &&& h.cursor(bytes) && legal(h.wire(),base,l)
        &&& cursor(base,l)==bytes.len()
        &&& l.len()>0 ==> live(l.last().result)
    }
}
fn start<I:Io>(h:Header,io:&I)->(a:Active)
    requires h.done()==0,h.cursor(io.observed()),
    ensures a.valid(io.observed()),a.head()==h,a.log().len()==0,
{Active{h,history:Ghost(Seq::empty())}}

fn tick<S:Raw,M:Monitor>(a:Active,io:&mut Checked<S>,m:&mut M)
    ->(r:(Round,Step,Ghost<Seq<src::Call>>))
    requires a.valid(old(io).observed()),a.head().done()<4,
    ensures ({
        let h=a.head();let c=issued(h,r.1);let list=a.log().push(c);
        &&& r.2@==list && legal(h.wire(),h.base().len(),list)
        &&& final(m).events()==old(m).events().push(header::TransferEvent::Issue(h.owner(),c.demand as usize))
                        .push(header::TransferEvent::Return(h.owner(),r.1))
        &&& final(io).observed()==old(io).observed()+c.accepted
        &&& match r.0 {
            Round::Failed=>!live(r.1),
            Round::Again(n)=>n.log()==list && n.valid(final(io).observed()) &&
                header::same_header(h,n.head()) && n.head().done()==h.done()+c.accepted.len() && n.head().done()<4,
            Round::Done(n)=>n.log()==list && n.valid(final(io).observed()) &&
                header::same_header(h,n.head()) && n.head().done()==4,
        }
    }),
{
    let ghost h=a.head();let ghost history=a.log();let base=Ghost(h.base().len());
    let (next,step,call)=one(a.h,io,m);
    let ghost list=history.push(call@);
    proof{
        assert forall|j:int| 0<=j<list.len() implies #[trigger] list[j].at==
            (if j==0 {base@} else {list[j-1].at+list[j-1].accepted.len()}) by {
            if j<history.len(){assert(list[j]==history[j]);}
            else if j>0{assert(list[j-1]==history.last());}
        }
        assert forall|j:int| 0<=j<list.len() implies src::writes(h.wire(),base@,#[trigger] list[j]) by {
            if j<history.len(){assert(list[j]==history[j]);}
        }
        assert forall|j:int| 0<=j<list.len()-1 implies #[trigger] live(list[j].result) by {
            assert(list[j]==history[j]);if j==history.len()-1 {assert(history[j]==history.last());}
        }
    }
    let r=match next {
        WriteResult::Failed=>Round::Failed,
        WriteResult::Continue(h)=>Round::Again(Active{h,history:Ghost(list)}),
        WriteResult::Complete(h)=>Round::Done(Active{h,history:Ghost(list)}),
    };
    (r,step,Ghost(list))
}
fn freeze<I:Io>(a:Active,io:&I)->(d:crate::issued_experiment::Dated)
    requires a.valid(io.observed()),
    ensures d.valid(),d.header()==a.head(),d.word()==io.observed(),d.k()==a.head().done(),
{crate::issued_experiment::returned_checkpoint(a.h,io)}

/// The executable entry point owns its stream and its monitor for the entire
/// header. A public caller cannot swap either between two identical prefixes.
pub struct Session<S:Raw,M:Monitor> { active:Active, io:Checked<S>, monitor:M }
pub enum SessionRound<S:Raw,M:Monitor> { Again(Session<S,M>), Done(Session<S,M>), Failed(Checked<S>,M) }
impl<S:Raw,M:Monitor> Session<S,M> {
    pub closed spec fn ticket(&self)->Active {self.active}
    pub closed spec fn writer(&self)->Checked<S> {self.io}
    pub closed spec fn recorder(&self)->M {self.monitor}
    pub closed spec fn observed(&self)->Bytes {self.io.observed()}
    pub closed spec fn events(&self)->Seq<header::TransferEvent>{self.monitor.events()}
    pub open spec fn valid(&self)->bool {self.ticket().valid(self.observed())}
    pub fn open(h:Header,io:Checked<S>,monitor:M)->(s:Self)
        requires h.done()==0,h.cursor(io.observed()),
        ensures s.valid(),s.ticket().head()==h,s.ticket().log().len()==0,
            s.observed()==io.observed(),s.events()==monitor.events(),s.writer()==io,s.recorder()==monitor,
    {
        let active=start(h,&io);
        Session{active,io,monitor}
    }
    pub fn advance(mut self)->(r:(SessionRound<S,M>,Step,Ghost<Seq<src::Call>>))
        requires self.valid(),self.ticket().head().done()<4,
        ensures ({
            let h=self.ticket().head();let c=issued(h,r.1);
            let list=self.ticket().log().push(c);
            &&& r.2@==list && legal(h.wire(),h.base().len(),list)
            &&& match r.0 {
                SessionRound::Failed(io,monitor)=>!live(r.1) && io.observed()==self.observed()
                    && monitor.events()==self.events().push(header::TransferEvent::Issue(h.owner(),c.demand as usize))
                           .push(header::TransferEvent::Return(h.owner(),r.1)),
                SessionRound::Again(n)|SessionRound::Done(n)=>
                    n.valid() && n.ticket().log()==list && header::same_header(h,n.ticket().head())
                    && n.ticket().head().done()==h.done()+c.accepted.len()
                    && n.observed()==self.observed()+c.accepted
                    && n.events()==self.events().push(header::TransferEvent::Issue(h.owner(),c.demand as usize))
                           .push(header::TransferEvent::Return(h.owner(),r.1))
                    && ((r.0 is Done) <==> n.ticket().head().done()==4)
            }
        }),
    {
        let (r,step,list)=tick(self.active,&mut self.io,&mut self.monitor);
        let out=match r {
            Round::Failed=>SessionRound::Failed(self.io,self.monitor),
            Round::Again(active)=>SessionRound::Again(Session{active,io:self.io,monitor:self.monitor}),
            Round::Done(active)=>SessionRound::Done(Session{active,io:self.io,monitor:self.monitor}),
        };
        (out,step,list)
    }
    pub fn checkpoint(self)->(r:(crate::issued_experiment::Dated,Checked<S>,M))
        requires self.valid(),
        ensures r.0.valid(),r.0.header()==self.ticket().head(),r.0.word()==self.observed(),r.1.observed()==self.observed(),
            r.0.k()==self.ticket().head().done(),r.2.events()==self.events(),r.1==self.writer(),r.2==self.recorder(),
    {
        let checkpoint=freeze(self.active,&self.io);
        (checkpoint,self.io,self.monitor)
    }
    /// Retire the actual cursor into the original issued exchange. The caller
    /// cannot substitute a writer at the handoff.
    pub fn resume<P:Primitives,N:Initiator,H:Handler,D:Hash,I:Io>(self,stop:bool,live:Local<Live<P,N>,I,H>,
        wait:PrivateWait<P>,packet:alloc::vec::Vec<u8>)->(r:(ex::End<P,N,H>,Checked<S>,M))
        requires self.valid(),wait.valid(),packet@==wait.cipher(),self.ticket().head().packet()==wait.cipher(),
            live.state().tied(live.owner()),live.handler().ready(),
        ensures (r.0 is Stopped)==stop,stop ==> r.1.observed()==self.observed(),r.2.events()==self.events(),r.2==self.recorder(),
            r.0 matches ex::End::Complete(v) ==> ({
                let published=v.audit@;
                &&& published.owner()==self.ticket().head().owner()
                &&& published.base()==self.ticket().head().base() && published.authentic()
                &&& self.observed().is_prefix_of(r.1.observed())
                &&& published.call().request==wait.cipher() && published.call().before==live.handler()
                &&& published.call().after.calls().len()==live.handler().calls().len()+1
                &&& crate::issued_joint::peers(wait,published) ==> crate::issued_joint::private_result(wait,published,v.private)
            }),
    {
        let (cut,mut io,monitor)=self.checkpoint();
        let result=ex::resume::<P,N,H,D,I,Checked<S>>(cut,stop,live,wait,packet,&mut io);
        (result,io,monitor)
    }

}
pub enum Opened<S:Raw,M:Monitor>{Wait(crate::private_peer::SealReady,Checked<S>,M),Ready(Session<S,M>)}
/// Only the owner's retired edge and prior seal ticket enter the public
/// constructor. The private body length below occurs only in its specification.
pub fn from_edge<S:Raw,M:Monitor>(ready:crate::private_peer::SealReady,e:&header::Edge,io:Checked<S>,monitor:M)
    ->(r:Opened<S,M>)
    ensures r matches Opened::Wait(g,w,m) ==> g==ready && w.observed()==io.observed() && m.events()==monitor.events(),
        r matches Opened::Ready(s) ==> s.valid() && s.ticket().head().owner()==ready.owner()
            && s.ticket().head().packet()==ready.packet() && s.ticket().head().done()==0
            && s.ticket().log().len()==0 && s.observed()==io.observed() && s.events()==monitor.events(),
        forall|prompt:int| e.owner==ready.owner() && #[trigger] header::identifies(*e,prompt)
            ==> r is Ready && r->Ready_0.ticket().head().size()==prompt+33
                && (ready.packet().len()==prompt+33 ==> r->Ready_0.ticket().head().wire()
                    ==crate::offer::word_bytes(ready.packet().len() as u32)),
{
    match header::begin(ready,e,&io) {
        header::Began::Wait(g)=>Opened::Wait(g,io,monitor),
        header::Began::Started(h)=>{
            let s=Session::open(h,io,monitor);
            assert forall|prompt:int| e.owner==ready.owner() && #[trigger] header::identifies(*e,prompt)
                implies s.ticket().head().size()==prompt+33
                && (ready.packet().len()==prompt+33 ==> s.ticket().head().wire()==crate::offer::word_bytes(ready.packet().len() as u32)) by {
                assert(h.size()==prompt+33);
            }
            Opened::Ready(s)
        }
    }
}

pub open spec fn follows(base:nat,log:Seq<src::Call>,rule:Rule)->bool {
    forall|i:int| 0<=i<log.len() ==>
        rule(log.take(i),#[trigger] log[i].demand)==Action::Returned(log[i].result)
}
pub open spec fn finish(base:nat,log:Seq<src::Call>,rule:Rule,budget:nat)->Option<End>{
    if log.len()>0 && !live(log.last().result) {Some(End::Failed)}
    else if cursor(base,log)==base+4 {Some(End::Complete)}
    else if log.len()==budget {Some(End::Exhausted)}
    else {
        let n=(base+4-cursor(base,log)) as nat;
        match rule(log,n) {Action::Pending=>Some(End::Pending(n)),Action::Stop=>Some(End::Stop),_=>None}
    }
}
/// Comparison for the complete returned log and the still-pending demand.
/// The public rule sees no future transfer count or bytes of the issued suffix.
proof fn lookup(word:Bytes,base:nat,log:Seq<src::Call>,rule:Rule,i:int)
    requires legal(word,base,log),follows(base,log,rule),0<=i<log.len(),
    ensures ({
        let c=log[i];
        &&& c.at==cursor(base,log.take(i))
        &&& src::writes(word,base,c)
        &&& rule(log.take(i),c.demand)==Action::Returned(c.result)
        &&& log.take(i+1)==log.take(i).push(c)
    })
{
    if i>0 {assert(log.take(i).last()==log[i-1]);}
    assert(log.take(i+1) =~= log.take(i).push(log[i]));
}
proof fn unique(word:Bytes,base:nat,a:src::Call,b:src::Call)
    requires src::writes(word,base,a),src::writes(word,base,b),a.at==b.at,a.result==b.result,
    ensures a==b,
{}
pub proof fn equal_prefix(word:Bytes,base:nat,a:Seq<src::Call>,b:Seq<src::Call>,rule:Rule,k:nat)
    requires legal(word,base,a),legal(word,base,b),follows(base,a,rule),follows(base,b,rule),
        k<=a.len(),k<=b.len(),
    ensures a.take(k as int)==b.take(k as int),
    decreases k,
{
    if k>0 {
        let i=k as int-1;equal_prefix(word,base,a,b,rule,i as nat);
        let x=a[i];let y=b[i];
        lookup(word,base,a,rule,i);lookup(word,base,b,rule,i);
        assert(x.at==y.at);
        assert(src::writes(word,base,x));assert(src::writes(word,base,y));
        assert(x.demand==y.demand);
        assert(x.result==y.result);
        unique(word,base,x,y);
    }
}
pub proof fn cannot_extend(word:Bytes,base:nat,a:Seq<src::Call>,b:Seq<src::Call>,rule:Rule,budget:nat)
    requires legal(word,base,a),legal(word,base,b),follows(base,b,rule),
        a.len()<b.len()<=budget,a==b.take(a.len() as int),
    ensures finish(base,a,rule,budget).is_none(),
{
    let i=a.len() as int;
    let next=b[i];
    if i>0 {assert(a.last()==b[i-1]);}
    assert(next.at==cursor(base,a));
    assert(src::writes(word,base,next));
    assert(rule(a,next.demand)==Action::Returned(next.result));
}
pub proof fn complete_view(word:Bytes,base:nat,a:Seq<src::Call>,b:Seq<src::Call>,rule:Rule,budget:nat)
    requires legal(word,base,a),legal(word,base,b),follows(base,a,rule),follows(base,b,rule),
        a.len()<=budget,b.len()<=budget, finish(base,a,rule,budget).is_some(),finish(base,b,rule,budget).is_some(),
    ensures a==b,finish(base,a,rule,budget)==finish(base,b,rule,budget),
{
    if a.len()<b.len(){
        equal_prefix(word,base,a,b,rule,a.len());assert(a.take(a.len() as int) =~= a);
        cannot_extend(word,base,a,b,rule,budget);
    }else if b.len()<a.len(){
        equal_prefix(word,base,a,b,rule,b.len());assert(b.take(b.len() as int) =~= b);
        cannot_extend(word,base,b,a,rule,budget);
    }else{
        equal_prefix(word,base,a,b,rule,a.len());
        assert(a.take(a.len() as int) =~= a);assert(b.take(b.len() as int) =~= b);
    }
}
/// A cut in the original returned-call log also satisfies the step law.
/// A blocked original call has only its observed issue and the prior returns.
pub proof fn prefix_law(word:Bytes,base:nat,log:Seq<src::Call>,n:nat)
    requires legal(word,base,log),n<=log.len(),
    ensures legal(word,base,log.take(n as int)),
{
    let cut=log.take(n as int);
    assert forall|j:int| 0<=j<cut.len() implies #[trigger] cut[j].at==
        (if j==0 {base} else {cut[j-1].at+cut[j-1].accepted.len()}) by {
        assert(cut[j]==log[j]);if j>0 {assert(cut[j-1]==log[j-1]);}
    }
    assert forall|j:int| 0<=j<cut.len() implies src::writes(word,base,#[trigger] cut[j]) by {
        assert(cut[j]==log[j]);
    }
    assert forall|j:int| 0<=j<cut.len()-1 implies #[trigger] live(cut[j].result) by {
        assert(cut[j]==log[j]);
    }
}
pub proof fn compare_returned_checkpoint<S:Raw>(source:src::Writer<S>,a:Active,bytes:Bytes,n:nat,rule:Rule,budget:nat)
    requires a.valid(bytes),source.initial()==a.head().base().len(),
        legal(a.head().wire(),source.initial(),source.log()),n<=source.log().len(),
        follows(source.initial(),source.log().take(n as int),rule),follows(source.initial(),a.log(),rule),
        n<=budget,a.log().len()<=budget,
        finish(source.initial(),source.log().take(n as int),rule,budget).is_some(),
        finish(source.initial(),a.log(),rule,budget).is_some(),
    ensures source.log().take(n as int)==a.log(),
        cursor(source.initial(),source.log().take(n as int))==bytes.len(),
        finish(source.initial(),source.log().take(n as int),rule,budget)==finish(source.initial(),a.log(),rule,budget),
{
    let word=a.head().wire();let base=source.initial();
    prefix_law(word,base,source.log(),n);
    complete_view(word,base,source.log().take(n as int),a.log(),rule,budget);
}

}
