use vstd::prelude::*;
use crate::*;
use crate::monitor::{Monitor,ObserverState,Public};
use crate::application_frame::Phase;

verus! {

#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Cipher { Encrypt, Decrypt }
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub struct Tag { pub slot:usize, pub cipher:Cipher }
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Edge { Issue(Tag), Return(Tag) }

fn same_tag(a:Tag,b:Tag)->(yes:bool) ensures yes==(a==b) {
    a.slot==b.slot && match (a.cipher,b.cipher) {
        (Cipher::Encrypt,Cipher::Encrypt) | (Cipher::Decrypt,Cipher::Decrypt)=>true,
        _=>false,
    }
}

pub open spec fn emission(slot:Option<usize>,mark:u8)->Option<Edge> {
    if let Some(i)=slot {
        match mark {
            2 => Some(Edge::Issue(Tag{slot:i,cipher:Cipher::Encrypt})),
            3 => Some(Edge::Return(Tag{slot:i,cipher:Cipher::Encrypt})),
            7 => Some(Edge::Issue(Tag{slot:i,cipher:Cipher::Decrypt})),
            8 => Some(Edge::Return(Tag{slot:i,cipher:Cipher::Decrypt})),
            _ => None,
        }
    } else {None}
}

fn emitted(slot:Option<usize>,mark:u8)->(out:Option<Edge>)
    ensures out==emission(slot,mark),
{
    let i=slot?;
    match mark {
        2 => Some(Edge::Issue(Tag{slot:i,cipher:Cipher::Encrypt})),
        3 => Some(Edge::Return(Tag{slot:i,cipher:Cipher::Encrypt})),
        7 => Some(Edge::Issue(Tag{slot:i,cipher:Cipher::Decrypt})),
        8 => Some(Edge::Return(Tag{slot:i,cipher:Cipher::Decrypt})),
        _ => None,
    }
}

pub open spec fn add(s:Seq<Edge>,e:Option<Edge>)->Seq<Edge> {
    match e {None=>s,Some(x)=>s.push(x)}
}

pub open spec fn decoded(word:Seq<Public>)->Option<(ObserverState,Seq<Edge>)> decreases word.len() {
    if word.len()==0 {Some((crate::projection::initial(),Seq::empty()))}
    else {
        match decoded(word.drop_last()) {
            None=>None,Some((v,s))=>match crate::monitor::response(v,word.last()) {
                None=>None,Some((w,m))=>Some((w,add(s,emission(v.current,m)))),
            }
        }
    }
}

pub open spec fn kind(op:Scheduled)->Option<Tag> {
    match op {
        Scheduled::Application(Side::Client,slot,Event::SendRecord(_, _))=>Some(Tag{slot,cipher:Cipher::Encrypt}),
        Scheduled::Application(Side::Client,slot,Event::Dispatch)=>Some(Tag{slot,cipher:Cipher::Decrypt}),
        _=>None,
    }
}

pub open spec fn positive<R>(v:Answer<R>)->bool {
    v matches Some(PublicStep::Application(Outcome::Applied(true)))
}

// The board word is decoded independently. Direction on a return comes from its own
// earlier released handle. Board outputs themselves contain no cipher-direction flag.
pub open spec fn board_word<R>(s:Seq<Surface<R>>)->Option<(Seq<Tag>,Seq<Edge>)> decreases s.len() {
    if s.len()==0 {Some((Seq::empty(),Seq::empty()))} else {
        match board_word(s.drop_last()) {
            None=>None,Some((tags,edges))=>match s.last() {
                Surface::Released(id,who,op)=>match kind(op) {
                    Some(t) if id==tags.len() && who==Owner::Client(t.slot)=>
                        Some((tags.push(t),edges.push(Edge::Issue(t)))),
                    _=>None,
                },
                Surface::Replied(id,who,answer)=>
                    if id<tags.len() && who==Owner::Client(tags[id as int].slot) && positive(answer) {
                        Some((tags,edges.push(Edge::Return(tags[id as int]))))
                    } else {None},
            }
        }
    }
}

proof fn board_release<R>(s:Seq<Surface<R>>,tags:Seq<Tag>,edges:Seq<Edge>,id:usize,op:Scheduled,t:Tag)
    requires board_word(s)==Some((tags,edges)),id==tags.len(),kind(op)==Some(t),owner(op)==Owner::Client(t.slot),
    ensures board_word(s.push(Surface::Released(id,owner(op),op)))==Some((tags.push(t),edges.push(Edge::Issue(t)))),
{
    let next=s.push(Surface::Released(id,owner(op),op));
    assert(next.drop_last() =~= s);
}

proof fn board_return<R>(s:Seq<Surface<R>>,tags:Seq<Tag>,edges:Seq<Edge>,id:usize,v:Answer<R>,t:Tag)
    requires board_word(s)==Some((tags,edges)),id<tags.len(),tags[id as int]==t,positive(v),
    ensures board_word(s.push(Surface::Replied(id,Owner::Client(t.slot),v)))==Some((tags,edges.push(Edge::Return(t)))),
{
    let next=s.push(Surface::Replied(id,Owner::Client(t.slot),v));
    assert(next.drop_last() =~= s);
}

pub proof fn prefix(word:Seq<Public>,i:int)
    requires 0<=i<=word.len(),decoded(word).is_some(),
    ensures decoded(word.take(i)).is_some(),
        decoded(word.take(i)).unwrap().1.is_prefix_of(decoded(word).unwrap().1),
    decreases word.len(),
{
    if i==word.len() {assert(word.take(i) =~= word);} else {
        prefix(word.drop_last(),i);
        assert(word.drop_last().take(i) =~= word.take(i));
        let part=decoded(word.take(i)).unwrap().1;
        let before=decoded(word.drop_last()).unwrap().1;
        assert(part==before.take(part.len() as int));
        assert(part =~= decoded(word).unwrap().1.take(part.len() as int));
    }
}

pub struct Queue<'a,R> {
    board:Board<'a,R>, tags:Vec<Tag>, ready:Vec<bool>, cert:Ghost<Seq<int>>,
    monitor:Monitor, word:Ghost<Seq<Public>>,
}

pub open spec fn direction(t:Tag)->Input {
    match t.cipher {Cipher::Encrypt=>Input::InitiatorSend,Cipher::Decrypt=>Input::InitiatorReceive}
}
pub open spec fn successor(t:Tag,p:Position)->bool {
    match t.cipher {
        Cipher::Encrypt=>p==Position::Application(Stage::Writing(Phase::Request)),
        Cipher::Decrypt=>p==Position::Application(Stage::ReceiptDecision),
    }
}

pub open spec fn charged<R>(r:Run<R>,i:usize,t:Tag)->bool {
    &&& r.id==i && faithful(r)
    &&& r.returned_after!=r.returned_before
    &&& r.returned_after.last().call.channel==direction(t)
    &&& r.returned_after.last().class==pending::Class::Application(true)
    &&& r.returned_after.last().call.session==t.slot
    &&& positive(r.answer)
}

pub open spec fn classified(before:Seq<pending::Return>,after:Seq<pending::Return>,apps:Seq<(Call,In,Out)>)->bool {
    before!=after ==> (apps.len()>0 && after.len()>0 && after.last().call==apps.last().0
        && after.last().class==pending::Class::Application(!(apps.last().2 is Silent)))
}

// Export the actual addressed post-state in precisely the two reached application methods.
pub open spec fn application_step<G:TrafficOracle,P:PublicProjection,H:Digest>(
    a:&Scheduler<G,P,H>,b:&Scheduler<G,P,H>,op:&Scheduled)->bool where G::Reply:SecondReply {
    match op {
        Scheduled::Application(Side::Client,slot,event) if kind(*op).is_some() && a.finished()!=b.finished()=>{
            let t=kind(*op).unwrap(); let row=b.finished().last(); let app=b.applications().last();
            &&& classified(a.finished(),b.finished(),b.applications())
            &&& a.applications()!=b.applications() && application_lane::lane_call(Side::Client,*slot,row.call)
            &&& submitted(*event,a.position(Side::Client,*slot),a.prefix(Side::Client,*slot),app.1)
            &&& row.call.channel==app.1.channel_spec()
            &&& successor(t,b.position(Side::Client,*slot)) ==>
                (row.class==pending::Class::Application(true) && row.call.channel==direction(t) &&
                 (match t.cipher {
                    Cipher::Encrypt=>app.2 is Ciphertext,
                    Cipher::Decrypt=>app.2 is Receipt,
                 }))
        },
        _=>true,
    }
}

pub enum Matched { Ignored, Issued(usize), Returned(usize) }
pub enum Result { Matched(Matched), Held, Invalid }

impl<'a,R> Queue<'a,R> {
    pub closed spec fn board(&self)->Board<'a,R> {self.board}
    pub closed spec fn word(&self)->Seq<Public> {self.word@}
    pub closed spec fn view(&self)->ObserverState {self.monitor.view()}
    pub closed spec fn tags(&self)->Seq<Tag> {self.tags@}
    pub closed spec fn ready(&self)->Seq<bool> {self.ready@}
    pub closed spec fn certs(&self)->Seq<int> {self.cert@}
    pub closed spec fn certificate(&self,i:int)->int { self.cert@[i] }
    pub open spec fn retained(&self,i:int)->bool {
        let b=self.board(); let n=self.certificate(i);
        &&& 0<=n<b.runs().len()
        &&& charged(b.runs()[n],i as usize,self.tags()[i])
        &&& b.available(i as usize) && b.runs()[n].answer==b.buffered(i as usize)
        &&& b.runs()[n].op==b.input(i as usize)
    }
    pub open spec fn valid(&self)->bool {
        &&& self.certs().len()==self.tags().len()
        &&& forall|i:int| 0<=i<self.tags().len() ==> kind(self.board().input(i as usize))==Some(#[trigger] self.tags()[i])
        &&& forall|i:int| 0<=i<self.tags().len() && #[trigger] self.ready()[i] ==> self.retained(i)
        &&& self.board().valid()
        &&& self.tags().len()==self.board().count() && self.ready().len()==self.tags().len()
        &&& decoded(self.word()) matches Some((v,n)) && v==self.view()
            && board_word(self.board().surface())==Some((self.tags(),n))
    }

    pub fn new()->(s:Self)
        ensures s.valid(),s.word().len()==0,s.board().runs().len()==0,
    {
        let mut phases=Vec::new(); phases.push(crate::monitor::UNSEEN); phases.push(crate::monitor::UNSEEN);
        assert(phases@ =~= seq![crate::monitor::UNSEEN,crate::monitor::UNSEEN]);
        Self {board:Board::new(),tags:Vec::new(),ready:Vec::new(),cert:Ghost(Seq::empty()),monitor:Monitor{current:None,slots:phases},word:Ghost(Seq::empty())}
    }

    pub fn count(&self)->(n:usize) requires self.valid(), ensures n==self.board().count(),
    {self.tags.len()}

    pub fn outstanding(&self,id:usize)->(live:Option<Tag>)
        requires self.valid(),
        ensures live==if id<self.board().count() && !self.board().delivered(id) {
            Some(self.tags()[id as int])
        } else {None},
    {
        if id>=self.tags.len() || matches!(self.board.rows[id].state,State::Delivered) {None}
        else {Some(self.tags[id])}
    }

    fn applied(&self,id:usize)->(r:bool)
        requires self.valid(),id<self.tags.len(),
        ensures r ==> id<self.board().count() && self.board().available(id) &&
            positive(self.board().buffered(id)) && owner(self.board().input(id))==Owner::Client(self.tags()[id as int].slot),
    {
        let row=&self.board.rows[id];
        let t=&self.tags[id];
        matches!(row.owner,Owner::Client(i) if i==t.slot)
            && matches!(&row.state,State::Available(Some(PublicStep::Application(Outcome::Applied(true)))))
    }

    // One invocation consumes only the next public message. A matching caller supplies a
    // send operand at its issue, and a previously issued handle at its return.
    pub fn feed(&mut self,msg:Public,send:Option<(Vec<u8>,bool)>,id:Option<usize>)->(res:Result)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).board().runs()==old(self).board().runs(),
            res is Held || res is Invalid ==> *final(self)==*old(self),
            res is Invalid ==> crate::monitor::response(old(self).view(),msg).is_none(),
            res is Matched ==> final(self).word()==old(self).word().push(msg),
            res matches Result::Matched(Matched::Ignored) ==> final(self).board()==old(self).board(),
            res matches Result::Matched(Matched::Issued(i)) ==> {
                let op=final(self).board().input(i);
                &&& final(self).board().waiting(i)
                &&& final(self).board().surface()==old(self).board().surface().push(Surface::Released(i,owner(op),op))
                &&& (kind(op) matches Some(t) && emission(old(self).view().current,
                     crate::monitor::response(old(self).view(),msg).unwrap().1)==Some(Edge::Issue(t)))
                &&& (op matches Scheduled::Application(_,_,Event::SendRecord(bytes,b)) ==> send==Some((bytes,b)))
            },
            res matches Result::Matched(Matched::Returned(i)) ==> {
                let b=old(self).board(); let a=b.buffered(i);
                &&& id==Some(i) && i<b.count() && b.available(i) && old(self).ready()[i as int] && positive(a)
                &&& final(self).board().surface()==b.surface().push(Surface::Replied(i,owner(b.input(i)),a))
                &&& (exists|j:int| 0<=j<b.runs().len() && (#[trigger] b.runs()[j]).id==i &&
                    b.runs()[j].op==b.input(i) && b.runs()[j].answer==a && charged(b.runs()[j],i,old(self).tags()[i as int]))
            },
    {
        // Preview with the original decoder. A held or invalid edge leaves both frontiers untouched.
        let mut preview=Monitor{current:self.monitor.current,slots:self.monitor.slots.clone()};
        let Some(mark)=preview.feed(msg) else {return Result::Invalid;};
        assert(crate::monitor::response(self.view(),msg)==Some((preview.view(),mark)));
        assert(self.word().push(msg).drop_last() =~= self.word());
        let e=emitted(self.monitor.current,mark);
        let ghost n=decoded(self.word()).unwrap().1;
        let ghost surface=self.board.surface();
        let out=match e {
            None=>Matched::Ignored,
            Some(Edge::Issue(t))=>{
                let event=match t.cipher {
                    Cipher::Encrypt=>{let Some((bytes,b))=send else {return Result::Held;}; Event::SendRecord(bytes,b)},
                    Cipher::Decrypt=>Event::Dispatch,
                };
                let op=Scheduled::Application(Side::Client,t.slot,event);
                let Some(i)=self.board.release(op) else {return Result::Held;};
                assert(self.board.surface().drop_last() =~= surface);
                assert(kind(op)==Some(t));
                proof { board_release(surface,self.tags@,n,i,op,t); }
                self.tags.push(t); self.ready.push(false); self.cert=Ghost(self.cert@.push(-1));
                Matched::Issued(i)
            },
            Some(Edge::Return(t))=>{
                let Some(i)=id else {return Result::Held;};
                if i>=self.tags.len() || !same_tag(self.tags[i],t) || !self.ready[i] || !self.applied(i) {return Result::Held;}
                let ghost a=self.board.buffered(i);
                proof { board_return(surface,self.tags@,n,i,a,t); }
                let _actual=self.board.deliver(i).unwrap();
                assert(self.board.surface().drop_last() =~= surface);
                self.ready.set(i,false);
                Matched::Returned(i)
            },
        };
        assert(old(self).valid());
        assert(board_word(surface)==Some((old(self).tags(),n)));
        assert(board_word(self.board.surface())==Some((self.tags@,add(n,e))));
        assert(decoded(self.word().push(msg))==Some((preview.view(),add(n,e))));
        assert forall|i:int| 0<=i<self.tags().len() && #[trigger] self.ready()[i] implies self.retained(i) by {
            assert(old(self).retained(i));
            assert(self.board.rows@[i]==old(self).board.rows@[i]);
        }
        assert forall|i:int| 0<=i<self.tags().len() implies kind(self.board().input(i as usize))==Some(#[trigger] self.tags()[i]) by {
            if i<old(self).tags().len() {assert(self.board.input(i as usize)==old(self).board.input(i as usize));}
        }
        self.monitor=preview;
        self.word=Ghost(self.word().push(msg));
        Result::Matched(out)
    }

    // Hidden service is separate from release/delivery. A real addressed charge and a
    // compatible resulting application phase are required before the queue can deliver.
    pub fn work<G:TrafficOracle<Reply=R>,P:PublicProjection,H:Digest>(&mut self,w:&mut Worker<'a,G,P,H>,id:usize)->(allowed:bool)
        where R:SecondReply,
        requires old(self).valid(),old(w).valid(),old(self).board().runs()==old(w).runs(),
        ensures final(self).valid(),final(w).valid(),final(self).board().runs()==final(w).runs(),
            final(self).word()==old(self).word(),final(self).board().surface()==old(self).board().surface(),
            allowed ==> {
                let step=final(w).runs().last(); let t=old(self).tags()[id as int];
                &&& id<final(self).board().count() && final(self).ready()[id as int] && step.id==id && step.op==old(self).board().input(id)
                &&& step.before==old(w).quota().log() && step.after==final(w).quota().log()
                &&& step.after!=step.before && step.returned_after!=step.returned_before
                &&& step.returned_after.last().call.channel==direction(t)
                &&& successor(t,final(w).quota().machine().position(Side::Client,t.slot))
                &&& positive(step.answer) && charged(step,id,t)
                &&& application_step(&old(w).quota().machine(),&final(w).quota().machine(),&step.op)
            },
    {
        if id>=self.tags.len() {return false;}
        let t=self.tags[id];
        let ch=match t.cipher {Cipher::Encrypt=>Input::InitiatorSend,Cipher::Decrypt=>Input::InitiatorReceive};
        let ord=first::flight_history::port(ch);
        let before=w.counts()[ord];
        if !crate::serve(&mut self.board,w,id) {return false;}
        let after=w.counts()[ord];
        let pos=w.q.read().status(Side::Client,t.slot);
        let stage_ok=match t.cipher {
            Cipher::Encrypt=>matches!(pos,Position::Application(Stage::Writing(Phase::Request))),
            Cipher::Decrypt=>matches!(pos,Position::Application(Stage::ReceiptDecision)),
        };
        let okay=after>before && stage_ok && self.applied(id);
        if okay {
            proof {
                let step=w.runs().last();
                assert(faithful(step));
                crate::backend_segment(step);
                assert(kind(step.op)==Some(t));
                assert(application_step(&old(w).quota().machine(),&w.quota().machine(),&step.op));
                let query=first::flight_history::query_driver::calls(step.before,ch);
                assert(query < first::flight_history::query_driver::calls(step.after,ch));
                assert(step.after.drop_last() =~= step.before);
            }
        }
        assert forall|i:int| 0<=i<self.tags().len() implies kind(self.board().input(i as usize))==Some(#[trigger] self.tags()[i]) by {
            assert(self.board.input(i as usize)==old(self).board.input(i as usize));
        }
        self.cert=Ghost(self.cert@.update(id as int,w.runs().len() as int-1));
        self.ready.set(id,okay);
        assert forall|i:int| 0<=i<self.tags().len() && #[trigger] self.ready()[i] implies self.retained(i) by {
            if i!=id {
                assert(old(self).retained(i));
                assert(self.board.rows@[i]==old(self).board.rows@[i]);
                let n=self.certificate(i);
                assert(self.board.runs()[n]==old(self).board.runs()[n]);
            }
        }
        okay
    }
}
}

verus! {
impl<'a,G:TrafficOracle,P:PublicProjection,H:Digest> Worker<'a,G,P,H> where G::Reply:SecondReply {
    /// Drive the original ordinary stream side without submitting a game operation.
    /// This may use command budget and may stop; it preserves every traffic-port count.
    pub fn wire(&mut self,slot:usize,event:Event)->(out:Answer<G::Reply>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).runs()==old(self).runs(),
            final(self).quota().log()==old(self).quota().log(),
            final(self).quota().machine().finished()==old(self).quota().machine().finished(),
    {
        if !matches!(&event,Event::Read(_)|Event::Write(_)|Event::Flush(_)) {return None;}
        let op=Scheduled::Application(Side::Client,slot,event);
        let answer=self.q.tick(op);
        proof {
            old(self).q.machine().completion_ledger();
            self.q.machine().completion_ledger();
        }
        answer
    }
}

pub open spec fn quiet(word:Seq<Public>,extra:Seq<Public>)->bool decreases extra.len() {
    if extra.len()==0 {true} else {
        let previous=word+extra.drop_last();
        &&& quiet(word,extra.drop_last())
        &&& decoded(previous) matches Some((v,_)) &&
            (crate::monitor::response(v,extra.last()) matches Some((_,m)) && emission(v.current,m).is_none())
    }
}

pub proof fn silence(word:Seq<Public>,extra:Seq<Public>)
    requires decoded(word).is_some(),quiet(word,extra),
    ensures decoded(word+extra).is_some(), decoded(word+extra).unwrap().1==decoded(word).unwrap().1,
    decreases extra.len(),
{
    if extra.len()==0 {assert(word+extra =~= word);} else {
        silence(word,extra.drop_last());
        assert((word+extra).drop_last() =~= word+extra.drop_last());
        assert((word+extra).last()==extra.last());
    }
}
}
