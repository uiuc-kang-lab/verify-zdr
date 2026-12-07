use super::*;
use crate::numeric_verdict as rfc;

verus! {

pub open spec fn classified_open<G:TrafficOracle,P:PublicProjection,H:Digest>(
    before:&Scheduler<G,P,H>, after:&Scheduler<G,P,H>,op:&Scheduled,
)->bool where G::Reply:SecondReply {
    match op {
        Scheduled::Application(Side::Client,slot,Event::Dispatch)
        if before.position(Side::Client,*slot)==Position::Application(Stage::Reading(Phase::Response))
            && before.finished()!=after.finished()=>{
            let r=after.finished().last(); let app=after.applications().last();
            &&& app.0==r.call && r.call.session==*slot && r.call.channel==Input::InitiatorReceive
            &&& app.1 matches In::ReceiveResponse(v) && v@==before.prefix(Side::Client,*slot).skip(4)
            &&& match app.2 {
                Out::Receipt(_) => r.class==pending::Class::Application(true) &&
                    after.position(Side::Client,*slot)==Position::Application(Stage::ReceiptDecision),
                Out::Silent => r.class==pending::Class::Application(false) &&
                    after.position(Side::Client,*slot)==Position::Application(Stage::Closed),
                _=>false,
            }
        },
        _=>true,
    }
}

pub open spec fn comparable(a:Seq<u8>,b:Seq<u8>)->bool {
    a.len()>=16 && a.len()==b.len() && a.take(a.len()-16)==b.take(b.len()-16)
}

// For the same encrypted body, a known authenticated first response determines exactly
// one acceptable final tag. No collision resistance or probability claim is involved.
pub proof fn same_body(key:Seq<u8>,plain:Seq<u8>,reference:Seq<u8>,incoming:Seq<u8>)
    requires key.len()==32,reference==rfc::seal(key,plain),comparable(reference,incoming),
    ensures rfc::open(key,incoming)==if reference==incoming {Some(plain)} else {None},
{
    rfc::first_packet(key,plain);
    if incoming!=reference {
        let n=incoming.len()-16;
        assert(incoming.take(n)+incoming.skip(n) =~= incoming);
        assert(reference.take(n)+reference.skip(n) =~= reference);
        assert(incoming.skip(n)!=reference.skip(n));
    }
}

fn compare(reference:&[u8],incoming:&[u8])->(result:Option<bool>)
    ensures result==if comparable(reference@,incoming@) {Some(reference@==incoming@)} else {None},
{
    if incoming.len()<16 || reference.len()!=incoming.len() {return None;}
    let n=incoming.len()-16;
    let mut i=0;
    while i<n
        invariant i<=n, reference.len()==incoming.len(),n+16==reference.len(),
            reference@.take(i as int)==incoming@.take(i as int),
        decreases n-i,
    {
        if reference[i]!=incoming[i] {
            assert(reference@.take(n as int)[i as int]!=incoming@.take(n as int)[i as int]);
            return None;
        }
        assert(reference@.take(i+1) =~= incoming@.take(i+1));
        i+=1;
    }
    while i<incoming.len()
        invariant n<=i<=incoming.len(),reference.len()==incoming.len(),n+16==reference.len(),
            reference@.take(n as int)==incoming@.take(n as int),reference@.take(i as int)==incoming@.take(i as int),
        decreases incoming.len()-i,
    {
        if reference[i]!=incoming[i] {return Some(false);}
        assert(reference@.take(i+1) =~= incoming@.take(i+1));
        i+=1;
    }
    assert(reference@.take(i as int) =~= reference@);
    assert(incoming@.take(i as int) =~= incoming@);
    Some(true)
}

// A slot's reference is fixed on construction, before the continuation is consumed.
// Same authoritative packet, key, direction and nonce are premises of the numerical interpretation.
pub struct Proof<'a,R> {
    pub slot:usize,pub handle:usize,pub index:int,pub r:Run<'a,R>,
    pub operand:Seq<u8>,pub reference:Seq<u8>,pub app:(Call,In,Out),pub accept:bool,
}
impl<'a,R> Proof<'a,R> {
    pub open spec fn valid(&self)->bool {
        let r=self.r; let a=self.app;
        &&& self.index>=0 && r.id==self.handle && r.op==Scheduled::Application(Side::Client,self.slot,Event::Dispatch)
        &&& faithful(r) && positive(r.answer) && r.returned_before!=r.returned_after
        &&& a.0==r.returned_after.last().call && a.0.channel==Input::InitiatorReceive && a.0.session==self.slot
        &&& r.returned_after.last().class==pending::Class::Application(self.accept)
        &&& a.1 matches In::ReceiveResponse(v) && v@==self.operand
        &&& if self.accept {a.2 is Receipt} else {a.2 is Silent}
        &&& comparable(self.reference,self.operand) && self.accept==(self.reference==self.operand)
    }
    pub open spec fn present(&self,b:&Board<'a,R>)->bool {
        self.index<b.runs().len() && b.runs()[self.index]==self.r
    }
    pub proof fn numerical(&self,key:Seq<u8>,plain:Seq<u8>)
        requires self.valid(),key.len()==32,self.reference==rfc::seal(key,plain),
        ensures rfc::open(key,self.operand)==if self.accept {Some(plain)} else {None},
    { same_body(key,plain,self.reference,self.operand); }
}

proof fn certify<'a,R,G:TrafficOracle<Reply=R>,P:PublicProjection,H:Digest>(
    pre:&Scheduler<G,P,H>,post:&Scheduler<G,P,H>,p:Proof<'a,R>)
    where R:SecondReply,
    requires p.index>=0, p.r.id==p.handle,p.r.op==Scheduled::Application(Side::Client,p.slot,Event::Dispatch),
        faithful(p.r),positive(p.r.answer),p.r.returned_before==pre.finished(),p.r.returned_after==post.finished(),
        pre.finished()!=post.finished(),classified_open(pre,post,&p.r.op),
        pre.position(Side::Client,p.slot)==Position::Application(Stage::Reading(Phase::Response)),
        p.app==post.applications().last(),p.operand==pre.prefix(Side::Client,p.slot).skip(4),
        comparable(p.reference,p.operand),p.accept==(p.reference==p.operand),
        post.position(Side::Client,p.slot)==if p.accept {Position::Application(Stage::ReceiptDecision)} else {Position::Application(Stage::Closed)},
    ensures p.valid(),
{}

struct Kept<'a,R> { handle:usize, matching:bool, public_return:bool, proof:Ghost<Proof<'a,R>> }
pub struct Slot<'a,R> { id:usize, reference:Vec<u8>, kept:Option<Kept<'a,R>> }
pub enum Seen { Other, Held, DecryptReturn, Accepted, Rejected }
impl<'a,R> Slot<'a,R> {
    pub closed spec fn owner(&self)->usize {self.id}
    pub closed spec fn reference(&self)->Seq<u8> {self.reference@}
    pub closed spec fn proof(&self)->Option<Proof<'a,R>> {
        match self.kept {Some(k)=>Some(k.proof@),None=>None}
    }
    pub closed spec fn returned(&self)->bool {self.kept matches Some(k) && k.public_return}
    pub closed spec fn valid(&self)->bool {
        self.kept matches Some(k) ==> k.proof@.valid() && k.proof@.slot==self.id &&
            k.proof@.handle==k.handle && k.proof@.reference==self.reference@ && k.proof@.accept==k.matching
    }
    // Public phase only. Neither buffered state discloses the retained numerical bit.
    pub fn phase(&self)->(p:u8)
        ensures p==if self.proof().is_none(){0u8}else if self.returned(){2u8}else{1u8},
    { match &self.kept {None=>0,Some(k)=>if k.public_return {2} else {1}} }

    pub fn new(id:usize,reference:Vec<u8>)->(s:Self)
        ensures s.valid(),s.owner()==id,s.reference()==reference@,s.proof().is_none(),!s.returned(),
    {Self{id,reference,kept:None}}

    // No selector bit or future verdict is an argument. Inspect the actual ready operand
    // before dispatch; independently classify the actual returned row after it completes.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    pub fn service<G:TrafficOracle<Reply=R>,P:PublicProjection,H:Digest>(&mut self,q:&mut Queue<'a,R>,w:&mut Worker<'a,G,P,H>,id:usize)->(stored:bool)
        where R:SecondReply,
        requires old(self).valid(),old(q).valid(),old(w).valid(),old(q).board().runs()==old(w).runs(),
        ensures final(self).valid(),final(self).owner()==old(self).owner(),final(self).reference()==old(self).reference(),
            final(q).valid(),final(w).valid(),final(q).board().runs()==final(w).runs(),
            final(q).word()==old(q).word(),final(q).board().surface()==old(q).board().surface(),
            !stored ==> *final(self)==*old(self),
            stored ==> (old(self).proof().is_none() && !final(self).returned() && (final(self).proof() matches Some(p)
                && p.present(&final(q).board()) && p.handle==id && p.app==final(w).quota().machine().applications().last()
                && p.operand==old(w).quota().machine().prefix(Side::Client,old(self).owner()).skip(4)
                && p.r.returned_before==old(w).quota().machine().finished() && p.r.returned_after==final(w).quota().machine().finished())),
    {
        if self.kept.is_some() || id>=q.tags.len() || !same_tag(q.tags[id],Tag{slot:self.id,cipher:Cipher::Decrypt}) {return false;}
        let Some(input)=w.q.read().ready_client_response(self.id) else {return false;};
        let Some(matching)=compare(&self.reference,&input) else {return false;};
        let ord=first::flight_history::port(Input::InitiatorReceive);
        let prior=w.counts()[ord];
        let _permit=q.work(w,id);
        let after=w.counts()[ord];
        if after<=prior || !q.applied(id) {return false;}
        let pos=w.q.read().status(Side::Client,self.id);
        match (pos,matching) {
            (Position::Application(Stage::ReceiptDecision),true) | (Position::Application(Stage::Closed),false)=>{},
            _=>return false,
        }
        let ghost r=w.runs().last();
        let ghost p=Proof{slot:self.id,handle:id,index:w.runs().len() as int-1,r,operand:input@,reference:self.reference@,
                          app:w.quota().machine().applications().last(),accept:matching};
        proof {
            let a=old(w).quota().machine();
            let b=w.quota().machine();
            assert(prior as nat==first::flight_history::query_driver::calls(old(w).quota().log(),Input::InitiatorReceive));
            assert(after as nat==first::flight_history::query_driver::calls(w.quota().log(),Input::InitiatorReceive));
            assert(old(w).quota().log()!=w.quota().log());
            assert(w.runs()!=old(w).runs());
            assert(faithful(r));
            assert(r.before!=r.after);
            assert(r.returned_after!=r.returned_before);
            assert(kind(old(q).board().input(id))==Some(Tag{slot:self.id,cipher:Cipher::Decrypt}));
            assert(r.op==Scheduled::Application(Side::Client,self.id,Event::Dispatch));
            assert(positive(r.answer));
            certify(&a,&b,p);
        }
        self.kept=Some(Kept{handle:id,matching,public_return:false,proof:Ghost(p)});
        true
    }

    // Generation/worker affinity is explicit for the split queue interface. The caller
    // routes the ticket back to the same board whose actual worker supplied its row.
    pub fn event(&mut self,q:&mut Queue<'a,R>,msg:Public)->(seen:Seen)
        requires old(self).valid(),old(q).valid(),
            old(self).proof() matches Some(p) ==> p.present(&old(q).board()),
        ensures final(self).valid(), final(q).valid(),final(q).board().runs()==old(q).board().runs(),
            final(self).owner()==old(self).owner(),final(self).reference()==old(self).reference(),
            seen is Other || seen is Held ==> *final(self)==*old(self) && *final(q)==*old(q),
            (old(q).view().current==Some(old(self).owner()) && (crate::monitor::response(old(q).view(),msg) matches Some((_,m)) &&
                (m==11 || m==12) && (!old(self).returned() || old(self).proof().unwrap().accept!=(m==11)))) ==> seen is Held,
            seen is DecryptReturn ==> (old(q).view().current==Some(old(self).owner()) &&
                (crate::monitor::response(old(q).view(),msg) matches Some((_,m)) && m==8) && final(self).proof()==old(self).proof() && !old(self).returned() && final(self).returned()
                && final(q).word()==old(q).word().push(msg) && (final(self).proof() matches Some(p) &&
                    p.present(&final(q).board()) && final(q).board().surface()==old(q).board().surface().push(
                        Surface::Replied(p.handle,Owner::Client(p.slot),p.r.answer)))),
            seen is Accepted || seen is Rejected ==> (old(self).returned() && final(self).proof().is_none()
                && final(q).word()==old(q).word().push(msg) && final(q).board()==old(q).board() &&
                (old(self).proof() matches Some(p) && p.present(&old(q).board()) && p.accept==(seen is Accepted) &&
                    old(q).view().current==Some(p.slot) && (crate::monitor::response(old(q).view(),msg) matches Some((_,m))
                    && m==if p.accept {11u8} else {12u8}))),
    {
        let mut preview=Monitor{current:q.monitor.current,slots:q.monitor.slots.clone()};
        let Some(mark)=preview.feed(msg) else {return Seen::Held;};
        if q.monitor.current!=Some(self.id) || !(mark==8 || mark==11 || mark==12) {return Seen::Other;}
        let Some(k)=&self.kept else {return Seen::Held;};
        if mark!=8 {
            if !k.public_return || (mark==11)!=k.matching {return Seen::Held;}
            // A branch is a silent step on the parent's cipher-edge alphabet.
            let out=q.feed(msg,None,None);
            assert(out is Matched);
            self.kept=None;
            return if mark==11 {Seen::Accepted} else {Seen::Rejected};
        }
        let id=k.handle;
        if k.public_return || id>=q.tags.len() || !same_tag(q.tags[id],Tag{slot:self.id,cipher:Cipher::Decrypt}) || !q.applied(id) {return Seen::Held;}
        let ghost start=*q;
        let ghost surface=q.board.surface();
        let ghost edges=decoded(q.word()).unwrap().1;
        let ghost t=Tag{slot:self.id,cipher:Cipher::Decrypt};
        let ghost v=q.board.buffered(id);
        proof { board_return(surface,q.tags@,edges,id,v,t); }
        q.board.deliver(id).unwrap();
        q.ready.set(id,false);
        proof {
            assert forall|i:int| 0<=i<q.tags().len() && #[trigger] q.ready()[i] implies q.retained(i) by {
                assert(i!=id); assert(start.retained(i)); assert(q.board.rows@[i]==start.board.rows@[i]);
            }
            assert forall|i:int| 0<=i<q.tags().len() implies kind(q.board().input(i as usize))==Some(#[trigger] q.tags()[i]) by {
                assert(q.board.input(i as usize)==start.board.input(i as usize));
            }
            assert(q.word().push(msg).drop_last() =~= q.word());
            assert(crate::monitor::response(q.view(),msg)==Some((preview.view(),mark)));
            assert(decoded(q.word().push(msg))==Some((preview.view(),edges.push(Edge::Return(t)))));
        }
        q.monitor=preview; q.word=Ghost(q.word().push(msg));
        let k=self.kept.as_mut().unwrap();
        k.public_return=true;
        Seen::DecryptReturn
    }
}
}

verus! {
pub enum Advance { Held, Invalid, Quiet, Issue(usize), EncryptReturn(usize), DecryptReturn(usize), Vote(usize,bool) }

pub open spec fn on_board<R>(s:&Slot<R>,b:&Board<R>)->bool {
    s.proof() matches Some(p) ==> p.present(b)
}

// One total public dispatch function. A held or invalid special edge cannot fall through
// to the predecessor's observer, which ignores later branch marks.
pub fn advance<'a,R>(q:&mut Queue<'a,R>,left:&mut Slot<'a,R>,right:&mut Slot<'a,R>,msg:Public,
                       send:Option<(Vec<u8>,bool)>,id:Option<usize>)->(out:Advance)
    requires old(q).valid(),old(left).valid(),old(right).valid(),old(left).owner()==0,old(right).owner()==1,
        on_board(old(left),&old(q).board()),on_board(old(right),&old(q).board()),old(q).view().slots.len()==2,
    ensures final(q).valid(),final(left).valid(),final(right).valid(),final(left).owner()==0,final(right).owner()==1,
        on_board(final(left),&final(q).board()),on_board(final(right),&final(q).board()),
        final(q).board().runs()==old(q).board().runs(),
        old(q).view().current!=Some(0usize) ==> *final(left)==*old(left),
        old(q).view().current!=Some(1usize) ==> *final(right)==*old(right),
        out is Held || out is Invalid ==> *final(q)==*old(q) && *final(left)==*old(left) && *final(right)==*old(right),
        !(out is Held || out is Invalid) ==> final(q).word()==old(q).word().push(msg),
        out is Quiet ==> *final(left)==*old(left) && *final(right)==*old(right) && final(q).board()==old(q).board(),
        out matches Advance::DecryptReturn(s) ==> (s==0 || s==1) &&
            ({let old_slot=if s==0 {old(left)} else {old(right)}; let now=if s==0 {*final(left)} else {*final(right)};
                old_slot.proof()==now.proof() && !old_slot.returned() && now.returned() && now.proof().is_some()}),
        out matches Advance::Vote(s,b) ==> (s==0 || s==1) && old(q).view().current==Some(s)
            && ({let old_slot=if s==0 {old(left)} else {old(right)}; let now=if s==0 {*final(left)} else {*final(right)};
                old_slot.returned() && now.proof().is_none() && (old_slot.proof() matches Some(p) &&
                 p.valid() && p.accept==b && p.slot==s && p.present(&old(q).board()))
                 && (crate::monitor::response(old(q).view(),msg) matches Some((_,m)) && m==if b {11u8} else {12u8})}),
{
    let mut preview=Monitor{current:q.monitor.current,slots:q.monitor.slots.clone()};
    let Some(mark)=preview.feed(msg) else {return Advance::Invalid;};
    if mark==8 || mark==11 || mark==12 {
        let Some(s)=q.monitor.current else {return Advance::Held;};
        if s>1 {return Advance::Held;}
        let selected=if s==0 {left} else {right};
        return match selected.event(q,msg) {
            Seen::Other|Seen::Held=>Advance::Held,
            Seen::DecryptReturn=>Advance::DecryptReturn(s),
            Seen::Accepted=>Advance::Vote(s,true),
            Seen::Rejected=>Advance::Vote(s,false),
        };
    }
    match q.feed(msg,send,id) {
        Result::Held=>Advance::Held,Result::Invalid=>Advance::Invalid,
        Result::Matched(Matched::Ignored)=>Advance::Quiet,
        Result::Matched(Matched::Issued(i))=>Advance::Issue(i),
        Result::Matched(Matched::Returned(i))=>Advance::EncryptReturn(i),
    }
}

pub proof fn preserve<'a,R>(s:&Slot<'a,R>,before:&Board<'a,R>,after:&Board<'a,R>)
    requires s.valid(),on_board(s,before),before.runs().is_prefix_of(after.runs()),
    ensures on_board(s,after),
{
    if let Some(p)=s.proof() {
        assert(0<=p.index<before.runs().len());
        assert(before.runs()==after.runs().take(before.runs().len() as int));
        assert(before.runs()[p.index]==after.runs()[p.index]);
    }
}
}
