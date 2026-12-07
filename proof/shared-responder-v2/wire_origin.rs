//! Protected reduction for the issued-key game. The public origin lookup uses
//! only the addressed handshake packets and the earlier ciphertext publication.
use std::rc::Rc;
use query_driver::{Action,Call,Command,Driver,Feedback,Input};
use vstd::prelude::*;
pub mod wire_origin_law;

verus! {
pub type Flight=[u8;48];
pub enum Payload {
    Start, Issue(Option<usize>,[u8;32]), First, Peer(Flight), Finish(Flight),
    Request(Vec<u8>,bool), Receive(Vec<u8>), Response(Vec<u8>,bool), Deliver(Vec<u8>),
}
impl Payload {
    pub open spec fn port(&self)->Input {
        match self {
            Self::Start=>Input::Start,Self::Issue(..)=>Input::Context,Self::First=>Input::InitiatorFirst,
            Self::Peer(_)=>Input::ResponderFlight,Self::Finish(_)=>Input::InitiatorFinish,
            Self::Request(..)=>Input::InitiatorSend,Self::Receive(_)=>Input::ResponderReceive,
            Self::Response(..)=>Input::ResponderSend,Self::Deliver(_)=>Input::InitiatorReceive,
        }
    }
    fn channel(&self)->(ch:Input) ensures ch==self.port() {
        match self {
            Self::Start=>Input::Start,Self::Issue(..)=>Input::Context,Self::First=>Input::InitiatorFirst,
            Self::Peer(_)=>Input::ResponderFlight,Self::Finish(_)=>Input::InitiatorFinish,
            Self::Request(..)=>Input::InitiatorSend,Self::Receive(_)=>Input::ResponderReceive,
            Self::Response(..)=>Input::ResponderSend,Self::Deliver(_)=>Input::InitiatorReceive,
        }
    }
}
// Normalized output fields. Frame decoding, group interpretation and the
// non-partner key continuation are obligations of the oracle adapter.
pub enum Answer {
    Fault, Quiet, Started, Ready(Vec<u8>), Refused, First(Flight), Protected(Flight), External(Flight),
    Finished, Cipher(Rc<Vec<u8>>), Receipt(Vec<u8>),
}
pub trait IssuedOracle {
    open spec fn consistent(&self)->bool {true}
    spec fn log(&self)->Seq<(Call,Payload,Answer)>;
    fn call(&mut self,at:Call,arg:&Payload)->(out:Answer)
        requires old(self).consistent(),at.channel==arg.port(),
        ensures final(self).consistent(),final(self).log()==old(self).log().push((at,*arg,out));
}
pub enum Fact { Skip, First(Flight), Peer(Flight,Flight), Finish(Flight), Request(Rc<Vec<u8>>) }
pub struct Row { pub at:Call, pub fact:Fact }
pub open spec fn projection(call:Call,arg:Payload,out:Answer)->Row {
    let fact=match (arg,out) {
        (Payload::First,Answer::First(f))=>Fact::First(f),
        (Payload::Peer(f),Answer::Protected(s))=>Fact::Peer(f,s),
        (Payload::Finish(s),Answer::Finished)=>Fact::Finish(s),
        (Payload::Request(..),Answer::Cipher(v))=>Fact::Request(v),
        _=>Fact::Skip,
    };
    Row{at:call,fact}
}
pub open spec fn visible(log:Seq<(Call,Payload,Answer)>)->Seq<Row> {
    log.map(|_:int,r:(Call,Payload,Answer)| projection(r.0,r.1,r.2))
}
fn record(at:Call,arg:&Payload,out:&Answer)->(r:Row)
    ensures r==projection(at,*arg,*out),
{
    let fact=match (arg,out) {
        (Payload::First,Answer::First(f))=>Fact::First(*f),
        (Payload::Peer(f),Answer::Protected(s))=>Fact::Peer(*f,*s),
        (Payload::Finish(s),Answer::Finished)=>Fact::Finish(*s),
        (Payload::Request(..),Answer::Cipher(v))=>Fact::Request(v.clone()),
        _=>Fact::Skip,
    };
    Row{at,fact}
}

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum Owner { Missing, One(usize), Ambiguous }

pub open spec fn peer(rows:Seq<Row>,ctx:usize)->Option<(Flight,Flight)>
    decreases rows.len(),
{
    if rows.len()==0 {None} else {
        let r=rows.last();
        if r.at.context==ctx && r.fact is Peer {Some((r.fact->Peer_0,r.fact->Peer_1))}
        else {peer(rows.drop_last(),ctx)}
    }
}
pub open spec fn first_match(r:Row,ctx:usize,f:Flight)->bool {
    r.at.context==ctx && (r.fact matches Fact::First(x) && x@==f@)
}
pub open spec fn first_owner(rows:Seq<Row>,ctx:usize,f:Flight)->Owner
    decreases rows.len(),
{
    if rows.len()==0 {Owner::Missing} else {
        let before=first_owner(rows.drop_last(),ctx,f);
        let r=rows.last();
        if !first_match(r,ctx,f) {before} else {
            match before {
                Owner::Missing=>Owner::One(r.at.session),
                Owner::One(id) if id==r.at.session=>before,
                _=>Owner::Ambiguous,
            }
        }
    }
}
pub open spec fn finish_match(r:Row,ctx:usize,id:usize,s:Flight)->bool {
    r.at.context==ctx && r.at.session==id && (r.fact matches Fact::Finish(x) && x@==s@)
}
pub open spec fn cipher_match(r:Row,ctx:usize,id:usize,ct:Seq<u8>)->bool {
    r.at.context==ctx && r.at.session==id && (r.fact matches Fact::Request(v) && v@==ct)
}
pub open spec fn has_finish(rows:Seq<Row>,ctx:usize,id:usize,s:Flight)->bool { exists|i:int| 0<=i<rows.len() && #[trigger] finish_match(rows[i],ctx,id,s) }
pub open spec fn has_cipher(rows:Seq<Row>,ctx:usize,id:usize,ct:Seq<u8>)->bool { exists|i:int| 0<=i<rows.len() && #[trigger] cipher_match(rows[i],ctx,id,ct) }
pub open spec fn grant(rows:Seq<Row>,ctx:usize,ct:Seq<u8>)->Owner {
    match peer(rows,ctx) {
        None=>Owner::Missing,
        Some((f,s))=>match first_owner(rows,ctx,f) {
            Owner::One(id)=>if (has_finish(rows,ctx,id,s))
                && (has_cipher(rows,ctx,id,ct))
                {Owner::One(id)} else {Owner::Missing},
            other=>other,
        },
    }
}

pub open spec fn has_first(rows:Seq<Row>,ctx:usize,f:Flight,id:usize)->bool {
    exists|i:int| 0<=i<rows.len() && #[trigger] first_match(rows[i],ctx,f) && rows[i].at.session==id
}

pub proof fn identifies(rows:Seq<Row>,ctx:usize,f:Flight)
    ensures match first_owner(rows,ctx,f) {
        Owner::Missing=>forall|j:usize| !(#[trigger] has_first(rows,ctx,f,j)),
        Owner::One(id)=>has_first(rows,ctx,f,id) && forall|j:usize| #[trigger] has_first(rows,ctx,f,j) ==> j==id,
        Owner::Ambiguous=>exists|i:usize,j:usize| #[trigger] has_first(rows,ctx,f,i) && #[trigger] has_first(rows,ctx,f,j) && i!=j,
    },
    decreases rows.len(),
{
    if rows.len()>0 {
        let prev=rows.drop_last(); identifies(prev,ctx,f);
        let r=rows.last();
        assert forall|id:usize| #[trigger] has_first(rows,ctx,f,id)==
            ((first_match(r,ctx,f) && r.at.session==id) || has_first(prev,ctx,f,id)) by {
            if exists|i:int| 0<=i<rows.len() && #[trigger] first_match(rows[i],ctx,f) && rows[i].at.session==id {
                let i=choose|i:int| 0<=i<rows.len() && #[trigger] first_match(rows[i],ctx,f) && rows[i].at.session==id;
                if i<prev.len() {assert(prev[i]==rows[i]);}
            }
            if exists|i:int| 0<=i<prev.len() && #[trigger] first_match(prev[i],ctx,f) && prev[i].at.session==id {
                let i=choose|i:int| 0<=i<prev.len() && #[trigger] first_match(prev[i],ctx,f) && prev[i].at.session==id;
                assert(prev[i]==rows[i]);
            }
        }
        match first_owner(prev,ctx,f) {
            Owner::One(a)=>{if first_match(r,ctx,f) && a!=r.at.session {
                assert(has_first(rows,ctx,f,a) && has_first(rows,ctx,f,r.at.session));
            }},
            Owner::Ambiguous=>{
                let (i,j)=choose|i:usize,j:usize| #[trigger] has_first(prev,ctx,f,i) && #[trigger] has_first(prev,ctx,f,j) && i!=j;
                assert(has_first(rows,ctx,f,i) && has_first(rows,ctx,f,j));
            },
            Owner::Missing=>{},
        }
    }
}

pub open spec fn publication(rows:Seq<Row>,ctx:usize,id:usize,f:Flight,s:Flight,ct:Seq<u8>)->bool {
    &&& has_first(rows,ctx,f,id)
    &&& has_finish(rows,ctx,id,s)
    &&& has_cipher(rows,ctx,id,ct)
}
pub open spec fn duplicate(rows:Seq<Row>,ctx:usize,f:Flight)->bool {
    exists|i:usize,j:usize| #[trigger] has_first(rows,ctx,f,i) && #[trigger] has_first(rows,ctx,f,j) && i!=j
}
// A hit identifies its own earlier sender. On a fresh protected lane, a
// missed earlier publication requires two distinct owners of the first flight.
pub proof fn lookup_origin(rows:Seq<Row>,ctx:usize,id:usize,f:Flight,s:Flight,ct:Seq<u8>)
    requires peer(rows,ctx)==Some((f,s)),
    ensures grant(rows,ctx,ct)==Owner::One(id) ==> publication(rows,ctx,id,f,s,ct) && !duplicate(rows,ctx,f),
        publication(rows,ctx,id,f,s,ct) ==> grant(rows,ctx,ct)==Owner::One(id) || duplicate(rows,ctx,f),
        (grant(rows,ctx,ct)==Owner::Ambiguous)==duplicate(rows,ctx,f),
{
    identifies(rows,ctx,f);
    if publication(rows,ctx,id,f,s,ct) {
        assert(has_first(rows,ctx,f,id));
        assert(has_finish(rows,ctx,id,s));
        assert(has_cipher(rows,ctx,id,ct));
        match first_owner(rows,ctx,f) {Owner::Missing=>{},Owner::One(a)=>{assert(a==id);},Owner::Ambiguous=>{}}
    }
    match first_owner(rows,ctx,f) {Owner::Missing=>{},Owner::One(_)=>{},Owner::Ambiguous=>{}}
}

fn same(a:&[u8],b:&[u8])->(v:bool) ensures v==(a@==b@) {
    if a.len()!=b.len(){return false;}
    let mut i=0;
    while i<a.len()
        invariant i<=a.len()==b.len(),forall|j:int| 0<=j<i ==> #[trigger] a@[j]==b@[j],
        decreases a.len()-i,
    { if a[i]!=b[i] {return false;} i+=1; }
    assert(a@ =~= b@); true
}

fn same_flight(a:&Flight,b:&Flight)->(ok:bool) ensures ok==(a@==b@) {
    let mut i=0;
    while i<48 invariant i<=48,forall|j:int| 0<=j<i ==> #[trigger] a@[j]==b@[j], decreases 48-i,
    {if a[i]!=b[i] {return false;}i+=1;}
    assert(a@ =~= b@);true
}

fn pair(rows:&[Row],ctx:usize)->(p:Option<(Flight,Flight)>) ensures p==peer(rows@,ctx) {
    let mut p=None;
    let mut i=0;
    while i<rows.len()
        invariant i<=rows.len(),p==peer(rows@.take(i as int),ctx),
        decreases rows.len()-i,
    {
        let r=&rows[i];
        if r.at.context==ctx {if let Fact::Peer(f,s)=&r.fact {p=Some((*f,*s));}}
        proof {let q=rows@.take(i+1);assert(q.drop_last() =~= rows@.take(i as int));}
        i+=1;
    }
    assert(rows@.take(i as int) =~= rows@);p
}

fn sender(rows:&[Row],ctx:usize,f:&Flight)->(o:Owner) ensures o==first_owner(rows@,ctx,*f) {
    let mut o=Owner::Missing;
    let mut i=0;
    while i<rows.len()
        invariant i<=rows.len(),o==first_owner(rows@.take(i as int),ctx,*f),
        decreases rows.len()-i,
    {
        let r=&rows[i];
        if r.at.context==ctx {
            if let Fact::First(x)=&r.fact {
                if same_flight(x,f) {
                    o=match o {Owner::Missing=>Owner::One(r.at.session),
                        Owner::One(id) if id==r.at.session=>o,_=>Owner::Ambiguous};
                }
            }
        }
        proof {let q=rows@.take(i+1);assert(q.drop_last() =~= rows@.take(i as int));}
        i+=1;
    }
    assert(rows@.take(i as int) =~= rows@);o
}

pub fn lookup(rows:&[Row],ctx:usize,ct:&[u8])->(o:Owner) ensures o==grant(rows@,ctx,ct@) {
    let (f,s)=match pair(rows,ctx){Some(p)=>p,None=>return Owner::Missing};
    let owner=sender(rows,ctx,&f);
    let id=match owner {Owner::One(id)=>id,_=>return owner};
    let mut joined=false;let mut sent=false;let mut i=0;
    while i<rows.len()
        invariant i<=rows.len(),
            joined==(exists|j:int| 0<=j<i && #[trigger] finish_match(rows@[j],ctx,id,s)),
            sent==(exists|j:int| 0<=j<i && #[trigger] cipher_match(rows@[j],ctx,id,ct@)),
        decreases rows.len()-i,
    {
        let r=&rows[i];
        if r.at.context==ctx && r.at.session==id {
            match &r.fact {
                Fact::Finish(v)=>{if same_flight(v,&s) {joined=true;}},
                Fact::Request(v)=>{if same(v.as_slice(),ct) {sent=true;}},
                _=>{},
            }
        }
        proof {
            assert((exists|j:int| 0<=j<i+1 && #[trigger] finish_match(rows@[j],ctx,id,s)) ==
                (finish_match(rows@[i as int],ctx,id,s) || exists|j:int| 0<=j<i && #[trigger] finish_match(rows@[j],ctx,id,s)));
            assert((exists|j:int| 0<=j<i+1 && #[trigger] cipher_match(rows@[j],ctx,id,ct@)) ==
                (cipher_match(rows@[i as int],ctx,id,ct@) || exists|j:int| 0<=j<i && #[trigger] cipher_match(rows@[j],ctx,id,ct@)));
        }
        i+=1;
    }
    if joined && sent {Owner::One(id)} else {Owner::Missing}
}

pub type Log=Seq<(Call,Payload,Answer)>;
pub open spec fn next_cursor(old:Option<usize>,at:Call,arg:Payload,out:Answer)->Option<usize> {
    if arg is Issue && (out is Ready || out is Refused) {Some(at.context)} else {old}
}
pub open spec fn cursor(log:Log)->Option<usize> decreases log.len() {
    if log.len()==0 {None} else {
        let (at,arg,out)=log.last();next_cursor(cursor(log.drop_last()),at,arg,out)
    }
}
pub open spec fn granted(log:Log,ctx:usize,id:usize)->bool {
    exists|i:int| 0<=i<log.len() && #[trigger] grants_at(log,i,ctx,id)
}
pub open spec fn grants_at(log:Log,i:int,ctx:usize,id:usize)->bool {
    let (at,arg,out)=log[i];
    at.context==ctx && at.channel==Input::ResponderReceive && out==Answer::Quiet
        && (arg matches Payload::Receive(v) && grant(visible(log.take(i)),ctx,v@)==Owner::One(id))
}

fn authorized(tokens:&[(usize,usize)],ctx:usize,id:usize)->(yes:bool)
    ensures yes==tokens@.contains((ctx,id)),
{
    let mut i=0;
    while i<tokens.len()
        invariant i<=tokens.len(),forall|j:int| 0<=j<i ==> #[trigger] tokens@[j]!=(ctx,id),
        decreases tokens.len()-i,
    {if tokens[i].0==ctx && tokens[i].1==id {return true;} i+=1;}
    false
}

pub open spec fn admission(s:query_driver::Snapshot)->bool {
    let (enrolled,decision)=s.eval(Command::Epoch);
    match decision {Action::Enrolled(id)=>enrolled.eval(Command::Ask(Input::Context,id)).1 is Forward,_=>false}
}
pub open spec fn stopped(log:Log)->bool {
    log.len()>0 && log.last().2 is Fault
}
pub open spec fn permitted(s:query_driver::Snapshot,log:Log,id:usize,arg:Payload,owner:Option<usize>)->bool {
    &&& !stopped(log)
    &&& query_driver::traffic(arg.port())
    &&& s.eval(Command::Ask(arg.port(),id)).1 is Forward
    &&& arg.port()==Input::ResponderSend ==> (owner matches Some(a) && granted(log,id,a))
}
pub open spec fn charged(log:Log)->Seq<Call> {log.map(|_:int,r:(Call,Payload,Answer)|r.0)}
pub open spec fn unseen(xs:Seq<Call>,at:Call)->bool {
    forall|i:int| 0<=i<xs.len() ==> (#[trigger] xs[i]).channel!=at.channel || query_driver::lane(xs[i])!=query_driver::lane(at)
}
pub open spec fn accounted(d:&Driver,xs:Seq<Call>)->bool {
    forall|i:int| 0<=i<xs.len() ==> d.spent((#[trigger] xs[i]).channel,query_driver::lane(xs[i]))
}
proof fn after_step(d:&Driver,prev:&Driver,xs:Seq<Call>)
    requires d.retains(prev),accounted(prev,xs),
    ensures accounted(d,xs),
{
    assert forall|i:int| 0<=i<xs.len() implies d.spent((#[trigger] xs[i]).channel,query_driver::lane(xs[i])) by {
        assert(prev.spent(xs[i].channel,query_driver::lane(xs[i])));
    }
}
pub struct Relay<O:IssuedOracle> {
    game:O, driver:Driver, fault:bool, rows:Vec<Row>, tokens:Vec<(usize,usize)>, cursor:Option<usize>,
}
impl<O:IssuedOracle> Relay<O> {
    pub closed spec fn oracle(&self)->O {self.game}
    pub open spec fn log(&self)->Log {self.oracle().log()}
    pub closed spec fn valid(&self)->bool {
        &&& self.fault==stopped(self.log())
        &&& forall|i:int| 0<=i<self.log().len()-1 ==> !((#[trigger] self.log()[i]).2 is Fault)
        &&& self.driver.valid()
        &&& self.game.consistent()
        &&& self.rows@==visible(self.log())
        &&& query_driver::unique_lanes(charged(self.log()))
        &&& accounted(&self.driver,charged(self.log()))
        &&& forall|i:int| 0<=i<self.log().len() ==> query_driver::fits(
            #[trigger] charged(self.log())[i],self.driver.epoch_limit(),self.driver.attempt_limit())
        &&& self.cursor==cursor(self.log())
        &&& query_driver::calls(charged(self.log()),Input::Prologue)==0
        &&& forall|ch:Input| #[trigger] query_driver::calls(charged(self.log()),ch)<=self.driver.queries(ch)
        &&& forall|ctx:usize,id:usize| #[trigger] self.tokens@.contains((ctx,id))==granted(self.log(),ctx,id)
    }
    pub closed spec fn schedule(&self)->query_driver::Snapshot {self.driver.snapshot()}

    pub closed spec fn limits(&self)->(nat,nat) {(self.driver.epoch_limit(),self.driver.attempt_limit())}
    pub proof fn resources(&self)
        requires self.valid(),
        ensures ({
            let calls=charged(self.log()); let (e,c)=self.limits();
            &&& forall|ch:Input| #[trigger] query_driver::calls(calls,ch)<=query_driver::cap(ch,e,c)
            &&& self.oracle().consistent()
            &&& forall|i:int| 0<=i<self.log().len()-1 ==> !((#[trigger] self.log()[i]).2 is Fault)
            &&& query_driver::unique_lanes(calls)
            &&& forall|i:int| 0<=i<calls.len() ==> query_driver::fits(#[trigger] calls[i],e,c)
            &&& calls.len()<=1+e+4*query_driver::client_cap(e,c)+3*e
        }),
    {
        let (e,c)=self.limits();let calls=charged(self.log());
        assert forall|ch:Input| #[trigger] query_driver::calls(calls,ch)<=query_driver::cap(ch,e,c) by {
            self.driver.channel_cap(ch);
        }
        query_driver::issued_budget(calls,e,c);
    }

    // Only this function can invoke the underlying game. The request receive
    // has no reply bytes. Its grant comes entirely from the pre-call history.
    fn invoke(&mut self,at:Call,arg:Payload)->(result:(Answer,Owner))
        requires old(self).valid(),!stopped(old(self).log()),at.channel==arg.port(),at.channel!=Input::Prologue,
            query_driver::fits(at,old(self).driver.epoch_limit(),old(self).driver.attempt_limit()),
            unseen(charged(old(self).log()),at), old(self).driver.spent(at.channel,query_driver::lane(at)),
            query_driver::calls(charged(old(self).log()),at.channel)<old(self).driver.queries(at.channel),
        ensures final(self).valid(),final(self).schedule()==old(self).schedule(),
            final(self).log()==old(self).log().push((at,arg,result.0)),
            result.1==match (arg,result.0) {
                (Payload::Receive(ct),Answer::Quiet)=>grant(visible(old(self).log()),at.context,ct@),
                _=>Owner::Missing,
            },
    {
        let ghost old_log=self.log();let ghost prior=self.tokens@;
        let out=self.game.call(at,&arg);
        self.fault=matches!(out,Answer::Fault);
        let owner=match (&arg,&out) {
            (Payload::Receive(v),Answer::Quiet)=>lookup(self.rows.as_slice(),at.context,v.as_slice()),
            _=>Owner::Missing,
        };
        if let Owner::One(id)=owner {self.tokens.push((at.context,id));}
        if matches!(arg,Payload::Issue(..)) && matches!(out,Answer::Ready(_)|Answer::Refused) {
            self.cursor=Some(at.context);
        }
        self.rows.push(record(at,&arg,&out));
        proof {
            let log=self.log();
            assert forall|i:int| 0<=i<log.len()-1 implies !((#[trigger] log[i]).2 is Fault) by {
                assert(log[i]==old_log[i]);
                if i==old_log.len()-1 {assert(old_log[i]==old_log.last());}
            }
            assert(log.drop_last() =~= old_log);
            assert(log.take(old_log.len() as int) =~= old_log);
            assert(self.rows@ =~= visible(log));
            assert(charged(log).drop_last() =~= charged(old_log));
            assert(charged(log).last()==at);
            assert(charged(log) =~= charged(old_log).push(at));
            let xs=charged(log);
            assert forall|i:int| 0<=i<xs.len() implies query_driver::fits(#[trigger] xs[i],self.driver.epoch_limit(),self.driver.attempt_limit()) by {
                if i<old_log.len() {assert(xs[i]==charged(old_log)[i]);}
            }
            assert forall|i:int| 0<=i<xs.len() implies self.driver.spent((#[trigger] xs[i]).channel,query_driver::lane(xs[i])) by {
                if i<old_log.len() {assert(xs[i]==charged(old_log)[i]);}
            }
            assert forall|i:int,j:int| 0<=i<j<xs.len() implies (#[trigger] xs[i]).channel!=(#[trigger] xs[j]).channel
                || query_driver::lane(xs[i])!=query_driver::lane(xs[j]) by {
                assert(xs[i]==charged(old_log)[i]);
                if j<old_log.len(){assert(xs[j]==charged(old_log)[j]);}
            }
            assert forall|ch:Input| #[trigger] query_driver::calls(charged(log),ch)<=self.driver.queries(ch) by {
                query_driver::submitted_count(charged(old_log),at,ch);
                assert(query_driver::calls(charged(old_log),ch)<=old(self).driver.queries(ch));
            }
            assert forall|ctx:usize,id:usize| #[trigger] self.tokens@.contains((ctx,id))==granted(log,ctx,id) by {
                if let Owner::One(a)=owner {
                    vstd::seq_lib::lemma_seq_contains_after_push(prior,(at.context,a),(ctx,id));
                }
                assert forall|i:int| 0<=i<old_log.len() implies
                    #[trigger] grants_at(log,i,ctx,id)==grants_at(old_log,i,ctx,id) by {
                    assert(log.take(i) =~= old_log.take(i));
                }
                assert(grants_at(log,old_log.len() as int,ctx,id)==(ctx==at.context && owner==Owner::One(id)));
                if granted(log,ctx,id) {
                    let i=choose|i:int| 0<=i<log.len() && #[trigger] grants_at(log,i,ctx,id);
                    if i<old_log.len(){assert(granted(old_log,ctx,id));}
                }
                if grants_at(log,old_log.len() as int,ctx,id) {assert(granted(log,ctx,id));}
                if granted(old_log,ctx,id) {
                    let i=choose|i:int| 0<=i<old_log.len() && #[trigger] grants_at(old_log,i,ctx,id);
                    assert(grants_at(log,i,ctx,id));
                }
            }
        }
        (out,owner)
    }

    fn local(&mut self,cmd:Command)->(a:Action)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).log()==old(self).log(),
            old(self).schedule().eval(cmd)==(final(self).schedule(),a),
    {
        let a=self.driver.step(cmd);
        proof {after_step(&self.driver,&old(self).driver,charged(self.log()));}
        a
    }

    pub fn new(game:O,epochs:usize,attempts:usize)->(r:Self)
        requires game.log().len()==0,game.consistent(),
        ensures r.valid(),r.log().len()==1,r.log()[0].0.channel==Input::Start,r.log()[0].1==Payload::Start,
    {
        let mut r=Self{game,driver:Driver::new(epochs,attempts),fault:false,rows:Vec::new(),tokens:Vec::new(),cursor:None};
        assert(r.rows@ =~= visible(r.log()));
        assert(charged(r.log()) =~= Seq::<Call>::empty());
        let a=r.driver.step(Command::Ask(Input::Start,0));
        let at=match a {Action::Forward(c)=>c,_=>{proof {query_driver::fresh_start(epochs,attempts);}unreachable!()}};
        let (out,_)=r.invoke(at,Payload::Start);
        let feedback=if matches!(out,Answer::Started){Feedback::Output}else{Feedback::Abandon};
        r.local(Command::Feedback(Input::Start,0,feedback)); r
    }

    // Context and Prologue in the old scheduler are book entries. Only one
    // c_new_context is submitted, with the retained cursor and wire challenge.
    pub fn issue(&mut self,ch:[u8;32])->(result:Option<(usize,Answer)>)
        requires old(self).valid(),
        ensures final(self).valid(),result.is_some()==(!stopped(old(self).log()) && admission(old(self).schedule())),match result {
            None=>final(self).log()==old(self).log(),
            Some((id,out))=>final(self).log()==old(self).log().push((
                Call{channel:Input::Context,context:id,session:0},Payload::Issue(cursor(old(self).log()),ch),out)),
        },
    {
        if self.fault {return None;}
        let id=match self.local(Command::Epoch){Action::Enrolled(id)=>id,_=>return None};
        let ghost schedule=self.schedule();
        let ghost prev=self.driver;
        let at=match self.driver.step(Command::Ask(Input::Context,id)){Action::Forward(c)=>c,_=>return None};
        proof {
            query_driver::submitted_address(schedule,at,id,Input::Context);
            after_step(&self.driver,&prev,charged(self.log()));
        }
        let (out,_)=self.invoke(at,Payload::Issue(self.cursor,ch));
        if matches!(out,Answer::Ready(_)) {
            self.local(Command::Feedback(Input::Context,id,Feedback::Output));
            self.local(Command::Ask(Input::Prologue,id));
            self.local(Command::Feedback(Input::Prologue,id,Feedback::Output));
        } else {self.local(Command::Feedback(Input::Context,id,Feedback::Abandon));}
        Some((id,out))
    }

    pub fn enroll(&mut self,ctx:usize)->(id:Option<usize>)
        requires old(self).valid(),ensures final(self).valid(),final(self).log()==old(self).log(),
            id==if stopped(old(self).log()) {None} else {match old(self).schedule().eval(Command::Attempt(ctx)).1 {Action::Enrolled(a)=>Some(a),_=>None}},
    {if self.fault {return None;} match self.local(Command::Attempt(ctx)){Action::Enrolled(a)=>Some(a),_=>None}}

    // The caller is the protected reduction. A response needs the owner
    // recognized on this context's earlier silent receive. The public host
    // sees only the projections its application driver actually writes.
    pub fn traffic(&mut self,id:usize,arg:Payload,owner:Option<usize>)->(r:Option<(Answer,Owner)>)
        requires old(self).valid(),
        ensures final(self).valid(),r.is_some()==permitted(old(self).schedule(),old(self).log(),id,arg,owner),match r {
            None=>final(self).log()==old(self).log(),
            Some((out,decision))=> {
                let at=final(self).log().last().0;
                &&& final(self).log()==old(self).log().push((at,arg,out))
                &&& at.channel==arg.port() && query_driver::lane(at)==id && query_driver::traffic(at.channel)
                &&& old(self).schedule().eval(Command::Ask(at.channel,id)).1==Action::Forward(at)
                &&& at.channel==Input::ResponderSend ==> (owner matches Some(a) && granted(old(self).log(),at.context,a))
                &&& decision==match (arg,out) {
                    (Payload::Receive(ct),Answer::Quiet)=>grant(visible(old(self).log()),at.context,ct@),
                    _=>Owner::Missing,
                }
            },
        },
    {
        if self.fault {return None;}
        let ch=arg.channel();
        if matches!(ch,Input::Start|Input::Context|Input::Prologue){return None;}
        if matches!(ch,Input::ResponderSend) {
            let a=match owner {Some(a)=>a,None=>return None};
            if !authorized(self.tokens.as_slice(),id,a){return None;}
        }
        let at=match self.driver.step(Command::Ask(ch,id)){Action::Forward(c)=>c,_=>return None};
        proof {
            query_driver::submitted_address(old(self).schedule(),at,id,ch);
            after_step(&self.driver,&old(self).driver,charged(self.log()));
        }
        let (out,decision)=self.invoke(at,arg);
        if !matches!(ch,Input::ResponderReceive) {
            let feedback=match (&out,ch) {
                (Answer::First(_),Input::InitiatorFirst)|(Answer::Finished,Input::InitiatorFinish)
                |(Answer::Protected(_),Input::ResponderFlight)|(Answer::Cipher(_),Input::InitiatorSend)
                |(Answer::Cipher(_),Input::ResponderSend)|(Answer::Receipt(_),Input::InitiatorReceive)=>Feedback::Output,
                (Answer::External(_),Input::ResponderFlight)=>Feedback::Leaked,
                _=>Feedback::Abandon,
            };
            self.local(Command::Feedback(ch,id,feedback));
        }
        Some((out,decision))
    }
}
}
