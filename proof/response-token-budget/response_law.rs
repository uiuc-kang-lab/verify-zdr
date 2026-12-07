//! Finite stopped response experiments on separately supplied conditional tickets.
//! The two call-throughs snapshot their own session, recorder and actual result.
//! The comparison reads a private delivery only as part of the environment's view.
use crate::{adaptive_law as law, paired_law, round_law::{self,Row}, weighted};
use crate::singleton::Support;
use committed_application as committed;
#[cfg(verus_keep_ghost)]
use committed::response_observation_bound as obs;
use confined_boundary::client::Primitives;
use handoff_calibration::response_deadline_record::DecisionRecord;
use issued_outputs::RawPort;
use owned_application as real;
use real::selected_producer::Selected;
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {

pub type Left<H> = real::response_cut_observer::Cut<H>;
pub type Right<K> = committed::response_cut_observer::Cut<K>;
pub type Position<S,C> = (S,Seq<C>);

/// The source also retains the deadline recorder, which is live across calls.
pub type SourceState<'p,'a,C,G,R,X,F,P> =
    (real::Sessions<'p,C,G,R,Selected<'a,X,F>,P>,real::Deadlines);
pub type TargetState<'p,C,G,R,K,P> = committed::Sessions<'p,C,G,R,K,P>;

pub ghost struct SourceTicket<H:real::Checkpoint,S> {
    start:Position<S,Left<H>>, end:Position<S,Left<H>>, cut:Left<H>, result:Option<real::Outcome>,
    enabled:bool, word:u16,
}

pub ghost struct WeightedTicket<K:committed::Checkpoint,S> {
    start:Position<S,Right<K>>, end:Position<S,Right<K>>, record:DecisionRecord<K>,
    word:u16, table:Seq<usize>, cap:u32, lengths:Seq<u32>,
}

pub open spec fn source_history<H:real::Checkpoint>(rows:Seq<Left<H>>)->Seq<Row> {
    rows.map(|_:int,c:Left<H>|obs::left(c))
}
pub open spec fn target_history<K:committed::Checkpoint>(rows:Seq<Right<K>>)->Seq<Row> {
    rows.map(|_:int,c:Right<K>|obs::right(c))
}

impl<H:real::Checkpoint,S> SourceTicket<H,S> {
    pub closed spec fn start(self)->Position<S,Left<H>> {self.start}
    pub closed spec fn end(self)->Position<S,Left<H>> {self.end}
    pub closed spec fn cut(self)->Left<H> {self.cut}
    pub closed spec fn result(self)->Option<real::Outcome> {self.result}
    pub closed spec fn enabled(self)->bool {self.enabled}
    pub closed spec fn word(self)->u16 {self.word}
    pub open spec fn sound<C:Primitives>(self)->bool {
        let c=self.cut();
        &&& self.end().1==self.start().1.push(c)
        &&& c.valid::<C>() && c.count==Some(4usize)
        &&& c.initial_header()==(self.result()==Some(real::Outcome::Published))
        &&& c.bytes.len()==(if c.initial_header(){4nat}else{0nat})
    }
}

impl<K:committed::Checkpoint,S> WeightedTicket<K,S> {
    pub closed spec fn start(self)->Position<S,Right<K>> {self.start}
    pub closed spec fn end(self)->Position<S,Right<K>> {self.end}
    pub closed spec fn record(self)->DecisionRecord<K> {self.record}
    pub closed spec fn word(self)->u16 {self.word}
    pub closed spec fn policy(self)->(Seq<usize>,u32,Seq<u32>) {(self.table,self.cap,self.lengths)}
    pub open spec fn sound<C:Primitives>(self,p:&weighted::Policy)->bool {
        let d=self.record();let c=d.cut();
        &&& self.policy()==(p.tickets(),p.cap(),p.support().lengths())
        &&& d.valid::<C>() && c.count==Some(4usize) && d.cap()==p.cap()
        &&& d.before()==self.start().1 && self.end().1==d.before().push(c)
        &&& d.decision().body()==Some(p.support().lengths()[p.chosen(self.word()) as int])
        &&& c.bytes==(if d.result()==Some(committed::Outcome::Published) {
            crate::full_record::header(p.support().lengths()[p.chosen(self.word()) as int])
        } else {Seq::empty()})
    }
}

/// Both snapshots contain the actual Sessions value. No private observation is
/// returned to a public sizing policy.
pub fn source_ticket<'p,'a,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,
    P:real::PrivatePort<Selected<'a,X,F>>>(
    app:&mut real::Sessions<'p,C,G,R,Selected<'a,X,F>,P>,
    journal:&mut real::response_cut_observer::Journal<Selected<'a,X,F>>,socket:usize,enabled:bool,
    poll:Option<usize>,deadlines:&mut real::Deadlines,support:&Support,cap:u32,word:u16,
)->(out:(Option<real::Outcome>,Vec<u8>,bool,Ghost<SourceTicket<Selected<'a,X,F>,SourceState<'p,'a,C,G,R,X,F,P>>>))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(socket).is_some(),support.valid(),
        old(app).seats()[socket as int].account()->Active_0.order().ep().response==cap,
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let t=out.3@;
        &&& t.sound::<C>() && t.start()==((*old(app),*old(deadlines)),old(journal).rows())
        &&& t.end()==((*final(app),*final(deadlines)),final(journal).rows())
        &&& t.enabled()==enabled && t.word()==word && t.result()==out.0 && round_law::returned(obs::left(t.cut()),socket,out.1@,poll,out.2)
    }),
{
    let ghost start=((*app,*deadlines),journal.rows());
    let (result,bytes,delivered)=crate::full_record::real_sample(
        app,journal,socket,enabled,poll,deadlines,support,cap,word);
    let ghost cut=journal.rows().last();
    let ghost t=SourceTicket{start,end:((*app,*deadlines),journal.rows()),cut,result,enabled,word};
    (result,bytes,delivered,Ghost(t))
}

pub fn weighted_ticket<'p,C:Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>>(
    app:&mut committed::Sessions<'p,C,G,R,K,P>,journal:&mut committed::response_cut_observer::Journal<K>,
    socket:usize,enabled:bool,poll:Option<usize>,p:&weighted::Policy,word:u16,
)->(out:(Option<committed::Outcome>,Vec<u8>,bool,Ghost<WeightedTicket<K,TargetState<'p,C,G,R,K,P>>>))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(socket).is_some(),
        old(app).seats()[socket as int].account()->Active_0.order().ep().response==p.cap(),
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let t=out.3@;
        &&& t.sound::<C>(p) && t.word()==word && t.start()==(*old(app),old(journal).rows())
        &&& t.end()==(*final(app),final(journal).rows())
        &&& t.record().result()==out.0 && out.0.is_some()==enabled && t.record().decision().socket()==socket
        &&& round_law::returned(obs::right(t.record().cut()),socket,out.1@,poll,out.2)
    }),
{
    let ghost start=(*app,journal.rows());
    let (result,bytes,delivered,Ghost(record))=weighted::committed_sample(
        app,journal,socket,enabled,poll,p,word);
    let ghost t=WeightedTicket{start,end:(*app,journal.rows()),record,word,
        cap:p.cap(),table:p.tickets(),lengths:p.support().lengths()};
    (result,bytes,delivered,Ghost(t))
}

/// None marks a censored invocation. Its possible terminal disposition may
/// depend on the hidden state. It supplies no row and incurs the full suffix.
pub type Evidence<A,E> = spec_fn(A,Seq<Row>)->Seq<(A,Option<E>)>;
pub type Source<H,S> = Evidence<Position<S,Left<H>>,SourceTicket<H,S>>;
pub type Target<K,S> = Evidence<Position<S,Right<K>>,WeightedTicket<K,S>>;

pub open spec fn source_law<H:real::Checkpoint,S>(data:Source<H,S>)->law::Tickets<Position<S,Left<H>>,Row> {
    |a:Position<S,Left<H>>,h:Seq<Row>| data(a,h).map(
        |_:int,e:(Position<S,Left<H>>,Option<SourceTicket<H,S>>)| (e.0,match e.1 {
            None=>None, Some(t)=>Some(obs::left(t.cut())),
        }))
}
pub open spec fn target_law<K:committed::Checkpoint,S>(data:Target<K,S>)->law::Tickets<Position<S,Right<K>>,Row> {
    |a:Position<S,Right<K>>,h:Seq<Row>| data(a,h).map(
        |_:int,e:(Position<S,Right<K>>,Option<WeightedTicket<K,S>>)| (e.0,match e.1 {
            None=>None, Some(t)=>Some(obs::right(t.record().cut())),
        }))
}

pub type Wire = Option<(usize,usize,Seq<u8>)>;

/// Each arm uses its own fresh ticket index. Public controls depend only on
/// prior returned wire observations. Its private port may use its own full
/// joint history to select a different address on the very same round.
pub ghost struct Schedule {
    pub send:spec_fn(Seq<Wire>,nat)->(usize,bool,u16),
    pub poll:spec_fn(Seq<Row>,nat)->Option<usize>,
}
pub open spec fn public_history(h:Seq<Row>)->Seq<Wire> {h.map(|_:int,x:Row|x.0)}

pub open spec fn source_kernel<C:Primitives,H:real::Checkpoint,S>(data:Source<H,S>,plan:Schedule,n:nat)->bool {
    forall|s:Position<S,Left<H>>,h:Seq<Row>| {
        let xs=#[trigger] data(s,h);
        &&& xs.len()==n
        &&& forall|i:int|0<=i<xs.len() ==> ((#[trigger] xs[i]).1 matches Some(t) ==> (
            t.sound::<C>() && t.start()==s && t.end()==xs[i].0 && source_history(s.1)==h
            && (t.cut().socket,t.enabled(),t.word())==(plan.send)(public_history(h),i as nat)
            && t.cut().poll==(plan.poll)(h,i as nat)))
    }
}
pub open spec fn target_kernel<C:Primitives,K:committed::Checkpoint,S>(data:Target<K,S>,p:&weighted::Policy,plan:Schedule,n:nat)->bool {
    forall|s:Position<S,Right<K>>,h:Seq<Row>| {
        let xs=#[trigger] data(s,h);
        &&& xs.len()==n
        &&& forall|i:int|0<=i<xs.len() ==> ((#[trigger] xs[i]).1 matches Some(t) ==> (
            t.sound::<C>(p) && t.start()==s && t.end()==xs[i].0 && target_history(s.1)==h
            && (t.record().decision().socket(),t.record().result().is_some(),t.word())==(plan.send)(public_history(h),i as nat)
            && t.record().cut().poll==(plan.poll)(h,i as nat)))
    }
}

/// A returned edge extends the full, separately held journal prefix by the
/// exact wire/private row used at the next recursive decision.
pub proof fn source_edge<C:Primitives,H:real::Checkpoint,S>(data:Source<H,S>,plan:Schedule,n:nat,
    s:Position<S,Left<H>>,h:Seq<Row>,i:int)
    requires source_kernel::<C,H,S>(data,plan,n),0<=i<n,
    ensures ({
        let e=data(s,h)[i];let vote=source_law(data)(s,h)[i];
        &&& e.1.is_none()==vote.1.is_none() && e.0==vote.0
        &&& e.1 matches Some(t) ==> (t.sound::<C>() && t.start()==s && t.end()==vote.0
            && vote.1==Some(obs::left(t.cut())) && source_history(vote.0.1)==h.push(vote.1.unwrap()))
    }),
{
    let xs=data(s,h);
    if let Some(t)=xs[i].1 {
        let c=t.cut();
        assert(t.end().1==s.1.push(c));
        assert(source_history(t.end().1) =~= source_history(s.1).push(obs::left(c)));
    }
}

pub proof fn target_edge<C:Primitives,K:committed::Checkpoint,S>(data:Target<K,S>,p:&weighted::Policy,plan:Schedule,n:nat,
    s:Position<S,Right<K>>,h:Seq<Row>,i:int)
    requires target_kernel::<C,K,S>(data,p,plan,n),0<=i<n,
    ensures ({
        let e=data(s,h)[i];let vote=target_law(data)(s,h)[i];
        &&& e.1.is_none()==vote.1.is_none() && e.0==vote.0
        &&& e.1 matches Some(t) ==> (t.sound::<C>(p) && t.start()==s && t.end()==vote.0
            && vote.1==Some(obs::right(t.record().cut())) && target_history(vote.0.1)==h.push(vote.1.unwrap()))
    }),
{
    let xs=data(s,h);
    if let Some(t)=xs[i].1 {
        let c=t.record().cut();
        assert(t.end().1==s.1.push(c));
        assert(target_history(t.end().1) =~= target_history(s.1).push(obs::right(c)));
    }
}

/// Each declared ticket has one unit of conditional mass. Application to a
/// deployment requires its initial reachable states, continuously held session
/// and journal on every resolved edge, accurate multiplicities for all provider,
/// scheduler and policy draws, and counted censorship. A fixed public table
/// restricts the choice; uniformity of the supplied words is a separate premise.
pub proof fn compare<C:Primitives,H:real::Checkpoint,K:committed::Checkpoint,S,T>(
    source:Source<H,S>,target:Target<K,T>,p:&weighted::Policy,plan:Schedule,
    left:Position<S,Left<H>>,right:Position<T,Right<K>>,h:Seq<Row>,n:nat,d:nat,
    stop:law::Test<Row>,test:law::Test<Row>,lm:law::Missing<Position<S,Left<H>>,Row>,
    rm:law::Missing<Position<T,Right<K>>,Row>,
)
    requires n>0,source_kernel::<C,H,S>(source,plan,n),target_kernel::<C,K,T>(target,p,plan,n),
        source_history(left.1)==h,target_history(right.1)==h,
    ensures ({
        let l=source_law(source);let r=target_law(target);
        let x=law::votes(l,left,stop,test,lm,h,n,d);let y=law::votes(r,right,stop,test,rm,h,n,d);
        let z=law::charge(paired_law::couple(l,r),left,right,stop,h,n,d);
        &&& x<=y+z && y<=x+z && z<=law::volume(n,d)
    }),
{
    let l=source_law(source);let r=target_law(target);
    assert forall|s:Position<S,Left<H>>,h:Seq<Row>| #[trigger] l(s,h).len()==n by {
        assert(source(s,h).len()==n);
    }
    assert forall|s:Position<T,Right<K>>,h:Seq<Row>| #[trigger] r(s,h).len()==n by {
        assert(target(s,h).len()==n);
    }
    paired_law::compare(l,r,left,right,stop,test,lm,rm,h,n,d);
}

}
