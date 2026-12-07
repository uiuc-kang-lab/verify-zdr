//! Publication of a completed application call on the two interfaces of a mixed local round.
use super::*;
#[cfg(verus_keep_ghost)]
use crate::stopped_response_game as game;
use crate::interleaved_game::{self as mg,Plan,PacketDevice};
use handoff_calibration::{response_deadline_record as call,response_header_calibration as sizes,header_deadline};
#[cfg(verus_keep_ghost)]
use handoff_calibration::stopped_response_composition::{Classified,Evidence,Cause};
use owned_application as real;
use committed_application as ideal;
#[cfg(verus_keep_ghost)]
use ideal::response_observation_bound as obs;
use confined_boundary::client;
use issued_outputs::RawPort;
use run_custody::ApplicationRoute;
use real::causal_sizing::Decision;
use real::response_cut_observer::{Cut as Left,Journal as RJ};
use ideal::response_cut_observer::{Cut as Right,Journal as CJ};

verus! {

pub enum Public<X=()> { Response(usize,usize,Seq<u8>), Other(X), Idle }
pub type Delivered = Option<(Address,nat,Seq<u8>)>;

pub ghost struct Receiver { pub poll:Option<usize>, pub registration:Option<(Address,nat)> }

pub open spec fn left_delivery<H:real::Checkpoint>(c:Left<H>)->Delivered {
    match c.reply {Some(r)=>Some(((r.order().ep().attempt,r.order().ep().context),
                                  r.order().home(),r.response().produced().bytes())), None=>None}
}
pub open spec fn right_delivery<K:ideal::Checkpoint>(c:Right<K>)->Delivered {
    match c.reply {Some(r)=>Some(((r.order().ep().attempt,r.order().ep().context),
                                  r.order().home(),r.response().produced().bytes())), None=>None}
}
pub open spec fn notifications(d:Delivered)->Seq<PrivateReply> {
    match d {Some((a,_,bytes))=>seq![PrivateReply{address:a,reply:Reply::Record(bytes)}], None=>Seq::empty()}
}
pub open spec fn known(o:Receiver,d:Delivered)->bool {
    match d {Some((a,h,_))=>o.registration==Some((a,h)),None=>true}
}
pub open spec fn lens<X>(o:Receiver)->game::Projection<Public<X>> {
    game::Projection{
        sample:|_,r:Round<Public<X>>| r.public is Response,
        wire:|_,_,p:Public<X>| match p {Public::Response(s,n,b)=>Some((s,n,b)),_=>None},
        private:|_,r:Round<Public<X>>| (o.poll,if r.private.len()==1 {
            match (o.registration,r.private[0].reply) {
                (Some((a,h)),Reply::Record(b)) if r.private[0].address==a =>Some((h,b)),_=>None,
            }
        }else{None}),
    }
}

pub open spec fn capture<X>(signal:Bytes,s:usize,n:usize,b:Seq<u8>,d:Delivered)->Round<Public<X>> {
    Round{signal,public:Public::Response(s,n,b),private:notifications(d)}
}
pub proof fn decoded<X>(o:Receiver,signal:Bytes,s:usize,n:usize,b:Seq<u8>,d:Delivered)
    requires known(o,d),
    ensures ({let r=capture::<X>(signal,s,n,b,d);let p=lens::<X>(o);
        &&& (p.wire)(Seq::empty(),signal,r.public)==Some((s,n,b))
        &&& (p.private)(Seq::empty(),r)==(o.poll,match d{Some((_,h,v))=>Some((h,v)),None=>None})
    }),
{match d {Some(_)=>{},None=>{}}}

pub struct RealReturn<H:real::Checkpoint> {
    journal:RJ<H>, bytes:Vec<u8>, delivered:bool, row:Ghost<Round<Public>>, receiver:Ghost<Receiver>, cap:u32, socket:usize, published:bool,
}
pub struct CommittedReturn<K:ideal::Checkpoint> {
    journal:CJ<K>, bytes:Vec<u8>, delivered:bool, row:Ghost<Round<Public>>, receiver:Ghost<Receiver>,
    record:Ghost<call::DecisionRecord<K>>,
}

impl<H:real::Checkpoint> RealReturn<H> {
    pub fn public_bytes(&self)->(b:&[u8]) ensures b@==self.data(), {self.bytes.as_slice()}
    pub fn private_delivered(&self)->(b:bool) ensures b==self.delivered(), {self.delivered}
    pub closed spec fn journal(&self)->RJ<H>{self.journal}
    pub closed spec fn data(&self)->Seq<u8>{self.bytes@}
    pub closed spec fn delivered(&self)->bool{self.delivered}
    pub closed spec fn row(&self)->Round<Public>{self.row@}
    pub closed spec fn receiver(&self)->Receiver{self.receiver@}
    pub closed spec fn cap(&self)->u32{self.cap}
    pub closed spec fn socket(&self)->usize{self.socket}
    pub closed spec fn published(&self)->bool{self.published}
    pub open spec fn valid<C:client::Primitives>(&self)->bool {
        let c=self.journal().rows().last();let r=self.row();
        &&& self.journal().valid::<C>() && self.journal().rows().len()==1 && c.count.is_some()
        &&& r==capture(r.signal,c.socket,c.count.unwrap(),self.data(),left_delivery(c))
        &&& self.receiver().poll==c.poll && self.data()==c.bytes && self.delivered()==c.reply.is_some()
        &&& c.initial_header()==self.published() && self.socket()==c.socket
        &&& c.initial_header() ==> sizes::positive::<C,H>(c,c.socket,self.cap())
    }
}

impl<K:ideal::Checkpoint> CommittedReturn<K> {
    pub fn public_bytes(&self)->(b:&[u8]) ensures b@==self.data(), {self.bytes.as_slice()}
    pub fn private_delivered(&self)->(b:bool) ensures b==self.delivered(), {self.delivered}
    pub closed spec fn journal(&self)->CJ<K>{self.journal}
    pub closed spec fn data(&self)->Seq<u8>{self.bytes@}
    pub closed spec fn delivered(&self)->bool{self.delivered}
    pub closed spec fn row(&self)->Round<Public>{self.row@}
    pub closed spec fn receiver(&self)->Receiver{self.receiver@}
    pub closed spec fn record(&self)->call::DecisionRecord<K>{self.record@}
    pub open spec fn valid<C:client::Primitives>(&self)->bool {
        let rec=self.record();let c=rec.cut();let r=self.row();
        &&& rec.valid::<C>() && rec.before()==Seq::<Right<K>>::empty()
        &&& self.journal().valid::<C>() && self.journal().rows()==seq![c]
        &&& r==capture(r.signal,c.socket,c.count.unwrap(),self.data(),right_delivery(c))
        &&& self.receiver().poll==c.poll && self.data()==c.bytes && self.delivered()==c.reply.is_some()
    }
}

pub open spec fn real_registration<T:real::Checkpoint,P:real::PrivatePort<T>>(seats:Seq<real::Seat<P,T>>,poll:Option<usize>)->Receiver {
    let registration=match poll {
        Some(s) if s<seats.len() && seats[s as int].account() is Active =>{
            let o=seats[s as int].account()->Active_0.order();
            Some(((o.ep().attempt,o.ep().context),seats[s as int].home()))
        },
        _=>None,
    };
    Receiver{poll,registration}
}

pub open spec fn committed_registration<T:ideal::Checkpoint,P:ideal::PrivatePort<T>>(seats:Seq<ideal::Seat<P,T>>,poll:Option<usize>)->Receiver {
    let registration=match poll {
        Some(s) if s<seats.len() && seats[s as int].account() is Active =>{
            let o=seats[s as int].account()->Active_0.order();
            Some(((o.ep().attempt,o.ep().context),seats[s as int].home()))
        },
        _=>None,
    };
    Receiver{poll,registration}
}

pub fn real_call<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:real::Checkpoint,P:real::PrivatePort<H>>(
    app:&mut real::Sessions<'p,C,G,R,H,P>, enabled:bool, decision:&Decision, deadlines:&mut real::Deadlines,
    count:usize,poll:Option<usize>,signal:&[u8],cap:u32,
)->(out:RealReturn<H>)
    requires old(app).valid(),old(app).pending(decision.socket()).is_some(),0<count<=4,
        cap==old(app).seats()[decision.socket() as int].account()->Active_0.order().ep().response,
    ensures out.valid::<C>(),final(app).valid(),out.row().signal==signal@,
        out.receiver()==real_registration(old(app).seats(),poll),out.cap()==cap,out.socket()==decision.socket(),
        out.journal().rows().last().count==Some(count),
{
    let ghost owner=real_registration(app.seats(),poll);
    let mut j=RJ::new();
    let (result,bytes,delivered,Ghost(c))=call::real_round(app,&mut j,enabled,decision,deadlines,count,poll);
    let published=matches!(result,Some(real::Outcome::Published));
    let ghost row=capture(signal@,decision.socket(),count,bytes@,left_delivery(c));
    RealReturn{journal:j,bytes,delivered,row:Ghost(row),receiver:Ghost(owner),cap,socket:decision.address(),published}
}

pub fn committed_call<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,K:ideal::Checkpoint,P:ideal::PrivatePort<K>>(
    app:&mut ideal::Sessions<'p,C,G,R,K,P>, enabled:bool, decision:&Decision,count:usize,poll:Option<usize>,signal:&[u8],
)->(out:CommittedReturn<K>)
    requires old(app).valid(),old(app).pending(decision.socket()).is_some(),0<count<=4,
    ensures out.valid::<C>(),final(app).valid(),out.row().signal==signal@,out.record().decision()==*decision,
        out.receiver()==committed_registration(old(app).seats(),poll),out.record().cut().count==Some(count),
{
    let ghost owner=committed_registration(app.seats(),poll);
    let mut j=CJ::new();
    let (_,bytes,delivered,Ghost(rec))=call::committed_round(app,&mut j,enabled,decision,count,poll);
    let ghost row=capture(signal@,decision.socket(),count,bytes@,right_delivery(rec.cut()));
    assert(j.rows() =~= seq![rec.cut()]);
    CommittedReturn{journal:j,bytes,delivered,row:Ghost(row),receiver:Ghost(owner),record:Ghost(rec)}
}

// The stock joint round carries (attempt, context), while the application journal
// carries the enrolled private home. Missing registration cannot erase the actual
// private return from a full joint history, or qualify it under another receiver.
pub open spec fn aligned<H:real::Checkpoint,K:ideal::Checkpoint>(a:RealReturn<H>,b:CommittedReturn<K>)->bool {
    let l=left_delivery(a.journal().rows().last());let r=right_delivery(b.record().cut());
    &&& a.receiver().poll==b.receiver().poll
    &&& known(a.receiver(),l) && known(b.receiver(),r) && known(a.receiver(),r)
}
pub proof fn quiet<C:client::Primitives,H:real::Checkpoint,K:ideal::Checkpoint>(a:RealReturn<H>,b:CommittedReturn<K>)
    requires a.valid::<C>(),b.valid::<C>(),a.receiver().poll==b.receiver().poll,
    ensures !a.delivered() && !b.delivered() ==> aligned(a,b),
        a.receiver().poll.is_none() ==> !a.delivered() && !b.delivered() && aligned(a,b),
{}

pub ghost struct Finding<H:real::Checkpoint,K:ideal::Checkpoint> {
    source:RealReturn<H>,committed:CommittedReturn<K>,attempt:Option<header_deadline::Attempt>,
}
impl<H:real::Checkpoint,K:ideal::Checkpoint> Finding<H,K> {
    pub closed spec fn source(self)->RealReturn<H>{self.source}
    pub closed spec fn committed(self)->CommittedReturn<K>{self.committed}
    pub closed spec fn classified(self)->Classified<H,K> {
        let trial=obs::Trial{a:self.source.journal(),b:self.committed.journal()};
        let evidence=match self.attempt {
            Some(a)=>seq![Some(Evidence{record:self.committed.record(),attempt:a})],None=>Seq::empty()
        };
        Classified{trial,evidence}
    }
    pub open spec fn attached(self)->Option<Classified<H,K>> {
        attachment(self.source(),self.committed(),self.classified())
    }
}

pub fn classify<C:client::Primitives,H:real::Checkpoint,K:ideal::Checkpoint>(
    a:&RealReturn<H>,b:&CommittedReturn<K>,
)->(out:Ghost<Finding<H,K>>)
    requires a.valid::<C>(),b.valid::<C>(),
    ensures out@.source()==*a && out@.committed()==*b,
        out@.classified().trial.a==a.journal() && out@.classified().trial.b==b.journal(),
        a.published() && a.socket()==b.record().decision().socket() && a.cap()==b.record().cap()
            && a.journal().rows().last().count==b.record().cut().count ==> out@.classified().covered::<C>(0),
{
    let ghost l=a.journal.rows().last();let ghost r=b.record@;
    if a.published {
        let Ghost(attempt)=sizes::represent::<H,C>(a.bytes.as_slice(),a.socket,a.cap,Ghost(l));
        let ghost result=Finding{source:*a,committed:*b,attempt:Some(attempt)};
        assert(a.journal.rows()[0]==l && b.journal.rows()[0]==r.cut());
        assert(b.journal.rows().take(0) =~= r.before());
        Ghost(result)
    }else{Ghost(Finding{source:*a,committed:*b,attempt:None})}
}

pub open spec fn attachment<H:real::Checkpoint,K:ideal::Checkpoint>(a:RealReturn<H>,b:CommittedReturn<K>,s:Classified<H,K>)
    ->Option<Classified<H,K>> {
    if aligned(a,b) {Some(s)} else {None}
}

pub proof fn prior_unobserved<X>(past:History<Public<X>>,o:Receiver)
    requires forall|i:int| 0<=i<past.len() ==> !(#[trigger] past[i].public is Response),
    ensures game::projected(past,lens(o))==Seq::<obs::View>::empty(),
    decreases past.len(),
{
    if past.len()>0 {
        assert forall|i:int| 0<=i<past.drop_last().len() implies !(#[trigger] past.drop_last()[i].public is Response)
            by {assert(past.drop_last()[i]==past[i]);}
        prior_unobserved(past.drop_last(),o);
        assert(!(past[past.len() as int-1].public is Response));
    }
}
proof fn extended_common<P>(past:History<P>,a:Round<P>,b:Round<P>)
    requires a!=b,
    ensures game::common(past.push(a),past.push(b))==past.len(),
{
    let l=past.push(a); let r=past.push(b); game::common_prefix(l,r);
    let i=game::common(l,r) as int;
    if i<past.len() {assert(l[i]==past[i] && r[i]==past[i]);}
    if i>past.len() {assert(l.take(i)[past.len() as int]==a && r.take(i)[past.len() as int]==b);}
}

pub open spec fn left_row<X,H:real::Checkpoint>(a:RealReturn<H>)->Round<Public<X>> {
    let c=a.journal().rows().last();capture(a.row().signal,c.socket,c.count.unwrap(),a.data(),left_delivery(c))
}
pub open spec fn right_row<X,K:ideal::Checkpoint>(b:CommittedReturn<K>)->Round<Public<X>> {
    let c=b.record().cut();capture(b.row().signal,c.socket,c.count.unwrap(),b.data(),right_delivery(c))
}

pub proof fn first<C:client::Primitives,H:real::Checkpoint,K:ideal::Checkpoint,X>(
    past:History<Public<X>>,a:RealReturn<H>,b:CommittedReturn<K>,s:Classified<H,K>,
)
    requires a.valid::<C>(),b.valid::<C>(),s.trial.a==a.journal() && s.trial.b==b.journal(),
        forall|i:int| 0<=i<past.len() ==> !(#[trigger] past[i].public is Response),
        a.row().signal==b.row().signal,
    ensures ({
        let o=a.receiver();let l=past.push(left_row::<X,H>(a));let r=past.push(right_row::<X,K>(b));
        let t=game::first_response_kind::<C,H,K,Public<X>>(l,r,lens(o),s,game::Orientation::RealFirst);
        &&& aligned(a,b) ==> game::projected(l,lens(o))==s.lv() && game::projected(r,lens(o))==s.rv()
        &&& aligned(a,b) && (s.cause::<C>()==Cause::WrongOffer || s.cause::<C>()==Cause::MatchedEmpty) ==>
            t==game::category(s.cause::<C>()) && game::common(l,r)==past.len()
        &&& !aligned(a,b) && l!=r ==> game::row_kind(l,r,lens(o),None)==game::Category::Residual
    }),
{
    let o=a.receiver();let l=past.push(left_row::<X,H>(a));let r=past.push(right_row::<X,K>(b));
    let x=a.journal().rows()[0]; let y=b.record().cut();
    prior_unobserved(past,o);
    assert(l.drop_last() =~= past && r.drop_last() =~= past);
    if aligned(a,b) {
        decoded::<X>(o,a.row().signal,x.socket,x.count.unwrap(),x.bytes,left_delivery(x));
        decoded::<X>(o,b.row().signal,y.socket,y.count.unwrap(),y.bytes,right_delivery(y));
        assert(a.journal().rows().last()==x && b.journal().rows()[0]==y);
        assert(s.lv() =~= seq![obs::left(x)]);assert(s.rv() =~= seq![obs::right(y)]);
        assert(game::projected(l,lens(o)) =~= s.lv());
        assert(game::projected(r,lens(o)) =~= s.rv());
        handoff_calibration::stopped_response_composition::first_event::<C,H,K>(s);
        if s.cause::<C>()==Cause::WrongOffer || s.cause::<C>()==Cause::MatchedEmpty {
            assert(x.bytes!=y.bytes);
            assert(left_row::<X,H>(a).public!=right_row::<X,K>(b).public);
            extended_common(past,left_row::<X,H>(a),right_row::<X,K>(b));
            assert(l.take(past.len() as int+1) =~= l && r.take(past.len() as int+1) =~= r);
        }
    }
}


// Lift a genuine responder without changing its transitions, timing-bearing reply,
// custody or accounting. The response collector adds only a disjoint tag.
pub struct Lift<P:PublicPort> { inner:P }
impl<P:PublicPort> Lift<P> {
    pub fn new(inner:P)->(v:Self) ensures v.state()==inner.state(),v.calls()==inner.calls(),{Self{inner}}
}
impl<P:PublicPort> PublicPort for Lift<P> {
    type State=P::State;
    type Command=P::Command;
    type Reply=Public<P::Reply>;
    closed spec fn state(&self)->P::State{ self.inner.state() }
    closed spec fn calls(&self)->nat{ self.inner.calls() }
    open spec fn transition(s:P::State,q:P::Command)->(P::State,Self::Reply){
        let (n,v)=P::transition(s,q);(n,Public::Other(v))
    }
    fn dispatch(&mut self,q:P::Command)->(v:Self::Reply) { Public::Other(self.inner.dispatch(q)) }
}

// This local packet-game operation publishes a return that was already computed.
// The protected continuation holds true private replies. It is not a simulator input.
pub type Held<X> = Option<(Public<X>,Seq<PrivateReply>)>;
pub open spec fn delivery_plan<P:PublicPort,G:PacketDevice>()->mg::PlanStep<Lift<P>,G,Held<V<P>>,(),(),(),()> {
    |m:Held<V<P>>,_u:(),_a:(),_d:()| match m {
        Some((p,private))=>Plan::Local((None,p,private)),
        None=>Plan::Local((None,Public::Idle,Seq::empty())),
    }
}
pub open spec fn delivery<P:PublicPort,G:PacketDevice>(notify:Notify<Lift<P>>)->Mixed<Lift<P>,mg::GameLocal<G,Held<V<P>>>,(),(),()> {
    mg::game::<Lift<P>,G,Held<V<P>>,(),(),(),()>(notify,|m,_,_|m,delivery_plan::<P,G>(),
        |_,_|(None,Public::Idle,Seq::empty()))
}
pub open spec fn actual<P:PublicPort,G:PacketDevice>(
    notify:Notify<Lift<P>>,past:History<Public<V<P>>>,r:Round<Public<V<P>>>,p:R<P>,g:mg::GS<G>,pc:nat,gc:nat,
)->(State<Lift<P>,mg::GameLocal<G,Held<V<P>>>>,Round<Public<V<P>>>) {
    let state=(p,(Some((r.public,r.private)),g,gc),pc);
    advance(delivery::<P,G>(notify),|_,_| Action::Application(()),state,past,((),r.signal),())
}
proof fn mixed_return<P:PublicPort,G:PacketDevice>(
    notify:Notify<Lift<P>>,past:History<Public<V<P>>>,r:Round<Public<V<P>>>,p:R<P>,g:mg::GS<G>,pc:nat,gc:nat,
)
    ensures actual::<P,G>(notify,past,r,p,g,pc,gc)==((p,(None,g,gc),pc),r),
{}

// Construct the attribution from the real calls, their retained journals, and the
// pre-call registration. The caller cannot supply a projection, return, or cause.
pub fn observe<C:client::Primitives,H:real::Checkpoint,K:ideal::Checkpoint,P:PublicPort,G:PacketDevice>(
    a:&RealReturn<H>,b:&CommittedReturn<K>,Ghost(past):Ghost<History<Public<V<P>>>>,
    Ghost(notify):Ghost<Notify<Lift<P>>>,Ghost(registries):Ghost<(R<P>,R<P>)>,
    Ghost(games):Ghost<(mg::GS<G>,mg::GS<G>)>,Ghost(counts):Ghost<((nat,nat),(nat,nat))>,
)->(e:Ghost<Finding<H,K>>)
    requires a.valid::<C>(),b.valid::<C>(),a.row().signal==b.row().signal,
        forall|i:int| 0<=i<past.len() ==> !(#[trigger] past[i].public is Response),
    ensures ({
        let s=e@.classified();let o=a.receiver();
        let x=actual::<P,G>(notify,past,left_row::<V<P>,H>(*a),registries.0,games.0,counts.0.0,counts.0.1);
        let y=actual::<P,G>(notify,past,right_row::<V<P>,K>(*b),registries.1,games.1,counts.1.0,counts.1.1);
        let l=past.push(x.1);let r=past.push(y.1);
        let z=match e@.attached() {Some(v)=>Some(game::evidence::<C,H,K>(v,game::Orientation::RealFirst)),None=>None};
        let tag=game::row_kind(l,r,lens(o),z);
        &&& x.0==(registries.0,(None,games.0,counts.0.1),counts.0.0)
        &&& y.0==(registries.1,(None,games.1,counts.1.1),counts.1.0)
        &&& s.trial.a==a.journal() && s.trial.b==b.journal() && e@.attached()==attachment(*a,*b,s)
        &&& a.published() && a.socket()==b.record().decision().socket() && a.cap()==b.record().cap()
            && a.journal().rows().last().count==b.record().cut().count ==> s.covered::<C>(0)
        &&& e@.attached().is_some() ==> game::projected(l,lens(o))==s.lv() && game::projected(r,lens(o))==s.rv()
        &&& a.receiver().poll==b.receiver().poll && !a.delivered() && !b.delivered() ==> e@.attached().is_some()
        &&& e@.attached().is_some() && (s.cause::<C>()==Cause::WrongOffer || s.cause::<C>()==Cause::MatchedEmpty)
            ==> tag==game::category(s.cause::<C>()) && game::common(l,r)==past.len()
        &&& e@.attached().is_none() && l!=r ==> tag==game::Category::Residual
    }),
{
    let Ghost(collect)=classify::<C,H,K>(a,b);
    let ghost s=collect.classified();
    proof {
        first::<C,H,K,V<P>>(past,*a,*b,s);
        mixed_return::<P,G>(notify,past,left_row::<V<P>,H>(*a),registries.0,games.0,counts.0.0,counts.0.1);
        mixed_return::<P,G>(notify,past,right_row::<V<P>,K>(*b),registries.1,games.1,counts.1.0,counts.1.1);
        if a.receiver().poll==b.receiver().poll {quiet::<C,H,K>(*a,*b);}
    }
    Ghost(collect)
}

}
