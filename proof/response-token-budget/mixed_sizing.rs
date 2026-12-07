//! Interleave stock submissions and genuine response/receipt writer operations.
use crate::{fair_cursor::Cursor,fair_word,interval_policy,signaled_sizing::Command};
use committed_application as committed;
use confined_boundary::client::Primitives;
use issued_outputs::RawPort;
use owned_application as real;
use real::selected_producer::Selected;
use run_custody::ApplicationRoute;
use vstd::prelude::*;
use vstd::prelude::View as SeqView;
use joint_environment as game;

verus! {

#[derive(Clone,Copy)]
pub enum Lane {Response,Receipt}
#[derive(Clone,Copy)]
pub enum Action {Submit(usize,bool,usize),Progress(usize,Lane,usize),Returned(usize,Lane,bool)}
pub enum Move<A> {At(Action),Other(A)}
pub enum Return {Bytes(Vec<u8>),Applied(bool)}
pub enum Value {Bytes(Seq<u8>),Applied(bool)}
pub type View=(Action,Value);
pub enum Status {Returned(Return,bool),Outside,Exhausted}
pub struct Past {pub signal:Vec<u8>,pub action:Action,pub returned:Return}
pub type Registration=Option<((usize,usize),nat)>;
pub open spec fn value(r:Return)->Value {
    match r {Return::Bytes(b)=>Value::Bytes(b@),Return::Applied(v)=>Value::Applied(v)}
}
pub open spec fn visible(rows:Seq<Past>)->game::HostHistory<View> {
    rows.map(|_:int,r:Past|(r.signal@,(r.action,value(r.returned))))
}

pub trait Environment {
    type U;
    spec fn full(&self)->game::History<View>;
    spec fn law(&self)->game::Env<View,(Self::U,Option<usize>)>;
    fn issue(&self)->(out:Option<Command<Self::U>>)
        ensures (match out {None=>None,Some(c)=>Some(c.view())})==(self.law())(self.full());
}
pub trait MixedHost {
    type A;
    type AView;
    type Config;
    spec fn outside(a:Self::A)->Self::AView;
    spec fn config(&self)->Self::Config;
    spec fn rule(c:Self::Config)->game::Host<View,Move<Self::AView>>;
    fn select(&self,past:&[Past],signal:&[u8])->(out:Move<Self::A>)
        ensures (match out {Move::At(a)=>Move::At(a),Move::Other(a)=>Move::Other(Self::outside(a))})
                ==(Self::rule(self.config()))(visible(past@),signal@);
}

pub struct Driver<H:MixedHost> {
    host:H, past:Vec<Past>, rows:Ghost<game::History<View>>, at:Ghost<Seq<Registration>>,
}
impl<H:MixedHost> Driver<H> {
    pub closed spec fn config(&self)->H::Config {self.host.config()}
    pub closed spec fn full(&self)->game::History<View> {self.rows@}
    pub closed spec fn registrations(&self)->Seq<Registration> {self.at@}
    pub closed spec fn history(&self)->game::HostHistory<View> {visible(self.past@)}
    pub open spec fn valid(&self)->bool {
        self.history()==game::host_history(self.full()) && self.registrations().len()==self.full().len()
    }
    pub fn new(host:H)->(out:Self)
        ensures out.valid(),out.config()==host.config(),out.full()==Seq::<game::Round<View>>::empty(),
    {
        let out=Driver{host,past:Vec::new(),rows:Ghost(Seq::empty()),at:Ghost(Seq::empty())};
        assert(out.history() =~= game::host_history(out.full()));
        out
    }
    pub fn reads(&self)->(out:&[Past]) ensures visible(out@)==self.history() {self.past.as_slice()}

    pub(crate) fn record(&mut self,signal:&Vec<u8>,a:Action,r:&Return,Ghost(private):Ghost<Seq<game::PrivateReply>>,Ghost(at):Ghost<Registration>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).config()==old(self).config(),
            final(self).full()==old(self).full().push(game::Round{signal:signal@,public:(a,value(*r)),private}),
            final(self).registrations()==old(self).registrations().push(at),
    {
        let returned=match r {Return::Bytes(b)=>Return::Bytes(b.clone()),Return::Applied(v)=>Return::Applied(*v)};
        self.past.push(Past{signal:signal.clone(),action:a,returned});
        self.rows=Ghost(self.rows@.push(game::Round{signal:signal@,public:(a,value(*r)),private}));
        self.at=Ghost(self.at@.push(at));
        proof {
            assert(self.history() =~= old(self).history().push((signal@,(a,value(*r)))));
            assert(game::host_history(self.full()) =~= game::host_history(old(self).full()).push((signal@,(a,value(*r)))));
        }
    }
}
pub struct Issued<U,A> {pub command:Command<U>,pub action:Move<A>}
pub open spec fn sourced<E:Environment,H:MixedHost>(e:&E,d:&Driver<H>,x:&Issued<E::U,H::A>)->bool {
    &&& (e.law())(e.full())==Some(x.command.view())
    &&& (match x.action {Move::At(a)=>Move::At(a),Move::Other(a)=>Move::Other(H::outside(a))})
        ==(H::rule(d.config()))(game::host_history(e.full()),x.command.signal@)
}
pub open spec fn next<E:Environment,H:MixedHost>(e:&E,d:&Driver<H>)->Option<Move<H::AView>> {
    match (e.law())(e.full()) {None=>None,Some(c)=>Some((H::rule(d.config()))(game::host_history(e.full()),c.1))}
}
pub(crate) fn issue<E:Environment,H:MixedHost>(e:&E,d:&Driver<H>)->(out:Option<Issued<E::U,H::A>>)
    requires d.valid(),d.full()==e.full(),
    ensures out.is_some()==(e.law())(e.full()).is_some(),out matches Some(x) ==> sourced(e,d,&x),
{
    let cmd=match e.issue(){Some(v)=>v,None=>return None};
    let action=d.host.select(&d.past,&cmd.signal);
    Some(Issued{command:cmd,action})
}

/// One private callback is addressed by the order's original attempt and
/// context. The independently registered private home is kept as evidence.
pub open spec fn record(address:(usize,usize),bytes:Seq<u8>)->Seq<game::PrivateReply> {
    seq![game::PrivateReply{address,reply:game::Reply::Record(bytes)}]
}
// Arity-specific projections of the original application certificates.

pub open spec fn source_private<K:real::Checkpoint>(c:real::response_cut_observer::Cut<K>)->Seq<game::PrivateReply> {
    match c.reply {
        None=>Seq::empty(),
        Some(r)=>record((r.order().ep().attempt,r.order().ep().context),r.response().produced().bytes()),
    }
}

fn source_lane(lane:Lane)->(out:real::Output)
    ensures out==match lane {Lane::Response=>real::Output::Response,Lane::Receipt=>real::Output::Receipt},
{match lane {Lane::Response=>real::Output::Response,Lane::Receipt=>real::Output::Receipt}}

pub open spec fn committed_private<K:committed::Checkpoint>(c:committed::response_cut_observer::Cut<K>)->Seq<game::PrivateReply> {
    match c.reply {
        None=>Seq::empty(),
        Some(r)=>record((r.order().ep().attempt,r.order().ep().context),r.response().produced().bytes()),
    }
}

pub(crate) fn committed_lane(lane:Lane)->(out:committed::Output)
    ensures out==match lane {Lane::Response=>committed::Output::Response,Lane::Receipt=>committed::Output::Receipt},
{match lane {Lane::Response=>committed::Output::Response,Lane::Receipt=>committed::Output::Receipt}}

pub fn source_step_unit<'p,'a,E:Environment,H:MixedHost,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,P:real::PrivatePort<Selected<'a,X,F>>>(
    env:&E,driver:&mut Driver<H>,app:&mut real::Sessions<'p,C,G,R,Selected<'a,X,F>,P>,
    journal:&mut real::response_cut_observer::Journal<Selected<'a,X,F>>,deadlines:&mut real::Deadlines,
)->(out:Option<(Issued<E::U,H::A>,Status)>)
    requires old(driver).valid(),env.full()==old(driver).full(),old(app).valid(),old(journal).valid::<C>(),crate::budget::table_bound(),
        next(env,old(driver)) matches Some(Move::At(Action::Submit(s,_,k))) ==> (({
            &&& old(app).pending(s).is_some() && 0<k<=4
            &&& old(app).seats()[s as int].account()->Active_0.order().ep().response==61440
        })),
    ensures final(driver).valid(),final(driver).config()==old(driver).config(),final(app).valid(),final(journal).valid::<C>(),final(deadlines).first()==old(deadlines).first(),
        out.is_some()==(env.law())(env.full()).is_some(),
        out matches Some((x,status)) ==> (sourced(env,old(driver),&x) && (status is Outside)==(x.action is Other)
            && (status is Exhausted)==false),
        !(out matches Some((_,Status::Returned(..)))) ==> (*final(driver)==*old(driver)
            && *final(app)==*old(app) && *final(journal)==*old(journal) && *final(deadlines)==*old(deadlines)),
        out matches Some((x,Status::Returned(r,delivered))) ==> ({
            let a=x.action->At_0;let c=final(journal).rows().last();let at=final(driver).registrations().last();
            &&& x.action is At && c.valid::<C>() && c.poll==x.command.poll && c.registered(at)
            &&& final(journal).rows()==old(journal).rows().push(c)
            &&& delivered==c.reply.is_some() && final(driver).registrations()==old(driver).registrations().push(at)
            &&& final(driver).full()==old(driver).full().push(game::Round{signal:x.command.signal@,public:(a,value(r)),private:source_private(c)})
            &&& c.reply matches Some(v) ==> (x.command.poll==Some(v.order().socket()) && at==Some((
                (v.order().ep().attempt,v.order().ep().context),v.order().home())))
            &&& match a {
                Action::Submit(s,on,k)=>(exists|t:interval_policy::Source<Selected<'a,X,F>>| #[trigger] t.cut()==c
                        && t.origin(old(app).log(),final(app).log(),on)
                        && t.order()==old(app).seats()[s as int].account()->Active_0.order()
                        && t.record()==old(app).pending(s).unwrap() && t.valid::<C>(s,256,61440,k)) && c.socket==s && c.count==Some(k) && r is Bytes && r->Bytes_0@==c.bytes
                    && at==real::response_cut_observer::registration(old(app).seats(),x.command.poll),
                Action::Progress(s,lane,n)=>c.socket==s && c.count.is_none() && r is Bytes && ({
                    let writer=match lane {Lane::Response=>real::response_cut_observer::writer_at(old(app).seats(),s),
                                          Lane::Receipt=>old(app).receipt_writer(s)};
                    (lane==Lane::Response || writer.is_some() || s<old(app).seats().len()) ==>
                        r->Bytes_0@==real::response_cut_observer::transferred(writer,Some(n))
                }),
                Action::Returned(s,lane,ok)=>c.socket==s && c.count.is_none() && r is Applied && ({
                    let w=old(app).receipt_writer(s);
                    lane==Lane::Receipt && w.is_some() ==> r->Applied_0==(
                        !matches!(w.unwrap().part(),real::owned_records::Part::Done|real::owned_records::Part::Failed)
                          && (!ok || w.unwrap().cursor()==w.unwrap().limit()))
                }),
            }

        }),
{
    let x=match issue(env,driver){Some(v)=>v,None=>return None};
    let a=match x.action {Move::At(a)=>a,Move::Other(_)=>return Some((x,Status::Outside))};
    let (r,delivered,Ghost(c),Ghost(at))=match a {
        Action::Submit(s,on,width)=>{
            let ghost initial=real::response_cut_observer::registration(app.seats(),x.command.poll);
            let (status,bits,delivered,Ghost(t))=interval_policy::real_sample_unit(app,journal,deadlines,s,on,x.command.poll,width,256,61440);
            proof {assert(t.cut()==journal.rows().last());}
            (Return::Bytes(bits),delivered,Ghost(t.cut()),Ghost(initial))
        },
        _=>{
            let (s,result)=match a {
                Action::Progress(s,lane,count)=>(s,Return::Bytes(app.progress(s,source_lane(lane),count))),
                Action::Returned(s,lane,ok)=>(s,Return::Applied(app.returned(s,source_lane(lane),ok))),
                _=>unreachable!(),
            };
            let ghost at=real::response_cut_observer::registration(app.seats(),x.command.poll);
            let (_,delivered,Ghost(c))=real::response_cut_observer::sample_into(app,journal,s,None,x.command.poll);
            (result,delivered,Ghost(c),Ghost(at))
        },
    };
    driver.record(&x.command.signal,a,&r,Ghost(source_private(c)),Ghost(at));
    Some((x,Status::Returned(r,delivered)))
}

pub fn source_step<'p,'a,E:Environment,H:MixedHost,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,P:real::PrivatePort<Selected<'a,X,F>>>(
    env:&E,driver:&mut Driver<H>,app:&mut real::Sessions<'p,C,G,R,Selected<'a,X,F>,P>,
    journal:&mut real::response_cut_observer::Journal<Selected<'a,X,F>>,deadlines:&mut real::Deadlines,_word:u16,
)->(out:Option<(Issued<E::U,H::A>,Status)>)
    requires old(driver).valid(),env.full()==old(driver).full(),old(app).valid(),old(journal).valid::<C>(),crate::budget::table_bound(),
        next(env,old(driver)) matches Some(Move::At(Action::Submit(s,_,k))) ==> (({
            &&& old(app).pending(s).is_some() && 0<k<=4
            &&& old(app).seats()[s as int].account()->Active_0.order().ep().response==61440
        })),
    ensures final(driver).valid(),final(driver).config()==old(driver).config(),final(app).valid(),final(journal).valid::<C>(),final(deadlines).first()==old(deadlines).first(),
        out.is_some()==(env.law())(env.full()).is_some(),
        out matches Some((x,status)) ==> (sourced(env,old(driver),&x) && (status is Outside)==(x.action is Other)
            && (status is Exhausted)==false),
        !(out matches Some((_,Status::Returned(..)))) ==> (*final(driver)==*old(driver)
            && *final(app)==*old(app) && *final(journal)==*old(journal) && *final(deadlines)==*old(deadlines)),
        out matches Some((x,Status::Returned(r,delivered))) ==> ({
            let a=x.action->At_0;let c=final(journal).rows().last();let at=final(driver).registrations().last();
            &&& x.action is At && c.valid::<C>() && c.poll==x.command.poll && c.registered(at)
            &&& final(journal).rows()==old(journal).rows().push(c)
            &&& delivered==c.reply.is_some() && final(driver).registrations()==old(driver).registrations().push(at)
            &&& final(driver).full()==old(driver).full().push(game::Round{signal:x.command.signal@,public:(a,value(r)),private:source_private(c)})
            &&& c.reply matches Some(v) ==> (x.command.poll==Some(v.order().socket()) && at==Some((
                (v.order().ep().attempt,v.order().ep().context),v.order().home())))
            &&& match a {
                Action::Submit(s,on,k)=>c.socket==s && c.count==Some(k) && r is Bytes && r->Bytes_0@==c.bytes
                    && at==real::response_cut_observer::registration(old(app).seats(),x.command.poll),
                Action::Progress(s,lane,n)=>c.socket==s && c.count.is_none() && r is Bytes && ({
                    let writer=match lane {Lane::Response=>real::response_cut_observer::writer_at(old(app).seats(),s),
                                          Lane::Receipt=>old(app).receipt_writer(s)};
                    (lane==Lane::Response || writer.is_some() || s<old(app).seats().len()) ==>
                        r->Bytes_0@==real::response_cut_observer::transferred(writer,Some(n))
                }),
                Action::Returned(s,lane,ok)=>c.socket==s && c.count.is_none() && r is Applied && ({
                    let w=old(app).receipt_writer(s);
                    lane==Lane::Receipt && w.is_some() ==> r->Applied_0==(
                        !matches!(w.unwrap().part(),real::owned_records::Part::Done|real::owned_records::Part::Failed)
                          && (!ok || w.unwrap().cursor()==w.unwrap().limit()))
                }),
            }

        }),
{
    source_step_unit(env,driver,app,journal,deadlines)
}

pub fn committed_step<'p,E:Environment,H:MixedHost,C:Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>>(
    env:&E,driver:&mut Driver<H>,app:&mut committed::Sessions<'p,C,G,R,K,P>,
    journal:&mut committed::response_cut_observer::Journal<K>,cursor:&mut Cursor,
)->(out:Option<(Issued<E::U,H::A>,Status)>)
    requires old(driver).valid(),env.full()==old(driver).full(),old(app).valid(),old(journal).valid::<C>(),old(cursor).valid(),
        next(env,old(driver)) matches Some(Move::At(Action::Submit(s,_,k))) ==> (old(cursor).ready() ==> ({
            &&& old(app).pending(s).is_some() && 0<k<=4
            &&& old(app).seats()[s as int].account()->Active_0.order().ep().response==61440
        })),
    ensures final(driver).valid(),final(driver).config()==old(driver).config(),final(app).valid(),final(journal).valid::<C>(),final(cursor).valid() && final(cursor).tape()==old(cursor).tape(),
        out.is_some()==(env.law())(env.full()).is_some(),
        out matches Some((x,status)) ==> (sourced(env,old(driver),&x) && (status is Outside)==(x.action is Other)
            && (status is Exhausted)==(!old(cursor).ready() && x.action is At && x.action->At_0 is Submit)),
        !(out matches Some((_,Status::Returned(..)))) ==> (*final(driver)==*old(driver)
            && *final(app)==*old(app) && *final(journal)==*old(journal) && *final(cursor)==*old(cursor)),
        out matches Some((x,Status::Returned(r,delivered))) ==> ({
            let a=x.action->At_0;let c=final(journal).rows().last();let at=final(driver).registrations().last();
            &&& x.action is At && c.valid::<C>() && c.poll==x.command.poll && c.registered(at)
            &&& final(journal).rows()==old(journal).rows().push(c)
            &&& delivered==c.reply.is_some() && final(driver).registrations()==old(driver).registrations().push(at)
            &&& final(driver).full()==old(driver).full().push(game::Round{signal:x.command.signal@,public:(a,value(r)),private:committed_private(c)})
            &&& c.reply matches Some(v) ==> (x.command.poll==Some(v.order().socket()) && at==Some((
                (v.order().ep().attempt,v.order().ep().context),v.order().home())))
            &&& match a {
                Action::Submit(s,on,k)=>c.socket==s && c.count==Some(k) && r is Bytes && r->Bytes_0@==c.bytes
                    && at==committed::response_cut_observer::registration(old(app).seats(),x.command.poll),
                Action::Progress(s,lane,n)=>c.socket==s && c.count.is_none() && r is Bytes && ({
                    let b=r->Bytes_0@;
                    match lane {
                        Lane::Response=>b==committed::response_cut_observer::transferred(
                            committed::response_cut_observer::writer_at(old(app).seats(),s),Some(n)),
                        Lane::Receipt=>b.len()>0 && s<old(app).seats().len() ==> ({
                            let w=old(app).seats()[s as int].writer(committed::Output::Receipt);
                            w.is_some() && b.len()==n && b==w.unwrap().wire().subrange(w.unwrap().cursor() as int,w.unwrap().cursor()+n)
                        }),
                    }
                }),
                Action::Returned(s,_,_)=>c.socket==s && c.count.is_none() && r is Applied,
            }
            &&& if a is Submit {
                &&& final(cursor).position()==old(cursor).position()+16 && final(cursor).remaining()==old(cursor).remaining().skip(16)
                &&& exists|t:crate::interval_policy::Chosen<K>| #[trigger] t.record().cut()==c
                    && t.valid::<C>(a->Submit_0,256,61440,a->Submit_2)
                    && t.word() as nat==fair_word::value(old(cursor).remaining().take(16))
            } else {*final(cursor)==*old(cursor)}

        }),
{
    let x=match issue(env,driver){Some(v)=>v,None=>return None};
    let block=if matches!(x.action,Move::At(Action::Submit(..))) {cursor.next()} else {None};
    let (status,Ghost(chosen))=crate::lazy_sizing::execute(&x,driver,app,journal,block.as_ref());
    proof {
        if chosen.is_some() {let t=chosen.unwrap();assert(t.record().cut()==journal.rows().last());}
    }
    Some((x,status))
}

// Original-game transition records. The driver and the environment history
// stay outside the World state. The comparison keeps its unread tape private.
pub type SourceState<'p,'a,C,G,R,X,F,P>=(
    real::Sessions<'p,C,G,R,Selected<'a,X,F>,P>,real::response_cut_observer::Journal<Selected<'a,X,F>>,real::Deadlines);
pub type ComparisonState<'p,'t,C,G,R,K,P>=(
    committed::Sessions<'p,C,G,R,K,P>,committed::response_cut_observer::Journal<K>,Cursor<'t>);
pub type Transition<S,C,U,A>=crate::recorded_world::Step<S,C,View,(U,Option<usize>),Move<A>>;

pub open spec fn source_label<S,U,A>(e:Transition<S,(),U,A>,word:u16)->Transition<S,u16,U,A> {
    crate::recorded_world::Step{key:(e.key.0,e.key.1,e.key.2,word),result:e.result,signal:e.signal}
}
pub open spec fn source_unit<S,U,A>(e:Transition<S,u16,U,A>)->Transition<S,(),U,A> {
    crate::recorded_world::Step{key:(e.key.0,e.key.1,e.key.2,()),result:e.result,signal:e.signal}
}
pub proof fn source_label_roundtrip<S,U,A>(e:Transition<S,(),U,A>,word:u16)
    requires e.key.3==(),
    ensures source_unit(source_label(e,word))==e,source_label(e,word).result==e.result,
        source_label(e,word).row()==e.row(),source_label(e,word).key.3==word,
{}

pub fn source_recorded_unit<'p,'a,E:Environment,H:MixedHost,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,P:real::PrivatePort<Selected<'a,X,F>>>(
    env:&E,driver:&mut Driver<H>,app:&mut real::Sessions<'p,C,G,R,Selected<'a,X,F>,P>,
    journal:&mut real::response_cut_observer::Journal<Selected<'a,X,F>>,deadlines:&mut real::Deadlines,
)->(result:(Option<(Issued<E::U,H::A>,Status)>,Ghost<Option<Transition<SourceState<'p,'a,C,G,R,X,F,P>,(),E::U,H::AView>>>))
    requires old(driver).valid(),env.full()==old(driver).full(),old(app).valid(),old(journal).valid::<C>(),crate::budget::table_bound(),
        next(env,old(driver)) matches Some(Move::At(Action::Submit(s,_,k))) ==> (({
            &&& old(app).pending(s).is_some() && 0<k<=4
            &&& old(app).seats()[s as int].account()->Active_0.order().ep().response==61440
        })),
    ensures final(driver).valid(),final(driver).config()==old(driver).config(),final(app).valid(),final(journal).valid::<C>(),
        result.0.is_some()==(env.law())(env.full()).is_some(),
        result.0 matches Some((x,_)) ==> sourced(env,old(driver),&x),
        result.1@.is_some()==(result.0 matches Some((_,Status::Returned(..)))),
        result.1@.is_some()==(next(env,old(driver)) matches Some(Move::At(_))),
        result.1@.is_none() ==> (*final(driver)==*old(driver) && *final(app)==*old(app)
            && *final(journal)==*old(journal) && *final(deadlines)==*old(deadlines)),
        result.1@ matches Some(e) ==> ({
            let x=result.0.unwrap().0;let c=final(journal).rows().last();let row=e.row();
            &&& e.key.0==(*old(app),*old(journal),*old(deadlines)) && e.key.3==()
            &&& e.result.0==(*final(app),*final(journal),*final(deadlines))
            &&& (env.law())(old(driver).full())==Some((e.key.1,e.signal))
            &&& (H::rule(old(driver).config()))(game::host_history(old(driver).full()),e.signal)==e.key.2
            &&& row.public.0 is Submit ==> row.public.1==Value::Bytes(c.bytes)
            &&& row.public.0 matches Action::Submit(s,on,k) ==> (exists|t:interval_policy::Source<Selected<'a,X,F>>| #[trigger] t.cut()==c
                        && t.origin(old(app).log(),final(app).log(),on)
                        && t.order()==old(app).seats()[s as int].account()->Active_0.order()
                        && t.record()==old(app).pending(s).unwrap() && t.valid::<C>(s,256,61440,k))
            &&& e.key.2==Move::At(row.public.0) && row.signal==x.command.signal@
            &&& e.key.1==(x.command.local,x.command.poll)
            &&& final(driver).full()==old(driver).full().push(row)
            &&& final(journal).rows()==old(journal).rows().push(c) && c.valid::<C>() && c.poll==x.command.poll
            &&& c.registered(final(driver).registrations().last()) && row.private==source_private(c)
            &&& result.0.unwrap().1 matches Status::Returned(r,b) && row.public.1==value(r) && b==c.reply.is_some()
        }),
{
    let ghost start=(*app,*journal,*deadlines);
    let out=source_step_unit(env,driver,app,journal,deadlines);
    let ghost end=(*app,*journal,*deadlines);
    let ghost returned=out;
    let ghost step=match returned {
        Some((x,Status::Returned(r,_)))=>{
            let row=driver.full().last();
            Some(crate::recorded_world::Step{key:(start,(x.command.local,x.command.poll),Move::At(row.public.0),()),
                 result:(end,row.public,row.private),signal:row.signal})
        },
        _=>None,
    };
    (out,Ghost(step))
}

pub fn source_recorded<'p,'a,E:Environment,H:MixedHost,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,P:real::PrivatePort<Selected<'a,X,F>>>(
    env:&E,driver:&mut Driver<H>,app:&mut real::Sessions<'p,C,G,R,Selected<'a,X,F>,P>,
    journal:&mut real::response_cut_observer::Journal<Selected<'a,X,F>>,deadlines:&mut real::Deadlines,word:u16,
)->(result:(Option<(Issued<E::U,H::A>,Status)>,Ghost<Option<Transition<SourceState<'p,'a,C,G,R,X,F,P>,u16,E::U,H::AView>>>))
    requires old(driver).valid(),env.full()==old(driver).full(),old(app).valid(),old(journal).valid::<C>(),crate::budget::table_bound(),
        next(env,old(driver)) matches Some(Move::At(Action::Submit(s,_,k))) ==> (({
            &&& old(app).pending(s).is_some() && 0<k<=4
            &&& old(app).seats()[s as int].account()->Active_0.order().ep().response==61440
        })),
    ensures final(driver).valid(),final(driver).config()==old(driver).config(),final(app).valid(),final(journal).valid::<C>(),
        result.0.is_some()==(env.law())(env.full()).is_some(),
        result.0 matches Some((x,_)) ==> sourced(env,old(driver),&x),
        result.1@.is_some()==(result.0 matches Some((_,Status::Returned(..)))),
        result.1@.is_none() ==> (*final(driver)==*old(driver) && *final(app)==*old(app)
            && *final(journal)==*old(journal) && *final(deadlines)==*old(deadlines)),
        result.1@ matches Some(e) ==> ({
            let x=result.0.unwrap().0;let c=final(journal).rows().last();let row=e.row();
            &&& e.key.0==(*old(app),*old(journal),*old(deadlines)) && e.key.3==word
            &&& e.result.0==(*final(app),*final(journal),*final(deadlines))
            &&& (env.law())(old(driver).full())==Some((e.key.1,e.signal))
            &&& (H::rule(old(driver).config()))(game::host_history(old(driver).full()),e.signal)==e.key.2
            &&& row.public.0 is Submit ==> row.public.1==Value::Bytes(c.bytes)
            &&& row.public.0 matches Action::Submit(s,on,k) ==> (exists|t:interval_policy::Source<Selected<'a,X,F>>| #[trigger] t.cut()==c
                        && t.origin(old(app).log(),final(app).log(),on)
                        && t.order()==old(app).seats()[s as int].account()->Active_0.order()
                        && t.record()==old(app).pending(s).unwrap() && t.valid::<C>(s,256,61440,k))
            &&& e.key.2==Move::At(row.public.0) && row.signal==x.command.signal@
            &&& e.key.1==(x.command.local,x.command.poll)
            &&& final(driver).full()==old(driver).full().push(row)
            &&& final(journal).rows()==old(journal).rows().push(c) && c.valid::<C>() && c.poll==x.command.poll
            &&& c.registered(final(driver).registrations().last()) && row.private==source_private(c)
            &&& result.0.unwrap().1 matches Status::Returned(r,b) && row.public.1==value(r) && b==c.reply.is_some()
        }),
{
    let (out,Ghost(unit))=source_recorded_unit(env,driver,app,journal,deadlines);
    let ghost labelled=match unit {Some(e)=>Some(source_label(e,word)),None=>None};
    (out,Ghost(labelled))
}

/// Cursor invariants carried by each returned comparison record into the
/// finite transition table. The next offset depends only on the issued action.
pub open spec fn cursor_record<'t,S,J,U,A>(e:Transition<(S,J,Cursor<'t>),(),U,A>)->bool {
    let before=e.key.0.2;let after=e.result.0.2;let a=e.result.1.0;
    &&& e.key.2==Move::At(a) && before.valid() && after.valid()
    &&& before.tape()==after.tape()
    &&& if a is Submit {before.ready() && after.position()==before.position()+16}
        else {after.position()==before.position()}
}

pub fn committed_recorded<'p,'t,E:Environment,H:MixedHost,C:Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>>(
    env:&E,driver:&mut Driver<H>,app:&mut committed::Sessions<'p,C,G,R,K,P>,
    journal:&mut committed::response_cut_observer::Journal<K>,cursor:&mut Cursor<'t>,
)->(result:(Option<(Issued<E::U,H::A>,Status)>,Ghost<Option<Transition<ComparisonState<'p,'t,C,G,R,K,P>,(),E::U,H::AView>>>))
    requires old(driver).valid(),env.full()==old(driver).full(),old(app).valid(),old(journal).valid::<C>(),old(cursor).valid(),
        next(env,old(driver)) matches Some(Move::At(Action::Submit(s,_,k))) ==> (old(cursor).ready() ==> ({
            &&& old(app).pending(s).is_some() && 0<k<=4
            &&& old(app).seats()[s as int].account()->Active_0.order().ep().response==61440
        })),
    ensures final(driver).valid(),final(driver).config()==old(driver).config(),final(app).valid(),final(journal).valid::<C>(),
        result.0.is_some()==(env.law())(env.full()).is_some(),
        result.0 matches Some((x,status)) ==> (sourced(env,old(driver),&x)
            && (status is Outside)==(x.action is Other)
            && (status is Exhausted)==(!old(cursor).ready() && x.action is At && x.action->At_0 is Submit)),
        result.1@.is_some()==(result.0 matches Some((_,Status::Returned(..)))),
        result.1@.is_none() ==> (*final(driver)==*old(driver) && *final(app)==*old(app)
            && *final(journal)==*old(journal) && *final(cursor)==*old(cursor)),
        result.1@ matches Some(e) ==> ({
            let x=result.0.unwrap().0;let c=final(journal).rows().last();let row=e.row();
            &&& e.key.0==(*old(app),*old(journal),*old(cursor)) && e.key.3==()
            &&& e.result.0==(*final(app),*final(journal),*final(cursor))
            &&& (env.law())(old(driver).full())==Some((e.key.1,e.signal))
            &&& (H::rule(old(driver).config()))(game::host_history(old(driver).full()),e.signal)==e.key.2
            &&& e.key.2==Move::At(row.public.0) && row.signal==x.command.signal@
            &&& e.key.1==(x.command.local,x.command.poll)
            &&& final(driver).full()==old(driver).full().push(row)
            &&& final(journal).rows()==old(journal).rows().push(c) && c.valid::<C>() && c.poll==x.command.poll
            &&& c.registered(final(driver).registrations().last()) && row.private==committed_private(c)
            &&& cursor_record(e)
            &&& crate::lazy_sizing::project(e).row()==row
            &&& crate::lazy_sizing::word::<K,C>(c,row.public.0,crate::lazy_sizing::project(e).key.3)
            &&& if row.public.0 is Submit {final(cursor).position()==old(cursor).position()+16 &&
                    final(cursor).remaining()==old(cursor).remaining().skip(16)} else {*final(cursor)==*old(cursor)}
            &&& result.0.unwrap().1 matches Status::Returned(r,b) && row.public.1==value(r) && b==c.reply.is_some()
        }),
{
    let ghost start=(*app,*journal,*cursor);
    let out=committed_step(env,driver,app,journal,cursor);
    let ghost end=(*app,*journal,*cursor);
    let ghost returned=out;
    let ghost step=match returned {
        Some((x,Status::Returned(r,_)))=>{
            let row=driver.full().last();
            Some(crate::recorded_world::Step{key:(start,(x.command.local,x.command.poll),Move::At(row.public.0),()),
                 result:(end,row.public,row.private),signal:row.signal})
        },
        _=>None,
    };
    (out,Ghost(step))
}
}
