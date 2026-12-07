//! The environment issues its own command and explicitly sends the signal.
//! Selection uses the two host inputs of joint_environment::advance for the
//! response alphabet Wire = (addressed action, returned bytes). Resuming after
//! another operation requires its genuine result and an enclosing mixed history.
use crate::{fair_cursor::Cursor, fair_word, interval_policy::Source, public_sizing_driver as stock};
use committed_application as committed;
use confined_boundary::client::Primitives;
use issued_outputs::RawPort;
use owned_application as real;
use real::selected_producer::Selected;
use run_custody::ApplicationRoute;
use stock::{Action,Public,Wire};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use joint_environment as game;

verus! {

pub struct Command<U> {pub local:U,pub poll:Option<usize>,pub signal:Vec<u8>}
impl<U> Command<U> {
    pub open spec fn view(&self)->((U,Option<usize>),Seq<u8>) {((self.local,self.poll),self.signal@)}
}

pub trait Environment {
    type U;
    spec fn full(&self)->game::History<Wire>;
    spec fn law(&self)->game::Env<Wire,(Self::U,Option<usize>)>;
    fn issue(&self)->(out:Option<Command<Self::U>>)
        ensures (match out {None=>None,Some(c)=>Some(c.view())})==(self.law())(self.full());
}

pub enum Move<A> { Response(Action), Other(A) }
pub struct Past {pub signal:Vec<u8>,pub read:Public}
pub open spec fn visible(rows:Seq<Past>)->game::HostHistory<Wire> {
    rows.map(|_:int,r:Past|(r.signal@,((r.read.socket,r.read.enabled,r.read.width),r.read.bytes@)))
}

pub trait Host {
    type A;
    type AView;
    type Config;
    spec fn outside(a:Self::A)->Self::AView;
    spec fn config(&self)->Self::Config;
    spec fn rule(c:Self::Config)->game::Host<Wire,Move<Self::AView>>;
    fn select(&self,past:&[Past],signal:&[u8])->(out:Move<Self::A>)
        ensures (match out {Move::Response(a)=>Move::Response(a),Move::Other(a)=>Move::Other(Self::outside(a))})
            ==(Self::rule(self.config()))(visible(past@),signal@);
}

/// A fixture host for explicitly signaled response commands. The three public
/// octets encode socket, enable bit and read width. All other messages are
/// handed back verbatim to the enclosing host. This is one fixed host rule.
pub struct Echo;
impl Host for Echo {
    type A=Vec<u8>;
    type AView=Seq<u8>;
    type Config=();
    open spec fn outside(a:Vec<u8>)->Seq<u8> {a@}
    closed spec fn config(&self)->() {()}
    open spec fn rule(c:())->game::Host<Wire,Move<Seq<u8>>> {
        |_,signal:Seq<u8>| if signal.len()==3 && signal[1]<=1 && 1<=signal[2]<=4 {
            Move::Response((signal[0] as usize,signal[1]==1,signal[2] as usize))
        } else { Move::Other(signal) }
    }
    fn select(&self,_:&[Past],signal:&[u8])->(out:Move<Vec<u8>>) {
        if signal.len()==3 && signal[1]<=1 && 1<=signal[2] && signal[2]<=4 {
            Move::Response((signal[0] as usize,signal[1]==1,signal[2] as usize))
        } else {
            let mut copy=Vec::new();
            let mut i=0usize;
            while i<signal.len()
                invariant i<=signal.len(),copy@==signal@.take(i as int),
                decreases signal.len()-i,
            {
                copy.push(signal[i]);
                assert(copy@ =~= signal@.take(i as int+1));
                i+=1;
            }
            assert(copy@ =~= signal@);
            Move::Other(copy)
        }
    }
}

pub struct Channel<H:Host> {host:H,past:Vec<Past>}
impl<H:Host> Channel<H> {
    pub closed spec fn config(&self)->H::Config {self.host.config()}
    pub closed spec fn history(&self)->game::HostHistory<Wire> {visible(self.past@)}
    pub fn new(host:H)->(r:Self)
        ensures r.config()==host.config(),r.history()==Seq::<(Seq<u8>,Wire)>::empty(),
    {
        let r=Channel{host,past:Vec::new()};
        assert(r.history() =~= Seq::<(Seq<u8>,Wire)>::empty());
        r
    }
    pub fn reads(&self)->(r:&[Past]) ensures visible(r@)==self.history() {self.past.as_slice()}

    fn record(&mut self,signal:&Vec<u8>,a:Action,bytes:&Vec<u8>)
        ensures final(self).config()==old(self).config(),
            final(self).history()==old(self).history().push((signal@,(a,bytes@))),
    {
        let read=Public{socket:a.0,enabled:a.1,width:a.2,bytes:bytes.clone()};
        self.past.push(Past{signal:signal.clone(),read});
        assert(self.history() =~= old(self).history().push((signal@,(a,bytes@))));
    }
}

pub struct Issued<U,A> {pub command:Command<U>,pub action:Move<A>}
pub open spec fn sourced<E:Environment,H:Host>(env:&E,channel:&Channel<H>,x:&Issued<E::U,H::A>)->bool {
    &&& (env.law())(env.full())==Some(x.command.view())
    &&& (match x.action {Move::Response(a)=>Move::Response(a),Move::Other(a)=>Move::Other(H::outside(a))})
        ==(H::rule(channel.config()))(game::host_history(env.full()),x.command.signal@)
}

/// No new row is fabricated when the environment stops, the next action
/// leaves the response interface, or the bounded tape is insufficient.
pub fn issue<E:Environment,H:Host>(env:&E,channel:&Channel<H>)->(out:Option<Issued<E::U,H::A>>)
    requires channel.history()==game::host_history(env.full()),
    ensures out.is_some()==(env.law())(env.full()).is_some(),
        out matches Some(x) ==> sourced(env,channel,&x),
{
    let cmd=match env.issue(){None=>return None,Some(x)=>x};
    let action=channel.host.select(&channel.past,&cmd.signal);
    Some(Issued{command:cmd,action})
}

struct SelectedAction(Action);
impl stock::Policy for SelectedAction {
    type Config=Action;
    closed spec fn config(&self)->Action {self.0}
    open spec fn rule(c:Action,_:Seq<Wire>)->Option<Action> {Some(c)}
    fn next(&self,_:&[Public])->(out:Option<Action>) {Some(self.0)}
}

pub open spec fn next<E:Environment,H:Host>(env:&E,channel:&Channel<H>)->Option<Move<H::AView>> {
    match (env.law())(env.full()) {None=>None,Some(c)=>Some((H::rule(channel.config()))(game::host_history(env.full()),c.1))}
}

pub fn committed_step<'p,E:Environment,H:Host,C:Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>>(
    env:&E,channel:&mut Channel<H>,app:&mut committed::Sessions<'p,C,G,R,K,P>,
    journal:&mut committed::response_cut_observer::Journal<K>,cursor:&mut Cursor,
)->(out:Option<(Issued<E::U,H::A>,Option<stock::Step<K>>)>)
    requires old(channel).history()==game::host_history(env.full()),old(cursor).valid(),old(app).valid(),old(journal).valid::<C>(),
        next(env,old(channel)) matches Some(Move::Response((s,_,k))) ==> (old(cursor).ready() ==> ({
            &&& old(app).pending(s).is_some() && 0<k<=4
            &&& old(app).seats()[s as int].account()->Active_0.order().ep().response==61440
        })),
    ensures final(channel).config()==old(channel).config(),final(app).valid(),final(journal).valid::<C>(),
        final(cursor).valid(),final(cursor).tape()==old(cursor).tape(),
        out.is_some()==(env.law())(env.full()).is_some(),
        out matches Some((x,v)) ==> (sourced(env,old(channel),&x) && v.is_some()==(x.action is Response)
            && (v matches Some(r) ==> (!(r is Stopped) && (r is Exhausted)==!old(cursor).ready()))),
        !(out matches Some((_,Some(stock::Step::Returned(..))))) ==> (*final(channel)==*old(channel)
            && *final(cursor)==*old(cursor) && *final(app)==*old(app) && *final(journal)==*old(journal)),
        out matches Some((x,Some(stock::Step::Returned(status,bytes,delivered,cert)))) ==> ({
            let a=x.action->Response_0;let t=cert@;let c=t.record().cut();
            &&& x.action is Response && sourced(env,old(channel),&x)
            &&& final(channel).history()==old(channel).history().push((x.command.signal@,(a,bytes@)))
            &&& final(cursor).position()==old(cursor).position()+16 && final(cursor).remaining()==old(cursor).remaining().skip(16)
            &&& t.word() as nat==fair_word::value(old(cursor).remaining().take(16))
            &&& t.valid::<C>(a.0,256,61440,a.2) && t.record().result()==status && status.is_some()==a.1
            &&& c.poll==x.command.poll && c.bytes==bytes@ && c.reply.is_some()==delivered
            &&& c.registered(committed::response_cut_observer::registration(old(app).seats(),x.command.poll))
            &&& t.record().before()==old(journal).rows() && final(journal).rows()==old(journal).rows().push(c)
            &&& t.record().order()==old(app).seats()[a.0 as int].account()->Active_0.order()
        }),
{
    let x=match issue(env,channel){None=>return None,Some(x)=>x};
    let a=match x.action {Move::Response(a)=>a,Move::Other(_)=>return Some((x,None))};
    let mut driver=stock::Driver::new(SelectedAction(a));
    let r=stock::step(&mut driver,app,journal,x.command.poll,cursor);
    if let stock::Step::Returned(_,ref bytes,_,_)=r {channel.record(&x.command.signal,a,bytes);}
    Some((x,Some(r)))
}

pub fn source_step<'p,'a,E:Environment,H:Host,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,
    P:real::PrivatePort<Selected<'a,X,F>>>(
    env:&E,channel:&mut Channel<H>,app:&mut real::Sessions<'p,C,G,R,Selected<'a,X,F>,P>,
    journal:&mut real::response_cut_observer::Journal<Selected<'a,X,F>>,deadlines:&mut real::Deadlines,word:u16,
)->(out:Option<(Issued<E::U,H::A>,Option<(Option<real::Outcome>,Vec<u8>,bool,Ghost<Source<Selected<'a,X,F>>>)>)>)
    requires old(channel).history()==game::host_history(env.full()),old(app).valid(),old(journal).valid::<C>(),crate::budget::table_bound(),
        next(env,old(channel)) matches Some(Move::Response((s,_,k))) ==> ({
            &&& old(app).pending(s).is_some() && 0<k<=4
            &&& old(app).seats()[s as int].account()->Active_0.order().ep().response==61440
        }),
    ensures final(channel).config()==old(channel).config(),final(app).valid(),final(journal).valid::<C>(),
        final(deadlines).first()==old(deadlines).first(),out.is_some()==(env.law())(env.full()).is_some(),
        out matches Some((x,v)) ==> (sourced(env,old(channel),&x) && v.is_some()==(x.action is Response)),
        !(out matches Some((_,Some(_)))) ==> (*final(channel)==*old(channel) && *final(app)==*old(app)
            && *final(journal)==*old(journal) && *final(deadlines)==*old(deadlines)),
        out matches Some((x,Some(result))) ==> ({
            let a=x.action->Response_0;let t=result.3@;let c=t.cut();
            &&& final(channel).history()==old(channel).history().push((x.command.signal@,(a,result.1@)))
            &&& t.valid::<C>(a.0,256,61440,a.2) && t.record()==old(app).pending(a.0).unwrap()
            &&& t.order()==old(app).seats()[a.0 as int].account()->Active_0.order()
            &&& c.poll==x.command.poll && c.bytes==result.1@ && c.reply.is_some()==result.2 && result.0.is_some()==a.1
            &&& c.registered(real::response_cut_observer::registration(old(app).seats(),x.command.poll))
            &&& final(journal).rows()==old(journal).rows().push(c)
        }),
{
    let x=match issue(env,channel){None=>return None,Some(x)=>x};
    let a=match x.action {Move::Response(a)=>a,Move::Other(_)=>return Some((x,None))};
    let mut driver=stock::Driver::new(SelectedAction(a));
    let r=stock::source_step(&mut driver,app,journal,deadlines,x.command.poll,word);
    let result=r.unwrap();
    channel.record(&x.command.signal,a,&result.1);
    Some((x,Some(result)))
}

/// The same recorded public successor serves every private delivery vector.
/// Binding that vector to the application's addressed recipients is required
/// when the enclosing world builds its full successor history.
pub proof fn successor<H:Host>(before:&Channel<H>,after:&Channel<H>,h:game::History<Wire>,
    signal:Seq<u8>,a:Action,bytes:Seq<u8>,private:Seq<game::PrivateReply>)
    requires before.history()==game::host_history(h),
        after.history()==before.history().push((signal,(a,bytes))),
    ensures after.history()==game::host_history(h.push(game::Round{signal,public:(a,bytes),private})),
{
    let h2=h.push(game::Round{signal,public:(a,bytes),private});
    assert(game::host_history(h2) =~= game::host_history(h).push((signal,(a,bytes))));
}
}
