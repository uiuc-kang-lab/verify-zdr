//! Fix the host's action before acquiring a block. The application receives
//! only that selected action and the one block the submission requires.
use crate::mixed_sizing::{self as mixed,Action,Lane,Driver,Environment,Issued,MixedHost,Move,Return,Status};
#[cfg(verus_keep_ghost)]
use crate::mixed_sizing::{committed_private,next,sourced,value};
use crate::{fair_cursor::Cursor,fair_word,interval_policy::Chosen};
use committed_application as committed;
use confined_boundary::client::Primitives;
use issued_outputs::RawPort;
use run_custody::ApplicationRoute;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use joint_environment as game;

verus! {

pub type Core<'p,C,G,R,K,P>=(committed::Sessions<'p,C,G,R,K,P>,committed::response_cut_observer::Journal<K>);
pub type Step<'p,C,G,R,K,P,U,A>=mixed::Transition<Core<'p,C,G,R,K,P>,Option<u16>,U,A>;

pub open spec fn returned<'p,H:MixedHost,U,C:Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>>(
    d:&Driver<H>,end:&Driver<H>,app:&committed::Sessions<'p,C,G,R,K,P>,
    before:&committed::response_cut_observer::Journal<K>,after:&committed::response_cut_observer::Journal<K>,
    x:Issued<U,H::A>,r:Return,delivered:bool,
)->bool {
    let a=x.action->At_0;let c=after.rows().last();let at=end.registrations().last();
    &&& x.action is At && c.valid::<C>() && c.poll==x.command.poll && c.registered(at)
    &&& after.rows()==before.rows().push(c)
    &&& delivered==c.reply.is_some() && end.registrations()==d.registrations().push(at)
    &&& end.full()==d.full().push(game::Round{signal:x.command.signal@,public:(a,value(r)),private:committed_private(c)})
    &&& c.reply matches Some(v) ==> (x.command.poll==Some(v.order().socket()) && at==Some((
        (v.order().ep().attempt,v.order().ep().context),v.order().home())))
    &&& match a {
        Action::Submit(s,on,k)=>c.socket==s && c.count==Some(k) && r is Bytes && r->Bytes_0@==c.bytes
            && at==committed::response_cut_observer::registration(app.seats(),x.command.poll),
        Action::Progress(s,lane,n)=>c.socket==s && c.count.is_none() && r is Bytes && ({
            let b=r->Bytes_0@;
            match lane {
                Lane::Response=>b==committed::response_cut_observer::transferred(
                    committed::response_cut_observer::writer_at(app.seats(),s),Some(n)),
                Lane::Receipt=>b.len()>0 && s<app.seats().len() ==> ({
                    let w=app.seats()[s as int].writer(committed::Output::Receipt);
                    w.is_some() && b.len()==n && b==w.unwrap().wire().subrange(w.unwrap().cursor() as int,w.unwrap().cursor()+n)
                }),
            }
        }),
        Action::Returned(s,_,_)=>c.socket==s && c.count.is_none() && r is Applied,
    }
}

/// No tape, generator, environment callback or future block enters this call.
pub(crate) fn execute<'p,H:MixedHost,U,C:Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>>(
    x:&Issued<U,H::A>,driver:&mut Driver<H>,app:&mut committed::Sessions<'p,C,G,R,K,P>,
    journal:&mut committed::response_cut_observer::Journal<K>,block:Option<&[bool;16]>,
)->(out:(Status,Ghost<Option<Chosen<K>>>))
    requires old(driver).valid(),old(app).valid(),old(journal).valid::<C>(),
        x.action matches Move::At(Action::Submit(s,_,k)) ==> (block.is_some() ==> ({
            &&& old(app).pending(s).is_some() && 0<k<=4
            &&& old(app).seats()[s as int].account()->Active_0.order().ep().response==61440
        })),
    ensures final(driver).valid(),final(driver).config()==old(driver).config(),final(app).valid(),final(journal).valid::<C>(),
        (out.0 is Outside)==(x.action is Other),
        (out.0 is Exhausted)==(x.action is At && x.action->At_0 is Submit && block.is_none()),
        !(out.0 is Returned) ==> (*final(driver)==*old(driver) && *final(app)==*old(app) && *final(journal)==*old(journal)),
        out.0 matches Status::Returned(r,b) ==> returned(old(driver),final(driver),old(app),old(journal),final(journal),*x,r,b),
        out.1@.is_some()==((out.0 is Returned) && x.action is At && x.action->At_0 is Submit),
        out.1@ matches Some(t) ==> ({
            let a=x.action->At_0;let s=a->Submit_0;let k=a->Submit_2;
            &&& block.is_some() && t.word() as nat==fair_word::value(block.unwrap()@)
            &&& t.valid::<C>(s,256,61440,k) && t.record().cut()==final(journal).rows().last()
            &&& t.record().before()==old(journal).rows()
        }),
{
    let a=match x.action {Move::At(a)=>a,Move::Other(_)=>return (Status::Outside,Ghost(None))};
    let (r,delivered,Ghost(c),Ghost(at),Ghost(chosen))=match a {
        Action::Submit(s,on,width)=>{
            let ghost initial=committed::response_cut_observer::registration(app.seats(),x.command.poll);
            let bits=match block {Some(v)=>v,None=>return (Status::Exhausted,Ghost(None))};
            let (_,bytes,delivered,Ghost(t))=fair_word::committed_sample(app,journal,s,on,x.command.poll,width,256,61440,bits);
            (Return::Bytes(bytes),delivered,Ghost(t.record().cut()),Ghost(initial),Ghost(Some(t)))
        },
        _=>{
            let (s,result)=match a {
                Action::Progress(s,lane,count)=>(s,Return::Bytes(app.progress(s,mixed::committed_lane(lane),count))),
                Action::Returned(s,lane,ok)=>(s,Return::Applied(app.returned(s,mixed::committed_lane(lane),ok))),
                _=>unreachable!(),
            };
            let ghost at=committed::response_cut_observer::registration(app.seats(),x.command.poll);
            let (_,delivered,Ghost(c))=committed::response_cut_observer::sample_into(app,journal,s,None,x.command.poll);
            (result,delivered,Ghost(c),Ghost(at),Ghost(None))
        },
    };
    driver.record(&x.command.signal,a,&r,Ghost(committed_private(c)),Ghost(at));
    (Status::Returned(r,delivered),Ghost(chosen))
}
/// A block may be generated when requested. A failed draw retains the source.
/// Fairness of successful draws is a distribution property of the experiment.
pub trait Supply: Sized {
    spec fn valid(&self)->bool;
    spec fn ready(&self)->bool;
    spec fn draws(&self)->nat;
    spec fn drew(&self,after:&Self,word:u16)->bool;
    fn take(&mut self)->(out:Option<[bool;16]>)
        requires old(self).valid(),
        ensures final(self).valid(),out.is_some()==old(self).ready(),
            final(self).draws()==old(self).draws()+if out.is_some(){1nat}else{0nat},
            out matches Some(bits) ==> old(self).drew(final(self),fair_word::value(bits@) as u16),
            out.is_none() ==> *final(self)==*old(self);
}
impl<'t> Supply for Cursor<'t> {
    open spec fn valid(&self)->bool {Cursor::valid(self)}
    open spec fn ready(&self)->bool {Cursor::ready(self)}
    open spec fn draws(&self)->nat {self.position()/16}
    open spec fn drew(&self,after:&Self,word:u16)->bool {
        &&& after.tape()==self.tape() && after.position()==self.position()+16
        &&& after.remaining()==self.remaining().skip(16) && word==fair_word::value(self.remaining().take(16)) as u16
    }
    fn take(&mut self)->(out:Option<[bool;16]>) {self.next()}
}

pub open spec fn word<K:committed::Checkpoint,C:Primitives>(
    c:committed::response_cut_observer::Cut<K>,a:Action,coin:Option<u16>,
)->bool {
    match a {
        Action::Submit(s,_,k)=>coin.is_some() && exists|t:Chosen<K>| #[trigger] t.record().cut()==c
            && t.valid::<C>(s,256,61440,k) && t.word()==coin.unwrap(),
        _=>coin.is_none(),
    }
}

pub open spec fn signal<E:Environment>(e:&E)->Option<Seq<u8>> {
    match (e.law())(e.full()) {None=>None,Some(c)=>Some(c.1)}
}

/// Different private commands, polls, and randomness storage can accompany a
/// common public prefix. Only the current signal and that prefix fix the move.
pub proof fn before_draw<E:Environment,F:Environment,H:MixedHost>(
    e:&E,f:&F,left:&Driver<H>,right:&Driver<H>,
)
    requires left.config()==right.config(),game::host_history(e.full())==game::host_history(f.full()),
        signal(e)==signal(f),
    ensures next(e,left)==next(f,right),
{
    match (e.law())(e.full()) {Some(_)=>{},None=>{}}
    match (f.law())(f.full()) {Some(_)=>{},None=>{}}
}

/// Record an actual operation with the coin consumed on that operation alone.
/// Both selection callbacks return before take() can run.
pub fn recorded<'p,E:Environment,H:MixedHost,C:Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,
    P:committed::PrivatePort<K>,F:Supply>(
    env:&E,driver:&mut Driver<H>,app:&mut committed::Sessions<'p,C,G,R,K,P>,
    journal:&mut committed::response_cut_observer::Journal<K>,supply:&mut F,
)->(out:(Option<(Issued<E::U,H::A>,Status)>,Ghost<Option<Step<'p,C,G,R,K,P,E::U,H::AView>>>))
    requires old(driver).valid(),env.full()==old(driver).full(),old(app).valid(),old(journal).valid::<C>(),old(supply).valid(),
        next(env,old(driver)) matches Some(Move::At(Action::Submit(s,_,k))) ==> (old(supply).ready() ==> ({
            &&& old(app).pending(s).is_some() && 0<k<=4
            &&& old(app).seats()[s as int].account()->Active_0.order().ep().response==61440
        })),
    ensures final(driver).valid(),final(driver).config()==old(driver).config(),final(app).valid(),final(journal).valid::<C>(),final(supply).valid(),
        out.0.is_some()==(env.law())(env.full()).is_some(),
        out.0 matches Some((x,status)) ==> (sourced(env,old(driver),&x) && (status is Outside)==(x.action is Other)
            && (status is Exhausted)==(!old(supply).ready() && x.action is At && x.action->At_0 is Submit)),
        out.1@.is_some()==(out.0 matches Some((_,Status::Returned(..)))),
        out.1@.is_none() ==> (*final(driver)==*old(driver) && *final(app)==*old(app)
            && *final(journal)==*old(journal) && *final(supply)==*old(supply)),
        out.1@ matches Some(e) ==> ({
            let x=out.0.unwrap().0;let a=x.action->At_0;let c=final(journal).rows().last();
            &&& e.key==((*old(app),*old(journal)),(x.command.local,x.command.poll),Move::At(a),e.key.3)
            &&& word::<K,C>(c,a,e.key.3)
            &&& if a is Submit {final(supply).draws()==old(supply).draws()+1 && old(supply).drew(final(supply),e.key.3.unwrap())}
                else {*final(supply)==*old(supply)}
            &&& e.result.0==(*final(app),*final(journal)) && e.row().private==committed_private(c)
            &&& (env.law())(old(driver).full())==Some((e.key.1,e.signal))
            &&& (H::rule(old(driver).config()))(game::host_history(old(driver).full()),e.signal)==e.key.2
            &&& final(driver).full()==old(driver).full().push(e.row())
            &&& out.0.unwrap().1 matches Status::Returned(r,b) && returned(old(driver),final(driver),old(app),old(journal),final(journal),x,r,b)
        }),
{
    let x=match mixed::issue(env,driver){Some(v)=>v,None=>return (None,Ghost(None))};
    let block=if matches!(x.action,Move::At(Action::Submit(..))) {supply.take()} else {None};
    let ghost start=(*app,*journal);
    let (status,Ghost(chosen))=execute(&x,driver,app,journal,block.as_ref());
    let ghost end=(*app,*journal);
    let ghost coin=match chosen {Some(t)=>Some(t.word()),None=>None};
    let ghost observed=status;
    let ghost e=match observed {
        Status::Returned(_,_)=>{
            let row=driver.full().last();let a=row.public.0;
            if let Some(t)=chosen {assert(t.record().cut()==journal.rows().last());}
            assert(word::<K,C>(journal.rows().last(),a,coin));
            Some(crate::recorded_world::Step{key:(start,(x.command.local,x.command.poll),Move::At(a),coin),
                result:(end,row.public,row.private),signal:row.signal})
        },
        _=>None,
    };
    (Some((x,status)),Ghost(e))
}

/// Project the original cursor-inclusive record produced by committed_recorded.
/// Its source and target are the same application and journal on that call.
pub open spec fn project<'t,S,J,U,A>(e:mixed::Transition<(S,J,Cursor<'t>),(),U,A>)
    ->mixed::Transition<(S,J),Option<u16>,U,A>
{
    let (app,journal,cursor)=e.key.0;
    let coin=if e.result.1.0 is Submit {Some(fair_word::value(cursor.remaining().take(16)) as u16)} else {None};
    crate::recorded_world::Step{key:((app,journal),e.key.1,e.key.2,coin),
        result:((e.result.0.0,e.result.0.1),e.result.1,e.result.2),signal:e.signal}
}
}
