//! Stock response submission driven by a fixed rule on earlier addressed public reads.
use crate::{fair_cursor::{self,Cursor},fair_word,interval_policy::{self,Chosen,Source}};
use owned_application as real;
use real::selected_producer::Selected;
use committed_application as committed;
use confined_boundary::client::Primitives;
use issued_outputs::RawPort;
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {

pub type Action=(usize,bool,usize); // socket, enabled, requested bytes
pub type Wire=(Action,Seq<u8>);

pub struct Public {
    pub socket:usize,pub enabled:bool,pub width:usize,pub bytes:Vec<u8>,
}

pub open spec fn wires(h:Seq<Public>)->Seq<Wire> {
    h.map(|_:int,x:Public|((x.socket,x.enabled,x.width),x.bytes@))
}

/// The same configuration and equal wire histories select the same action.
/// The environment's private poll, reply and genuine result are absent here.
pub trait Policy {
    type Config;
    spec fn config(&self)->Self::Config;
    spec fn rule(c:Self::Config,h:Seq<Wire>)->Option<Action>;
    fn next(&self,h:&[Public])->(out:Option<Action>)
        ensures out==Self::rule(self.config(),wires(h@));
}

pub struct Driver<T:Policy> {policy:T,history:Vec<Public>}

impl<T:Policy> Driver<T> {
    pub closed spec fn config(&self)->T::Config {self.policy.config()}
    pub closed spec fn history(&self)->Seq<Wire> {wires(self.history@)}
    pub open spec fn selected(&self)->Option<Action> {T::rule(self.config(),self.history())}

    pub fn reads(&self)->(out:&[Public])
        ensures wires(out@)==self.history(),
    {self.history.as_slice()}

    fn remember(&mut self,a:Action,bytes:&Vec<u8>)
        ensures final(self).config()==old(self).config(),final(self).history()==old(self).history().push((a,bytes@)),
    {
        self.history.push(Public{socket:a.0,enabled:a.1,width:a.2,bytes:bytes.clone()});
        assert(self.history() =~= old(self).history().push((a,bytes@)));
    }

    pub fn new(policy:T)->(d:Self)
        ensures d.config()==policy.config(),d.history()==Seq::<Wire>::empty(),
    {
        let d=Driver{policy,history:Vec::new()};
        assert(d.history() =~= Seq::<Wire>::empty());
        d
    }
}

// An ordinary fixture policy with a data-dependent second read on another seat.
pub struct RegisteredPair;
impl Policy for RegisteredPair {
    type Config=();
    closed spec fn config(&self)->() {()}
    open spec fn rule(c:(),h:Seq<Wire>)->Option<Action> {
        if h.len()==0 {Some((0usize,true,2usize))}
        else if h.len()==1 {
            Some((1usize,true,if h[0].1==seq![0u8,0u8]{4usize}else{1usize}))
        } else {None}
    }
    fn next(&self,h:&[Public])->(out:Option<Action>) {
        if h.len()==0 {Some((0,true,2))}
        else if h.len()==1 {
            let bytes=&h[0].bytes;
            let both=bytes.len()==2 && bytes[0]==0 && bytes[1]==0;
            assert(both==(bytes@ =~= seq![0u8,0u8]));
            Some((1,true,if both{4}else{1}))
        } else {None}
    }
}

pub enum Step<K:committed::Checkpoint> {
    Stopped,Exhausted,Returned(Option<committed::Outcome>,Vec<u8>,bool,Ghost<Chosen<K>>),
}

pub fn step<'p,T:Policy,C:Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>>(
    driver:&mut Driver<T>,app:&mut committed::Sessions<'p,C,G,R,K,P>,
    journal:&mut committed::response_cut_observer::Journal<K>,poll:Option<usize>,cursor:&mut Cursor,
)->(out:Step<K>)
    requires old(cursor).valid(),old(app).valid(),old(journal).valid::<C>(),
        old(driver).selected() matches Some((s,_,k)) ==> (old(cursor).ready() ==> ({
            &&& old(app).pending(s).is_some() && 0<k<=4
            &&& old(app).seats()[s as int].account()->Active_0.order().ep().response==61440
        })),
    ensures final(app).valid(),final(journal).valid::<C>(),final(cursor).valid(),
        final(cursor).tape()==old(cursor).tape(),final(driver).config()==old(driver).config(),
        (out is Stopped)==old(driver).selected().is_none(),
        (out is Exhausted)==(old(driver).selected().is_some() && !old(cursor).ready()),
        !(out is Returned) ==> (*final(cursor)==*old(cursor) && *final(app)==*old(app)
            && *final(journal)==*old(journal) && *final(driver)==*old(driver)),
        out matches Step::Returned(status,bytes,delivered,certificate) ==> ({
            let t=certificate@;let rec=t.record();let c=rec.cut();
            let a=old(driver).selected().unwrap();let s=a.0;let enabled=a.1;let k=a.2;
            &&& old(driver).selected().is_some() && old(cursor).ready()
            &&& final(driver).history()==old(driver).history().push((a,bytes@))
            &&& final(cursor).position()==old(cursor).position()+16
            &&& final(cursor).remaining()==old(cursor).remaining().skip(16)
            &&& t.valid::<C>(s,256,61440,k) && t.word() as nat==fair_word::value(old(cursor).remaining().take(16))
            &&& rec.result()==status && rec.order()==old(app).seats()[s as int].account()->Active_0.order()
            &&& rec.before()==old(journal).rows() && final(journal).rows()==rec.before().push(c)
            &&& c.poll==poll && c.registered(committed::response_cut_observer::registration(old(app).seats(),poll))
            &&& bytes@==c.bytes && delivered==c.reply.is_some() && status.is_some()==enabled
            &&& !enabled ==> c.work.unwrap().prepared()==old(app).pending(s)
        }),
{
    let (socket,enabled,width)=match driver.policy.next(&driver.history){Some(a)=>a,None=>return Step::Stopped};
    let result=fair_cursor::committed_sample(app,journal,socket,enabled,poll,width,256,61440,cursor);
    match result {
        None=>Step::Exhausted,
        Some((status,bytes,delivered,certificate))=>{
            driver.remember((socket,enabled,width),&bytes);
            Step::Returned(status,bytes,delivered,certificate)
        },
    }
}


/// Apply the same fixed public rule to the real service's own earlier reads.
/// The source retains the genuine parked response across the observed call.
pub fn source_step<'p,'a,T:Policy,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,
    P:real::PrivatePort<Selected<'a,X,F>>>(
    driver:&mut Driver<T>,app:&mut real::Sessions<'p,C,G,R,Selected<'a,X,F>,P>,
    journal:&mut real::response_cut_observer::Journal<Selected<'a,X,F>>,deadlines:&mut real::Deadlines,
    poll:Option<usize>,word:u16,
)->(out:Option<(Option<real::Outcome>,Vec<u8>,bool,Ghost<Source<Selected<'a,X,F>>>)>)
    requires old(app).valid(),old(journal).valid::<C>(),crate::budget::table_bound(),
        old(driver).selected() matches Some((s,_,k)) ==> ({
            &&& old(app).pending(s).is_some() && 0<k<=4
            &&& old(app).seats()[s as int].account()->Active_0.order().ep().response==61440
        }),
    ensures final(app).valid(),final(journal).valid::<C>(),final(driver).config()==old(driver).config(),
        final(deadlines).first()==old(deadlines).first(),out.is_some()==old(driver).selected().is_some(),
        out.is_none() ==> (*final(driver)==*old(driver) && *final(app)==*old(app)
            && *final(journal)==*old(journal) && *final(deadlines)==*old(deadlines)),
        out matches Some(result) ==> ({
            let t=result.3@;let c=t.cut();let a=old(driver).selected().unwrap();let s=a.0;
            &&& final(driver).history()==old(driver).history().push((a,result.1@))
            &&& t.valid::<C>(s,256,61440,a.2) && t.record()==old(app).pending(s).unwrap()
            &&& t.order()==old(app).seats()[s as int].account()->Active_0.order()
            &&& c.poll==poll && c.registered(real::response_cut_observer::registration(old(app).seats(),poll))
            &&& final(journal).rows()==old(journal).rows().push(c)
            &&& result.1@==c.bytes && result.2==c.reply.is_some() && result.0.is_some()==a.1
            &&& c.initial_header()==(result.0==Some(real::Outcome::Published))
        }),
{
    let (socket,enabled,width)=match driver.policy.next(&driver.history){Some(a)=>a,None=>return None};
    let result=interval_policy::real_sample(app,journal,deadlines,socket,enabled,poll,width,256,61440,word);
    driver.remember((socket,enabled,width),&result.1);
    Some(result)
}

}
