//! Borrow the original public projection and append only its reached new row.
use crate::{actors, common, demand, emission, joint, machine, mixed, ordinary,
    raw_driver as raw, raw_history as journal, wire_port::Read};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;
use alloc::vec::Vec;

verus! {

pub open spec fn project(h:journal::Full) -> raw::Public {
    raw::public(joint::host_history(h))
}

pub open spec fn row(r:joint::Round<journal::Event>) -> (joint::Bytes,raw::Visible) {
    (r.signal,raw::event(r.public))
}

pub proof fn append_projection(h:journal::Full,r:joint::Round<journal::Event>)
    ensures project(h.push(r))==project(h).push(row(r)),
{
    assert(joint::host_history(h.push(r)) =~= joint::host_history(h).push((r.signal,r.public)));
    assert(project(h.push(r)) =~= project(h).push(row(r)));
}

pub open spec fn one_row(before:journal::Full,after:journal::Full) -> bool {
    after==before || after==before.push(after.last())
}

proof fn raw_return<T,K,B,C,G>(
    p:raw::Setup<T,K,B,C,G>, s:raw::State<T,B,K,C,G>, e:machine::Event,
)
    ensures one_row(s.history,raw::accept(p,s,e).history),
{
    if !raw::stop(p,s) {
        let choice=journal::turn(raw::lift(p.observer),s.history).0.unwrap().2;
        match choice {
            journal::Choice::Original(_) => {},
            journal::Choice::Receive(_) => {},
            journal::Choice::Finish(_) => {},
        }
    }
}

pub proof fn raw_choice<P:Primitives,D:Hash,G>(
    p:common::Source<P,G>, s:common::App<G>, e:machine::Event,
)
    requires ordinary::choice(p,s) matches Some((_,_,choice)) && !(choice is Original),
    ensures one_row(s.history,ordinary::take::<D,_,_,_,_>(p,s,e).history),
{
    let w=ordinary::raw(p,s,s.src);
    let cfg=ordinary::unit::<D,_,_,_,_>(p,s,s.src,machine::Command::Local);
    raw_return(cfg,w,e);
}

pub proof fn transition<Seed,P:Primitives,D:Hash,G>(
    program:common::Program<Seed,G>, seed:Seed, epochs:emission::Epochs, p:common::Source<P,G>, s:common::State<G>,
)
    ensures ({
        let n=common::step::<_,D,_,_>(program,seed,epochs,p,s);
        &&& one_row(s.app.history,n.app.history)
        &&& n.app.history==s.app.history ==> project(n.app.history)==project(s.app.history)
        &&& n.app.history!=s.app.history
            ==> project(n.app.history)==project(s.app.history).push(row(n.app.history.last()))
    }),
{
    let n=common::step::<_,D,_,_>(program,seed,epochs,p,s);
    match ordinary::choice(p,s.app) {
        None => {},
        Some((_,_,journal::Choice::Original(_))) => {},
        Some(_) => { raw_choice::<P,D,G>(p,s.app,machine::Event::Local); },
    }
    if n.app.history!=s.app.history {
        append_projection(s.app.history,n.app.history.last());
    }
}

pub proof fn run_budget<Seed,P:Primitives,D:Hash,G>(
    program:common::Program<Seed,G>, seed:Seed, epochs:emission::Epochs, p:common::Source<P,G>, s:common::State<G>,
    fuel:nat,
)
    ensures ({
        let initial=project(s.app.history);
        let stopped=project(common::run::<_,D,_,_>(program,seed,epochs,p,s,fuel).app.history);
        &&& initial.len() <= stopped.len() <= initial.len()+fuel
        &&& stopped.take(initial.len() as int)==initial
    }),
    decreases fuel,
{
    let initial=project(s.app.history);
    let stopped=project(common::run::<_,D,_,_>(program,seed,epochs,p,s,fuel).app.history);
    if fuel>0 && ordinary::choice(p,s.app).is_some() {
        let n=common::step::<_,D,_,_>(program,seed,epochs,p,s);
        let next=project(n.app.history);
        transition::<_,_,D,_>(program,seed,epochs,p,s);
        run_budget::<_,_,D,_>(program,seed,epochs,p,n,(fuel-1) as nat);
        assert(next.take(initial.len() as int) =~= initial);
        assert(stopped.take(initial.len() as int) =~= next.take(initial.len() as int));
    } else { assert(stopped =~= initial); }
}

// The typed application descriptor supplies the original visible application
// event. The projection needs only a loan of it, including its public payload.
pub trait ApplicationRow {
    spec fn public_event(&self) -> actors::Event;
}

pub enum RawReturn<'a> {
    Bytes(&'a [u8]),
    Eof,
    Interrupted,
    Failed,
}

impl<'a> RawReturn<'a> {
    pub open spec fn model(self) -> raw::Returned {
        match self {
            RawReturn::Bytes(b) => raw::Returned::Bytes(b@),
            RawReturn::Eof => raw::Returned::Eof,
            RawReturn::Interrupted => raw::Returned::Interrupted,
            RawReturn::Failed => raw::Returned::Failed,
        }
    }
}

pub enum Event<'a,T:ApplicationRow> {
    Physical(Read,usize,usize,RawReturn<'a>),
    Application(&'a T),
}

pub struct Row<'a,T:ApplicationRow> {
    pub signal:&'a [u8],
    pub event:Event<'a,T>,
}

impl<'a,T:ApplicationRow> Row<'a,T> {
    pub open spec fn model(&self) -> (joint::Bytes,raw::Visible) {
        (self.signal@,match self.event {
            Event::Physical(ticket,cut,need,r) => raw::Visible::Physical(ticket,cut,need,r.model()),
            Event::Application(r) => raw::Visible::Application(r.public_event()),
        })
    }
}

pub fn physical_row<'a,T:ApplicationRow>(signal:&'a [u8], returned:&'a journal::Physical) -> (out:Row<'a,T>)
    ensures out.model()==row(journal::row(signal@,*returned)),
{
    let payload=match &returned.returned {
        demand::RawRow::Bytes(bytes) => RawReturn::Bytes(bytes.as_slice()),
        demand::RawRow::Eof => RawReturn::Eof,
        demand::RawRow::Interrupted => RawReturn::Interrupted,
        demand::RawRow::Failed => RawReturn::Failed,
    };
    Row {
        signal,
        event:Event::Physical(returned.ticket,returned.cut,returned.demand,payload),
    }
}

pub open spec fn modeled<'a,T:ApplicationRow>(rows:Seq<Row<'a,T>>) -> raw::Public {
    rows.map(|_:int,r:Row<'a,T>| r.model())
}

pub struct Cache<'a,T:ApplicationRow> {
    rows:Vec<Row<'a,T>>,
}

impl<'a,T:ApplicationRow> Cache<'a,T> {
    pub closed spec fn model(&self) -> raw::Public { modeled(self.rows@) }
    pub closed spec fn size(&self) -> nat { self.rows@.len() }

    pub fn empty() -> (out:Self)
        ensures out.model()==seq![], out.size()==0,
    {
        let out=Cache { rows:Vec::new() };
        assert(out.model() =~= Seq::empty());
        out
    }

    pub fn from_retained(rows:Vec<Row<'a,T>>, Ghost(before):Ghost<journal::Full>) -> (out:Self)
        requires modeled(rows@)==project(before),
        ensures out.model()==project(before), out.size()==rows@.len(),
    {
        Cache { rows }
    }

    pub fn view(&self) -> (out:&[Row<'a,T>])
        ensures modeled(out@)==self.model(), out@.len()==self.size(),
    {
        self.rows.as_slice()
    }

    pub fn accept(
        &mut self, next:Option<Row<'a,T>>, Ghost(before):Ghost<journal::Full>, Ghost(after):Ghost<journal::Full>,
    ) -> (pushed:bool)
        requires old(self).model()==project(before), one_row(before,after),
            next.is_some()==(before!=after),
            next matches Some(r) ==> r.model()==row(after.last()),
        ensures final(self).model()==project(after),
            final(self).model().take(old(self).size() as int)==old(self).model(),
            pushed==(before!=after), final(self).size()==old(self).size()+if pushed { 1nat } else { 0nat },
    {
        let ghost prior=self.rows@;
        if let Some(r)=next {
            let ghost value=r.model();
            self.rows.push(r);
            proof {
                append_projection(before,after.last());
                assert(modeled(self.rows@) =~= modeled(prior).push(value));
                assert(modeled(self.rows@).take(prior.len() as int) =~= modeled(prior));
            }
            true
        } else {
            false
        }
    }
}

pub fn sync_step<'a,T:ApplicationRow,Seed,P:Primitives,D:Hash,G>(
    cache:&mut Cache<'a,T>, observed:Option<Row<'a,T>>,
    Ghost(program):Ghost<common::Program<Seed,G>>, Ghost(seed):Ghost<Seed>, Ghost(epochs):Ghost<emission::Epochs>,
    Ghost(source):Ghost<common::Source<P,G>>, Ghost(current):Ghost<common::State<G>>,
) -> (pushed:bool)
    requires ({
        let before=current.app.history;
        let after=common::step::<_,D,_,_>(program,seed,epochs,source,current).app.history;
        &&& old(cache).model()==project(before)
        &&& observed.is_some()==(before!=after)
        &&& observed matches Some(r) ==> r.model()==row(after.last())
    }),
    ensures ({
        let before=current.app.history;
        let after=common::step::<_,D,_,_>(program,seed,epochs,source,current).app.history;
        &&& final(cache).model()==common::record(
            common::step::<_,D,_,_>(program,seed,epochs,source,current),seq![]).history
        &&& final(cache).model().take(old(cache).size() as int)==old(cache).model()
        &&& pushed==(before!=after)
        &&& final(cache).size()==old(cache).size()+if pushed { 1nat } else { 0nat }
    }),
{
    let ghost before=current.app.history;
    let ghost after=common::step::<_,D,_,_>(program,seed,epochs,source,current).app.history;
    proof { transition::<_,_,D,_>(program,seed,epochs,source,current); }
    cache.accept(observed,Ghost(before),Ghost(after))
}

pub fn indexed<'r,'a,T:ApplicationRow>(rows:&'r [Row<'a,T>], at:usize) -> (out:Option<&'r Row<'a,T>>)
    ensures out.is_some()==(at<rows@.len()),
        out matches Some(r) ==> r.model()==modeled(rows@)[at as int],
{
    if at<rows.len() { Some(&rows[at]) } else { None }
}

pub trait Host<'a,T:ApplicationRow> {
    type Output;
    spec fn callback(&self) -> spec_fn(raw::Public,joint::Bytes)->(journal::Choice,mixed::Trace);
    spec fn output(&self,actual:Self::Output) -> (journal::Choice,mixed::Trace);

    fn select(&mut self, rows:&[Row<'a,T>], signal:&[u8]) -> (actual:Self::Output)
        ensures final(self).output(actual)==(old(self).callback())(modeled(rows@),signal@);
}

pub fn selected_host<'a,T:ApplicationRow,H:Host<'a,T>,P:Primitives,G>(
    host:&mut H, cache:&Cache<'a,T>, signal:&[u8],
    Ghost(p):Ghost<common::Source<P,G>>, Ghost(s):Ghost<common::State<G>>,
) -> (result:H::Output)
    requires cache.model()==project(s.app.history), old(host).callback()==p.observer.host,
    ensures final(host).output(result)==(p.observer.host)(common::record(s,signal@).history,signal@),
{
    host.select(cache.view(),signal)
}

pub proof fn original_choice<P:Primitives,G>(
    p:common::Source<P,G>, s:common::State<G>, h:raw::Public,
    input:joint::Bytes, signal:joint::Bytes,
)
    requires h==project(s.app.history), s.app.problem.is_none(), s.app.tape.len()>0, s.app.held.is_none(),
        (p.observer.env)(raw::full(s.app.history)).0==Some((input,signal)),
    ensures ordinary::choice(p,s.app)==Some((input,signal,(p.observer.host)(h,signal).0)),
{}

pub proof fn original_inputs<Seed,G>(
    program:common::Program<Seed,G>, seed:Seed, s:common::State<G>, h:raw::Public,
    input:joint::Bytes, signal:joint::Bytes, action:emission::Action,
)
    requires h==project(s.app.history),
    ensures (program.host)(seed,h,signal)==(program.host)(seed,common::record(s,signal).history,signal),
        common::ask(program,seed,h,signal,action,s.own)
            ==common::at_cut(program,seed,common::record(s,signal).history,input,signal,action,s.own),
{}

} // verus!
