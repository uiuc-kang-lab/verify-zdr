//! Call only the installed callbacks needed by the original selected route.
use crate::{causal_request, designation, dynamic_emission as send, emission, joint, public_history as public,
    raw_driver as raw, raw_history as journal, reserved_serial_controller as integrated, response_choice,
    schedule, serial_controller as controller, serial_dispatch as dispatch, timed};
use vstd::prelude::*;

verus! {

pub enum Kind { Physical, Halt, Launch, Ordinary }

pub open spec fn kind(action:journal::Choice) -> Kind {
    match action {
        journal::Choice::Original(timed::Action::Halt) => Kind::Halt,
        journal::Choice::Original(timed::Action::Ordinary(schedule::Action::NextLaunch)) => Kind::Launch,
        journal::Choice::Original(_) => Kind::Ordinary,
        _ => Kind::Physical,
    }
}

pub trait Runtime:integrated::RuntimeAction {
    fn kind(&self) -> (out:Kind)
        ensures out == kind(self.choice());
}

pub struct Rules {
    pub word:u64,
    pub request:causal_request::Route,
    pub response:response_choice::Route,
    pub designate:spec_fn(u64,raw::Public,joint::Bytes,nat)->designation::Role,
    pub emit:spec_fn(u64,raw::Public,joint::Bytes,emission::Action,Seq<send::Move>)->send::Move,
}

pub open spec fn fixed_rules<G>(installed:controller::Installed<G>) -> Rules {
    Rules { word:installed.word, request:installed.request, response:installed.response,
        designate:installed.base.designate, emit:installed.base.emit }
}

pub struct Calls {
    pub request:nat,
    pub response:nat,
    pub designate:nat,
    pub fallback:nat,
}

pub open spec fn zero() -> Calls { Calls { request:0,response:0,designate:0,fallback:0 } }

pub open spec fn plus(a:Calls,b:Calls) -> Calls {
    Calls { request:a.request+b.request,response:a.response+b.response,
        designate:a.designate+b.designate,fallback:a.fallback+b.fallback }
}

pub open spec fn marked(slot:dispatch::Slot) -> bool {
    !dispatch::launched(slot) && (slot.marked_honest || slot.marked_corrupt)
}

pub open spec fn requires_offer(r:Rules, h:raw::Public, t:joint::Bytes, c:journal::Choice) -> bool {
    match c {
        journal::Choice::Original(act) if kind(c) is Ordinary =>
            (r.request)(h,t,act).is_none() && (r.response)(h,t,act).is_none(),
        _ => false,
    }
}

pub open spec fn needed(r:Rules, slot:dispatch::Slot, h:raw::Public, t:joint::Bytes, c:journal::Choice) -> Calls {
    match kind(c) {
        Kind::Launch => if marked(slot) { zero() } else { Calls { designate:1,..zero() } },
        Kind::Ordinary => {
            let a = c->Original_0;
            if (r.request)(h,t,a).is_some() { Calls { request:1,..zero() } }
            else if (r.response)(h,t,a).is_some() { Calls { request:1,response:1,..zero() } }
            else { Calls { request:1,response:1,fallback:1,..zero() } }
        },
        _ => zero(),
    }
}

pub trait Callbacks<'a,T:public::ApplicationRow,A:Runtime> {
    spec fn rules(&self) -> Rules;
    spec fn owns(&self) -> spec_fn(Seq<send::Move>)->bool;
    spec fn calls(&self) -> Calls;

    fn request(&mut self, rows:&[public::Row<'a,T>], signal:&[u8], action:&A) -> (out:Option<usize>)
        requires kind(action.choice()) is Ordinary,
        ensures out == ((old(self).rules()).request)(public::modeled(rows@),signal@,action.choice()->Original_0),
            final(self).rules()==old(self).rules(), final(self).owns()==old(self).owns(),
            final(self).calls()==plus(old(self).calls(),Calls { request:1,..zero() });

    fn response(&mut self, rows:&[public::Row<'a,T>], signal:&[u8], action:&A) -> (out:Option<usize>)
        requires kind(action.choice()) is Ordinary,
        ensures out == ((old(self).rules()).response)(public::modeled(rows@),signal@,action.choice()->Original_0),
            final(self).rules()==old(self).rules(), final(self).owns()==old(self).owns(),
            final(self).calls()==plus(old(self).calls(),Calls { response:1,..zero() });

    fn designate(&mut self, rows:&[public::Row<'a,T>], signal:&[u8], index:usize) -> (corrupt:bool)
        ensures dispatch::role(corrupt) == ((old(self).rules()).designate)(
                old(self).rules().word,public::modeled(rows@),signal@,index as nat),
            final(self).rules()==old(self).rules(), final(self).owns()==old(self).owns(),
            final(self).calls()==plus(old(self).calls(),Calls { designate:1,..zero() });

    fn fallback(&mut self, rows:&[public::Row<'a,T>], signal:&[u8], action:&A,
        slot:dispatch::Slot,Ghost(own):Ghost<Seq<send::Move>>,
    ) -> (out:dispatch::Offer<'a>)
        requires kind(action.choice()) is Ordinary, dispatch::represents(slot,own),
            (old(self).owns())(own),
        ensures dispatch::represents_offer(out,((old(self).rules()).emit)(
                old(self).rules().word,public::modeled(rows@),signal@,action.choice()->Original_0,own)),
            final(self).rules()==old(self).rules(), final(self).owns()==old(self).owns(),
            final(self).calls()==plus(old(self).calls(),Calls { fallback:1,..zero() });
}

pub struct Lazy<C> {
    backend:C,
}

impl<C> Lazy<C> {
    pub fn start(backend:C) -> (out:Self)
        ensures out.backend()==backend,
    { Lazy { backend } }

    pub closed spec fn backend(&self) -> C { self.backend }

    pub fn into_backend(self) -> (backend:C)
        ensures backend == self.backend(),
    { self.backend }

    pub fn original<'a,T:public::ApplicationRow,A:Runtime,G>(
        &mut self, rows:&[public::Row<'a,T>], signal:&[u8], action:&A, slot:dispatch::Slot,
        Ghost(fixed):Ghost<controller::Installed<G>>, Ghost(own):Ghost<Seq<send::Move>>,
        Ghost(selected):Ghost<(joint::Bytes,joint::Bytes,journal::Choice)>,
    ) -> (out:controller::Cut<'a>)
        where C:Callbacks<'a,T,A>,
        requires action.choice()==selected.2, signal@==selected.1,
            dispatch::represents(slot,own), old(self).backend().rules()==fixed_rules(fixed),
            requires_offer(old(self).backend().rules(),public::modeled(rows@),signal@,selected.2)
                ==> (old(self).backend().owns())(own),
        ensures controller::typed_route(fixed,public::modeled(rows@),own,Some(selected),out),
            final(self).backend().rules()==old(self).backend().rules(),
            final(self).backend().owns()==old(self).backend().owns(),
            final(self).backend().calls()==plus(old(self).backend().calls(),
                needed(fixed_rules(fixed),slot,public::modeled(rows@),signal@,selected.2)),
    {
        match action.kind() {
            Kind::Physical => controller::Cut::NoOwnMove,
            Kind::Halt => controller::Cut::Halt,
            Kind::Launch => {
                let started = slot.honest || slot.ordinary;
                let corrupt = if !started && (slot.marked_honest || slot.marked_corrupt) {
                    false
                } else {
                    self.backend.designate(rows,signal,if started {1} else {0})
                };
                controller::Cut::Launch { corrupt }
            },
            Kind::Ordinary => {
                if let Some(i) = self.backend.request(rows,signal,action) {
                    controller::Cut::Routed(controller::Route::Request(i))
                } else if let Some(i) = self.backend.response(rows,signal,action) {
                    controller::Cut::Routed(controller::Route::Response(i))
                } else {
                    let offer = self.backend.fallback(rows,signal,action,slot,Ghost(own));
                    controller::Cut::Routed(controller::Route::Fallback(offer))
                }
            },
        }
    }
}

impl<'a,T:public::ApplicationRow,A:Runtime,G,C:Callbacks<'a,T,A>> integrated::Router<'a,T,A,G> for Lazy<C> {
    open spec fn ready(&self, fixed:controller::Installed<G>, own:Seq<send::Move>,
        view:raw::Public, signal:joint::Bytes, choice:journal::Choice) -> bool {
        &&& self.backend().rules()==fixed_rules(fixed)
        &&& requires_offer(self.backend().rules(),view,signal,choice) ==> (self.backend().owns())(own)
    }

    open spec fn meter(&self) -> Calls { self.backend().calls() }

    open spec fn branch_charge(&self, slot:dispatch::Slot, view:raw::Public,
        signal:joint::Bytes, choice:journal::Choice) -> Calls {
        needed(self.backend().rules(),slot,view,signal,choice)
    }

    fn classify(
        &mut self, rows:&[public::Row<'a,T>], signal:&[u8], action:&A, slot:dispatch::Slot,
        Ghost(fixed):Ghost<controller::Installed<G>>, Ghost(own):Ghost<Seq<send::Move>>,
        Ghost(selected):Ghost<(joint::Bytes,joint::Bytes,journal::Choice)>,
    ) -> (cut:controller::Cut<'a>)
    {
        self.original::<T,A,G>(rows,signal,action,slot,Ghost(fixed),Ghost(own),Ghost(selected))
    }
}

} // verus!
