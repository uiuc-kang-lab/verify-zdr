//! An installed serial seat and its host share one reserved public journal.
use alloc::vec::Vec;
use crate::{causal_request as request, common, dynamic_emission as send, emission,
    host_consult as consult, joint, ordinary, prompt_gate as gate, prompt_history as history,
    public_history as public, raw_driver as raw, raw_history as journal,
    reserved_history as reserved, serial_controller as controller, serial_dispatch as dispatch,
    serial_work as work};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub trait RuntimeAction:consult::Action {
    fn ordinary(&self) -> (result:bool)
        ensures result == (self.choice() is Original);
}

// The caller's router sees the same borrowed public view and actual
// selected original action. Its own execution is an independent cost.
pub trait Router<'a,T:public::ApplicationRow,A:RuntimeAction,G> {
    fn classify(
        &mut self, rows:&[public::Row<'a,T>], signal:&[u8], action:&A,
        Ghost(fixed):Ghost<controller::Installed<G>>, Ghost(own):Ghost<Seq<send::Move>>,
        Ghost(selected):Ghost<(joint::Bytes,joint::Bytes,journal::Choice)>,
    ) -> (cut:controller::Cut<'a>)
        requires action.choice()==selected.2, selected.2 is Original, signal@==selected.1,
        ensures controller::typed_route(fixed,public::modeled(rows@),own,Some(selected),cut);
}

pub open spec fn allowed_launch(s:dispatch::Slot, selected:Option<(joint::Bytes,joint::Bytes,journal::Choice)>) -> bool {
    (selected matches Some((_,_,journal::Choice::Original(crate::timed::Action::Ordinary(
        crate::schedule::Action::NextLaunch))))) ==> !dispatch::launched(s)
}

proof fn admitted_cut<G>(fixed:controller::Installed<G>, before:request::Journal,
    own:Seq<send::Move>, cache:dispatch::Slot, slots:Seq<gate::Gate>,
    selected:Option<(joint::Bytes,joint::Bytes,journal::Choice)>, cut:controller::Cut)
    requires controller::typed_route(fixed,request::projected(before),own,selected,cut),
        allowed_launch(cache,selected),
    ensures dispatch::recordable(cache,dispatch::decision(cache,controller::propose(slots,fixed.word,fixed.limit,cut))),
{
    match cut {
        controller::Cut::Launch { .. } => { assert(!dispatch::launched(cache)); },
        _ => {},
    }
}

pub struct Integrated<'a,T:public::ApplicationRow> {
    seat:controller::Seat,
    public:reserved::Reserved<'a,T>,
    noticed:bool,
}

impl<'a,T:public::ApplicationRow> Integrated<'a,T> {
    pub closed spec fn projection(&self) -> raw::Public { self.public.model() }
    pub closed spec fn capacity(&self) -> nat { self.public.capacity() }
    pub closed spec fn fuel(&self) -> nat { self.public.fuel() }
    pub closed spec fn slots(&self) -> Seq<gate::Gate> { self.seat.slots() }
    pub closed spec fn own_cache(&self) -> dispatch::Slot { self.seat.own_cache() }
    pub closed spec fn seen(&self) -> bool { self.noticed }
    pub closed spec fn funded(&self) -> bool { self.public.valid() }
    pub closed spec fn seat_matches<G>(&self,fixed:controller::Installed<G>,prior:request::Journal,own:Seq<send::Move>)
        -> bool {
        self.seat.well_formed(fixed,prior,own)
    }

    pub open spec fn at<G>(&self,fixed:controller::Installed<G>,prior:request::Journal,s:common::State<G>) -> bool {
        &&& self.funded()
        &&& self.seat_matches(fixed,prior,s.own)
        &&& self.projection()==public::project(s.app.history)
        &&& self.projection()==request::projected(prior)
        &&& self.seen() == !(self.slots()[0] is Processing)
    }

    pub fn start<G>(
        storage:Vec<public::Row<'a,T>>, word:u64, limit:Option<u64>, fuel:usize,
        Ghost(fixed):Ghost<controller::Installed<G>>, Ghost(initial):Ghost<common::State<G>>,
    ) -> (out:Option<Self>)
        requires fixed.word==word, fixed.limit==limit, initial.app.history.len()==0, initial.own.len()==0,
        ensures out.is_some()==(fuel as nat<=storage@.len()),
            out matches Some(c) ==> c.at(fixed,seq![],initial) && c.fuel()==fuel
                && c.capacity()==storage@.len() && !c.seen(),
    {
        proof {
            assert(storage@.take(0) =~= Seq::empty());
            assert(initial.app.history =~= Seq::empty());
            assert(initial.own =~= Seq::empty());
            assert(public::project(initial.app.history) =~= Seq::empty());
            assert(public::modeled(storage@.take(0)) =~= Seq::empty());
            assert(history::lookup::<request::Original>(1,seq![]) =~= seq![gate::Gate::Processing]);
        }
        match reserved::Reserved::from_initialized(storage,0,fuel,Ghost(initial.app.history)) {
            None => None,
            Some(public) => Some(Integrated {seat:controller::Seat::start(word,limit),public,noticed:false}),
        }
    }

    // Only a trusted delivered completion notice is an input here.
    // Polls, no-result events and malformed records stay at ingress.
    pub fn notice<G>(&mut self,n:gate::Notice, Ghost(fixed):Ghost<controller::Installed<G>>,
        Ghost(prior):Ghost<request::Journal>, Ghost(s):Ghost<common::State<G>>)
        -> (retained:bool)
        requires old(self).at(fixed,prior,s),
        ensures retained==(!old(self).seen() && n.session==0),
            final(self).at(fixed,if retained { work::append_notice(prior,n) } else { prior },s),
            final(self).fuel()==old(self).fuel(), final(self).capacity()==old(self).capacity(),
            final(self).projection()==old(self).projection(),
            final(self).seen()==(old(self).seen() || retained),
    {
        if self.noticed || n.session!=0 {
            false
        } else {
            let ghost slots = self.seat.slots();
            let row = history::Row::Seen(history::Public::Prompt(n));
            self.seat.observe(&row,Ghost(prior));
            self.noticed=true;
            proof {
                work::notice_raw(prior,n);
                crate::controller::append_one(prior,slots,row);
                assert(self.seat.slots()[0] == gate::Gate::Ready(n.accepted));
            }
            true
        }
    }

    pub fn select<'s,A:RuntimeAction,H:consult::FixedHost<'a,T,A>,P:Primitives,G>(
        &self, host:&mut H, mode:consult::Mode<'s,A>, Ghost(fixed):Ghost<controller::Installed<G>>,
        Ghost(prior):Ghost<request::Journal>, Ghost(p):Ghost<common::Source<P,G>>, Ghost(s):Ghost<common::State<G>>,
    ) -> (out:Option<A>)
        requires self.at(fixed,prior,s), self.fuel()>0, consult::matches_cut(mode,p,s),
            forall|h:raw::Public, sig:joint::Bytes| #[trigger] (old(host).program())(h,sig)==(p.observer.host)(h,sig).0,
        ensures out.is_some()==ordinary::choice(p,s.app).is_some(),
            out matches Some(a) ==> a.choice()==ordinary::choice(p,s.app).unwrap().2,
            final(host).program()==old(host).program(),
            final(host).calls()==old(host).calls()+consult::fresh(p,s),
    {
        consult::select::<T,A,H,P,G>(host,self.public.view(),mode,Ghost(p),Ghost(s))
    }

    pub fn advance<A:RuntimeAction,R:Router<'a,T,A,G>,D:Hash,P:Primitives,G>(
        &mut self, router:&mut R, action:&A, signal:&[u8], observation:Option<public::Row<'a,T>>,
        Ghost(fixed):Ghost<controller::Installed<G>>, Ghost(prior):Ghost<request::Journal>,
        Ghost(p):Ghost<common::Source<P,G>>, Ghost(s):Ghost<common::State<G>>, Ghost(epochs):Ghost<emission::Epochs>,
    ) -> (out:(dispatch::Decision<'a>,work::CutWork,Ghost<request::Journal>))
        requires ({
            let selected = ordinary::choice(p,s.app);
            let next = common::step::<_,D,_,_>(controller::lower(fixed,prior),fixed.word,epochs,p,s);
            &&& old(self).at(fixed,prior,s) && old(self).fuel()>0
            &&& selected.is_some() && action.choice()==selected.unwrap().2 && signal@==selected.unwrap().1
            &&& allowed_launch(old(self).own_cache(),selected)
            &&& observation.is_some()==(s.app.history!=next.app.history)
            &&& observation matches Some(r) ==> r.model()==public::row(next.app.history.last())
        }),
        ensures ({
            let program = controller::lower(fixed,prior);
            let selected = ordinary::choice(p,s.app);
            let next = common::step::<_,D,_,_>(program,fixed.word,epochs,p,s);
            let (decision,charge,new_prior) = out;
            &&& final(self).at(fixed,new_prior@,next)
            &&& final(self).fuel()+1==old(self).fuel()
            &&& final(self).capacity()==old(self).capacity()
            &&& final(self).seen()==old(self).seen()
            &&& dispatch::move_of(decision)==dispatch::original_move(program,fixed.word,
                request::projected(prior),s.own,selected)
            &&& next.own == dispatch::append(s.own,decision)
            &&& next.attempts == match dispatch::move_of(decision) {
                Some(m) => common::journal(epochs,m,s.attempts),
                None => s.attempts,
            }
            &&& next.app.history.len()==s.app.history.len()+work::bit(charge.appended)
            &&& next.own.len()==s.own.len()+work::bit(charge.own)
            &&& next.attempts.len()==s.attempts.len()+work::bit(charge.attempt)
            &&& !(charge.request && charge.response)
            &&& new_prior@.len()==prior.len()+work::bit(charge.request)+work::bit(charge.appended)
        }),
    {
        hide(common::step);
        hide(controller::lower);
        let ghost original = ordinary::choice(p,s.app);
        let cut = if action.ordinary() {
            router.classify(self.public.view(),signal,action,Ghost(fixed),Ghost(s.own),Ghost(original.unwrap()))
        } else {
            controller::Cut::NoOwnMove
        };
        let ghost input = cut;
        let ghost program = controller::lower(fixed,prior);
        let ghost n = common::step::<_,D,_,_>(program,fixed.word,epochs,p,s);
        let ghost selected_prior = controller::prior_after(prior,input);
        let ghost before = self.seat.slots();
        let request = match &cut { controller::Cut::Routed(controller::Route::Request(_)) => true, _=>false };
        let response = match &cut { controller::Cut::Routed(controller::Route::Response(_)) => true, _=>false };
        proof {
            admitted_cut(fixed,prior,s.own,self.seat.own_cache(),before,original,input);
        }
        let decision = self.seat.step::<D,P,G>(cut,Ghost(fixed),Ghost(prior),Ghost(s),Ghost(p),Ghost(epochs));
        let appended = self.public.sync_step::<u64,D,P,G>(observation,Ghost(program),Ghost(fixed.word),
            Ghost(epochs),Ghost(p),Ghost(s));
        let charged = work::flags(&decision,request,response,appended);
        let ghost after = work::add_raw(selected_prior,s.app.history,n.app.history);
        proof {
            public::transition::<_,_,D,_>(program,fixed.word,epochs,p,s);
            work::selection_raw(prior,input);
            work::raw_reconcile(self.seat.slots(),selected_prior,s.app.history,n.app.history);
            if let controller::Cut::Routed(controller::Route::Request(i)) = input {
                crate::controller::append_one(prior,before,history::Row::<request::Original>::OwnSelect(i));
                assert(self.seat.slots()==gate::act(before,gate::Stimulus::Select(i)).0);
            } else {
                assert(self.seat.slots()==before);
            }
            assert((self.seat.slots()[0] is Processing) == (before[0] is Processing));
        }
        (decision,charged,Ghost(after))
    }

    pub fn turn<'s,A:RuntimeAction,H:consult::FixedHost<'a,T,A>,R:Router<'a,T,A,G>,D:Hash,P:Primitives,G>(
        &mut self, host:&mut H, router:&mut R, mode:consult::Mode<'s,A>, signal:&[u8],
        observation:Option<public::Row<'a,T>>, Ghost(fixed):Ghost<controller::Installed<G>>,
        Ghost(prior):Ghost<request::Journal>, Ghost(p):Ghost<common::Source<P,G>>, Ghost(s):Ghost<common::State<G>>,
        Ghost(epochs):Ghost<emission::Epochs>,
    ) -> (out:Option<(dispatch::Decision<'a>,work::CutWork,Ghost<request::Journal>)>)
        requires ({
            let selected = ordinary::choice(p,s.app);
            let n = common::step::<_,D,_,_>(controller::lower(fixed,prior),fixed.word,epochs,p,s);
            &&& old(self).at(fixed,prior,s) && old(self).fuel()>0
            &&& consult::matches_cut(mode,p,s)
            &&& forall|h:raw::Public, sig:joint::Bytes|
                #[trigger] (old(host).program())(h,sig)==(p.observer.host)(h,sig).0
            &&& selected.is_some() ==> signal@==selected.unwrap().1
            &&& allowed_launch(old(self).own_cache(),selected)
            &&& observation.is_some()==(s.app.history!=n.app.history)
            &&& observation matches Some(r) ==> r.model()==public::row(n.app.history.last())
        }),
        ensures ({
            let selected = ordinary::choice(p,s.app);
            let program = controller::lower(fixed,prior);
            let n = common::step::<_,D,_,_>(program,fixed.word,epochs,p,s);
            &&& final(host).program()==old(host).program()
            &&& final(host).calls()==old(host).calls()+consult::fresh(p,s)
            &&& out.is_some()==selected.is_some()
            &&& final(self).capacity()==old(self).capacity()
            &&& final(self).seen()==old(self).seen()
            &&& match out {
                Some((d,w,j)) => {
                    &&& final(self).at(fixed,j@,n)
                    &&& final(self).fuel()+1==old(self).fuel()
                    &&& dispatch::move_of(d)==dispatch::original_move(program,fixed.word,
                        request::projected(prior),s.own,selected)
                    &&& n.app.history.len()==s.app.history.len()+work::bit(w.appended)
                    &&& n.own.len()==s.own.len()+work::bit(w.own)
                    &&& n.attempts.len()==s.attempts.len()+work::bit(w.attempt)
                },
                None => final(self).at(fixed,prior,s) && final(self).fuel()==old(self).fuel(),
            }
        }),
    {
        match self.select::<A,H,P,G>(host,mode,Ghost(fixed),Ghost(prior),Ghost(p),Ghost(s)) {
            Some(action) => Some(self.advance::<A,R,D,P,G>(router,&action,signal,observation,
                Ghost(fixed),Ghost(prior),Ghost(p),Ghost(s),Ghost(epochs))),
            None => None,
        }
    }
}

} // verus!
