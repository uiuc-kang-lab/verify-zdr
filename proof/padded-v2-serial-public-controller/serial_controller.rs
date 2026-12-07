//! Executable serial proposal and dispatch on the existing public route.
use crate::{causal_request as request, common, controller as prompt, designation, dynamic_emission as send,
    emission, ideal_sender as sender, joint, ordinary, prompt_gate as gate, prompt_history as history,
    raw_driver as raw, raw_history, response_choice as response, schedule, serial_dispatch as dispatch, timed};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub enum Route<'a> {
    Request(usize),
    Response(usize),
    Fallback(dispatch::Offer<'a>),
}

pub enum Cut<'a> {
    NoOwnMove,
    Halt,
    Launch { corrupt:bool },
    Routed(Route<'a>),
}

#[verifier::reject_recursive_types(G)]
pub struct Installed<G> {
    pub base:common::Program<u64,G>,
    pub request:request::Route,
    pub response:response::Route,
    pub word:u64,
    pub limit:Option<u64>,
}

pub open spec fn lower<G>(fixed:Installed<G>, prior:request::Journal) -> common::Program<u64,G> {
    let response_program = response::with_response(fixed.base,fixed.response,response::threshold(fixed.limit));
    request::at(response_program,1,prior,fixed.request)
}

pub proof fn original_source<P:Primitives,G>(
    fixed:Installed<G>, prior:request::Journal, environment:common::Environment, service:send::Platform<P>,
)
    ensures common::connect(lower(fixed,prior),fixed.word,environment,service)
        == common::connect(fixed.base,fixed.word,environment,service),
{}

pub open spec fn typed_route<'a,G>(
    fixed:Installed<G>, view:raw::Public, own:Seq<send::Move>,
    original:Option<(joint::Bytes,joint::Bytes,raw_history::Choice)>, supplied:Cut<'a>,
) -> bool {
    match original {
        Some((_,signal,raw_history::Choice::Original(action))) =>
            if action matches timed::Action::Ordinary(schedule::Action::NextLaunch) {
                supplied matches Cut::Launch {corrupt} && {
                    let j = send::starts(own);
                    (!own.contains(send::Move::Mark(j,designation::Role::Honest))
                        && !own.contains(send::Move::Mark(j,designation::Role::Corrupt)))
                    ==> dispatch::role(corrupt) == (fixed.base.designate)(fixed.word,view,signal,j)
                }
            } else if action is Halt { supplied is Halt }
            else {
                match (fixed.request)(view,signal,action) {
                    Some(i) => supplied == Cut::Routed(Route::Request(i)),
                    None => match (fixed.response)(view,signal,action) {
                        Some(i) => supplied == Cut::Routed(Route::Response(i)),
                        None => supplied matches Cut::Routed(Route::Fallback(offer))
                            && dispatch::represents_offer(offer,(fixed.base.emit)(fixed.word,view,signal,action,own)),
                    },
                }
            },
        _ => supplied is NoOwnMove,
    }
}

pub open spec fn propose<'a>(slots:Seq<gate::Gate>, word:u64, limit:Option<u64>, supplied:Cut<'a>)
    -> dispatch::Selected<'a> {
    match supplied {
        Cut::NoOwnMove => dispatch::Selected::NoOwnMove,
        Cut::Halt => dispatch::Selected::Halt,
        Cut::Launch {corrupt} => dispatch::Selected::Launch{corrupt},
        Cut::Routed(Route::Request(i)) => match gate::act(slots,gate::Stimulus::Select(i)).1 {
            gate::Decision::Wait => dispatch::Selected::Act(dispatch::Offer::Other),
            gate::Decision::Request(index,enabled) =>
                dispatch::Selected::Act(dispatch::Offer::Send{index,flow:sender::Flow::Request,enabled}),
        },
        Cut::Routed(Route::Response(index)) =>
            dispatch::Selected::Act(dispatch::Offer::Send{index,flow:sender::Flow::Response,enabled:response::below(word,limit)}),
        Cut::Routed(Route::Fallback(offer)) => dispatch::Selected::Act(offer),
    }
}

pub open spec fn prompt_after<'a>(slots:Seq<gate::Gate>, supplied:Cut<'a>) -> Seq<gate::Gate> {
    match supplied {
        Cut::Routed(Route::Request(i)) => gate::act(slots,gate::Stimulus::Select(i)).0,
        _ => slots,
    }
}

pub open spec fn prior_after<'a>(prior:request::Journal, supplied:Cut<'a>) -> request::Journal {
    match supplied {
        Cut::Routed(Route::Request(i)) => prior.push(history::Row::OwnSelect(i)),
        _ => prior,
    }
}

pub proof fn selected_proposal<'a,G>(
    fixed:Installed<G>, slots:Seq<gate::Gate>, prior:request::Journal, view:raw::Public,
    own:Seq<send::Move>, action:Option<(joint::Bytes,joint::Bytes,raw_history::Choice)>, supplied:Cut<'a>,
)
    requires slots == history::lookup(1,prior), view == request::projected(prior),
        typed_route(fixed,view,own,action,supplied),
    ensures dispatch::selected_as(lower(fixed,prior),fixed.word,view,own,action,
        propose(slots,fixed.word,fixed.limit,supplied)),
{
    assert(request::slots_at(1,prior,view) == slots);
    if let Cut::Routed(Route::Request(i)) = supplied {
        match gate::act(slots,gate::Stimulus::Select(i)).1 {
            gate::Decision::Wait => {},
            gate::Decision::Request(_,_) => {},
        }
    }
}

proof fn preserves_prompt<'a>(slots:Seq<gate::Gate>, prior:request::Journal, supplied:Cut<'a>)
    requires slots == history::lookup(1,prior), slots.len() == 1,
    ensures prompt_after(slots,supplied) == history::lookup(1,prior_after(prior,supplied)),
        prompt_after(slots,supplied).len() == 1,
{
    if let Cut::Routed(Route::Request(i)) = supplied {
        prompt::append_one(prior,slots,history::Row::<request::Original>::OwnSelect(i));
    }
}

pub struct Seat {
    prompt: prompt::Controller,
    dispatch: dispatch::Slot,
    word: u64,
    limit: Option<u64>,
}

impl Seat {
    pub closed spec fn slots(&self) -> Seq<gate::Gate> { self.prompt.slots() }
    pub closed spec fn own_cache(&self) -> dispatch::Slot { self.dispatch }
    pub closed spec fn word(&self) -> u64 { self.word }
    pub closed spec fn limit(&self) -> Option<u64> { self.limit }

    pub open spec fn well_formed<G>(&self, fixed:Installed<G>, prior:request::Journal, own:Seq<send::Move>) -> bool {
        &&& self.word() == fixed.word && self.limit() == fixed.limit
        &&& self.slots().len() == 1 && self.slots() == history::lookup(1,prior)
        &&& dispatch::represents(self.own_cache(),own)
    }

    pub fn start(word:u64,limit:Option<u64>) -> (seat:Self)
        ensures seat.word() == word, seat.limit() == limit, seat.slots() == history::lookup::<request::Original>(1,seq![]),
            seat.slots().len() == 1, dispatch::represents(seat.own_cache(),seq![]),
    {
        proof {
            dispatch::initial_representation();
            assert(prompt::fresh() =~= Seq::new(1,|_| gate::Gate::Processing));
        }
        Seat { prompt:prompt::Controller::start(), dispatch:dispatch::Slot::start(), word, limit }
    }

    pub fn observe(&mut self, row:&history::Row<request::Original>, Ghost(prior):Ghost<request::Journal>)
        requires *row is Seen, old(self).slots() == history::lookup(1,prior), old(self).slots().len() == 1,
        ensures final(self).slots() == history::lookup(1,prior.push(*row)),
            final(self).slots().len() == 1, final(self).own_cache() == old(self).own_cache(),
            final(self).word() == old(self).word(), final(self).limit() == old(self).limit(),
    {
        let ghost before = self.prompt.slots();
        self.prompt.feed(row);
        proof { prompt::append_one(prior,before,*row); }
    }

    fn prepare<'a>(&mut self, cut:Cut<'a>) -> (out:dispatch::Selected<'a>)
        ensures out == propose(old(self).slots(),old(self).word(),old(self).limit(),cut),
            final(self).slots() == prompt_after(old(self).slots(),cut),
            final(self).own_cache() == old(self).own_cache(),
            final(self).word() == old(self).word(), final(self).limit() == old(self).limit(),
    {
        match cut {
            Cut::NoOwnMove => dispatch::Selected::NoOwnMove,
            Cut::Halt => dispatch::Selected::Halt,
            Cut::Launch {corrupt} => dispatch::Selected::Launch{corrupt},
            Cut::Routed(Route::Request(i)) => {
                match self.prompt.feed(&history::Row::<request::Original>::OwnSelect(i)) {
                    gate::Decision::Wait => dispatch::Selected::Act(dispatch::Offer::Other),
                    gate::Decision::Request(index,enabled) =>
                        dispatch::Selected::Act(dispatch::Offer::Send{index,flow:sender::Flow::Request,enabled}),
                }
            },
            Cut::Routed(Route::Response(index)) => {
                let chosen = response::pick(index,self.word,self.limit);
                dispatch::Selected::Act(dispatch::Offer::Send{
                    index:chosen.address,flow:sender::Flow::Response,enabled:chosen.enabled,
                })
            },
            Cut::Routed(Route::Fallback(offer)) => dispatch::Selected::Act(offer),
        }
    }

    pub fn step<'a,D:Hash,P:Primitives,G>(
        &mut self, cut:Cut<'a>, Ghost(fixed):Ghost<Installed<G>>, Ghost(prior):Ghost<request::Journal>,
        Ghost(original):Ghost<common::State<G>>, Ghost(source):Ghost<common::Source<P,G>>,
        Ghost(epochs):Ghost<emission::Epochs>,
    ) -> (out:dispatch::Decision<'a>)
        requires old(self).well_formed(fixed,prior,original.own),
            common::record(original,seq![]).history == request::projected(prior),
            typed_route(fixed,request::projected(prior),original.own,ordinary::choice(source,original.app),cut),
            dispatch::recordable(old(self).own_cache(),dispatch::decision(old(self).own_cache(),
                propose(old(self).slots(),fixed.word,fixed.limit,cut))),
        ensures ({
            let program = lower(fixed,prior);
            let action = ordinary::choice(source,original.app);
            let prev = request::projected(prior);
            let after = common::step::<_,D,_,_>(program,fixed.word,epochs,source,original);
            &&& dispatch::move_of(out) == dispatch::original_move(program,fixed.word,prev,original.own,action)
            &&& final(self).well_formed(fixed,prior_after(prior,cut),after.own)
            &&& after.own == dispatch::append(original.own,out)
            &&& after.attempts == match dispatch::move_of(out) {
                Some(m) => common::journal(epochs,m,original.attempts),
                None => original.attempts,
            }
        }),
    {
        let ghost slots = self.prompt.slots();
        let ghost cache = self.dispatch;
        let ghost input = cut;
        let ghost view = request::projected(prior);
        let ghost action = ordinary::choice(source,original.app);
        let ghost program = lower(fixed,prior);
        let selected = self.prepare(cut);
        proof {
            selected_proposal(fixed,slots,prior,view,original.own,action,input);
            preserves_prompt(slots,prior,input);
            dispatch::original_transition::<_,D,_,_>(cache,original,program,fixed.word,epochs,source,selected);
        }
        dispatch::step::<u64,G>(&mut self.dispatch,selected,Ghost(original.own),Ghost(program),
            Ghost(fixed.word),Ghost(view),Ghost(action))
    }
}

} // verus!
