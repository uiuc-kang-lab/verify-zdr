//! Constant-state dispatch over the original singleton public own-move stream.
use crate::{common, designation, dynamic_emission as send, emission, ideal_sender as sender,
    joint, ordinary, raw_driver as raw, raw_history, schedule, timed};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::duplex::Frame;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy)]
pub struct Slot {
    pub marked_honest: bool,
    pub marked_corrupt: bool,
    pub honest: bool,
    pub ordinary: bool,
    pub request_spent: bool,
    pub response_spent: bool,
    pub return_spent: bool,
}

pub enum Offer<'a> {
    Send { index:usize, flow:sender::Flow, enabled:bool },
    Return { index:usize, frame:Option<&'a [u8]> },
    Other,
}

pub enum Selected<'a> {
    NoOwnMove,
    Halt,
    Launch { corrupt:bool },
    Act(Offer<'a>),
}

pub enum Decision<'a> {
    None,
    Public,
    Mark { index:usize, corrupt:bool },
    Honest,
    Ordinary,
    Send { flow:sender::Flow, enabled:bool },
    Return { frame:Option<&'a [u8]> },
}

pub open spec fn role(corrupt:bool) -> designation::Role {
    if corrupt { designation::Role::Corrupt } else { designation::Role::Honest }
}

pub open spec fn frame(frame:Option<&[u8]>) -> Frame {
    match frame { Some(bytes) => Some(bytes@), None => None }
}

pub open spec fn offer(proposal:Offer) -> send::Move {
    match proposal {
        Offer::Send {index,flow,enabled} => send::Move::Send(sender::Call{socket:index as nat,flow},enabled),
        Offer::Return {index,frame:bytes} => send::Move::Return(index as nat,frame(bytes)),
        Offer::Other => send::Move::Public,
    }
}

pub open spec fn represents_offer(proposal:Offer, original:send::Move) -> bool {
    match proposal {
        Offer::Other => match original {
            send::Move::Send(c,_) => c.socket != 0,
            send::Move::Return(j,_) => j != 0,
            _ => true,
        },
        _ => offer(proposal) == original,
    }
}

pub open spec fn move_of(d:Decision) -> Option<send::Move> {
    match d {
        Decision::None => None,
        Decision::Public => Some(send::Move::Public),
        Decision::Mark {index,corrupt} => Some(send::Move::Mark(index as nat,role(corrupt))),
        Decision::Honest => Some(send::Move::Honest(0)),
        Decision::Ordinary => Some(send::Move::Ordinary(0)),
        Decision::Send {flow,enabled} => Some(send::Move::Send(sender::Call{socket:0,flow},enabled)),
        Decision::Return {frame:bytes} => Some(send::Move::Return(0,frame(bytes))),
    }
}

pub open spec fn launched(g:Slot) -> bool { g.honest || g.ordinary }

pub open spec fn fresh() -> Slot {
    Slot {marked_honest:false,marked_corrupt:false,honest:false,ordinary:false,
        request_spent:false,response_spent:false,return_spent:false}
}

pub open spec fn local_move(m:send::Move) -> bool {
    match m {
        send::Move::Mark(j,_) | send::Move::Honest(j) | send::Move::Ordinary(j) | send::Move::Return(j,_) => j == 0,
        send::Move::Send(c,_) => c.socket == 0,
        send::Move::Public => true,
    }
}

pub open spec fn return_seen(own:Seq<send::Move>) -> bool {
    exists|f:Frame| #[trigger] own.contains(send::Move::Return(0,f))
}

pub open spec fn used(own:Seq<send::Move>, flow:sender::Flow) -> bool {
    let c = sender::Call {socket:0,flow};
    own.contains(send::Move::Send(c,true)) || own.contains(send::Move::Send(c,false))
}

pub open spec fn represents(g:Slot, own:Seq<send::Move>) -> bool {
    &&& forall|i:int| 0 <= i < own.len() ==> local_move(#[trigger] own[i])
    &&& send::starts(own) == if launched(g) { 1nat } else { 0nat }
    &&& g.marked_honest == own.contains(send::Move::Mark(0,designation::Role::Honest))
    &&& g.marked_corrupt == own.contains(send::Move::Mark(0,designation::Role::Corrupt))
    &&& g.honest == own.contains(send::Move::Honest(0))
    &&& g.ordinary == own.contains(send::Move::Ordinary(0))
    &&& g.request_spent == used(own,sender::Flow::Request)
    &&& g.response_spent == used(own,sender::Flow::Response)
    &&& g.return_spent == return_seen(own)
}

pub open spec fn decision<'a>(g:Slot, selected:Selected<'a>) -> Decision<'a> {
    match selected {
        Selected::NoOwnMove => Decision::None,
        Selected::Halt => Decision::Public,
        Selected::Launch {corrupt} =>
            if launched(g) { Decision::Mark{index:1,corrupt} }
            else if g.marked_corrupt { Decision::Ordinary }
            else if g.marked_honest { Decision::Honest }
            else { Decision::Mark{index:0,corrupt} },
        Selected::Act(Offer::Send {index,flow,enabled}) => {
            if index == 0 && g.honest && (match flow {
                sender::Flow::Request => !g.request_spent,
                sender::Flow::Response => g.request_spent && !g.response_spent,
            }) { Decision::Send {flow,enabled} } else { Decision::Public }
        },
        Selected::Act(Offer::Return {index,frame}) =>
            if index == 0 && g.ordinary && !g.return_spent { Decision::Return {frame} }
            else { Decision::Public },
        Selected::Act(Offer::Other) => Decision::Public,
    }
}

impl Slot {
    pub fn start() -> (slot: Self)
        ensures slot == fresh(),
    {
        Slot {marked_honest:false,marked_corrupt:false,honest:false,ordinary:false,
            request_spent:false,response_spent:false,return_spent:false}
    }

    pub fn choose<'a>(&self, selected: Selected<'a>) -> (out: Decision<'a>)
        ensures out == decision(*self,selected),
    {
        match selected {
            Selected::NoOwnMove => Decision::None,
            Selected::Halt => Decision::Public,
            Selected::Launch {corrupt} =>
                if self.honest || self.ordinary { Decision::Mark{index:1,corrupt} }
                else if self.marked_corrupt { Decision::Ordinary }
                else if self.marked_honest { Decision::Honest }
                else { Decision::Mark{index:0,corrupt} },
            Selected::Act(Offer::Send {index,flow,enabled}) => {
                if index == 0 && self.honest && (match flow {
                    sender::Flow::Request => !self.request_spent,
                    sender::Flow::Response => self.request_spent && !self.response_spent,
                }) { Decision::Send {flow,enabled} } else { Decision::Public }
            },
            Selected::Act(Offer::Return {index,frame}) =>
                if index == 0 && self.ordinary && !self.return_spent { Decision::Return {frame} }
                else { Decision::Public },
            Selected::Act(Offer::Other) => Decision::Public,
        }
    }

    pub fn commit(&mut self, chosen:&Decision)
        requires recordable(*old(self),*chosen),
        ensures *final(self) == update(*old(self),*chosen),
    {
        match chosen {
            Decision::Mark {corrupt,..} => {
                if *corrupt { self.marked_corrupt = true; } else { self.marked_honest = true; }
            },
            Decision::Honest => { self.honest = true; },
            Decision::Ordinary => { self.ordinary = true; },
            Decision::Send {flow,..} => match flow {
                sender::Flow::Request => { self.request_spent = true; },
                sender::Flow::Response => { self.response_spent = true; },
            },
            Decision::Return {..} => { self.return_spent = true; },
            Decision::None | Decision::Public => {},
        }
    }
}

pub open spec fn recordable(g:Slot,d:Decision) -> bool {
    match d {
        Decision::Mark {index,..} => index == 0,
        Decision::Honest | Decision::Ordinary => !launched(g),
        _ => true,
    }
}

pub open spec fn update(g:Slot,d:Decision) -> Slot {
    match d {
        Decision::Mark {corrupt,..} =>
            if corrupt { Slot {marked_corrupt:true,..g} } else { Slot {marked_honest:true,..g} },
        Decision::Honest => Slot {honest:true,..g},
        Decision::Ordinary => Slot {ordinary:true,..g},
        Decision::Send {flow,..} => match flow {
            sender::Flow::Request => Slot {request_spent:true,..g},
            sender::Flow::Response => Slot {response_spent:true,..g},
        },
        Decision::Return {..} => Slot {return_spent:true,..g},
        _ => g,
    }
}

pub open spec fn append(own:Seq<send::Move>,d:Decision) -> Seq<send::Move> {
    match move_of(d) { Some(m) => own.push(m), None => own }
}

proof fn member<T>(own:Seq<T>,m:T,q:T)
    ensures own.push(m).contains(q) == (own.contains(q) || m == q),
{
    if own.push(m).contains(q) {
        let i = choose|i:int| 0 <= i < own.push(m).len() && own.push(m)[i] == q;
        if i < own.len() { assert(own[i] == q); } else { assert(m == q); }
    }
    if own.contains(q) {
        let i = choose|i:int| 0 <= i < own.len() && own[i] == q;
        assert(own.push(m)[i] == q);
    }
    if m == q { assert(own.push(m)[own.len() as int] == q); }
}

proof fn scoped_member(own:Seq<send::Move>,m:send::Move)
    requires forall|i:int| 0 <= i < own.len() ==> local_move(#[trigger] own[i]), own.contains(m),
    ensures local_move(m),
{
    let i = choose|i:int| 0 <= i < own.len() && own[i] == m;
    assert(local_move(own[i]));
}

proof fn return_member(own:Seq<send::Move>,m:send::Move)
    ensures return_seen(own.push(m)) == (return_seen(own) || (m matches send::Move::Return(j,_) && j == 0)),
{
    if return_seen(own.push(m)) {
        let f = choose|f:Frame| #[trigger] own.push(m).contains(send::Move::Return(0,f));
        member(own,m,send::Move::Return(0,f));
    }
    if return_seen(own) {
        let f = choose|f:Frame| #[trigger] own.contains(send::Move::Return(0,f));
        member(own,m,send::Move::Return(0,f));
    }
    if let send::Move::Return(j,f) = m {
        if j == 0 {
            member(own,m,send::Move::Return(0,f));
        }
    }
}

pub proof fn initial_representation()
    ensures represents(fresh(),seq![]),
{}

pub proof fn update_representation(g:Slot,own:Seq<send::Move>,chosen:Decision)
    requires represents(g,own), recordable(g,chosen),
    ensures represents(update(g,chosen),append(own,chosen)),
{
    if let Some(m) = move_of(chosen) {
        let after = own.push(m);
        assert(local_move(m));
        assert forall|i:int| 0 <= i < after.len() implies local_move(#[trigger] after[i]) by {
            if i < own.len() { assert(after[i] == own[i]); } else { assert(after[i] == m); }
        }
        own.lemma_filter_push(m,|v:send::Move| v is Honest || v is Ordinary);
        member(own,m,send::Move::Mark(0,designation::Role::Honest));
        member(own,m,send::Move::Mark(0,designation::Role::Corrupt));
        member(own,m,send::Move::Honest(0));
        member(own,m,send::Move::Ordinary(0));
        member(own,m,send::Move::Send(emission::request(0),true));
        member(own,m,send::Move::Send(emission::request(0),false));
        member(own,m,send::Move::Send(emission::response(0),true));
        member(own,m,send::Move::Send(emission::response(0),false));
        return_member(own,m);
    }
}

pub open spec fn selected_as<'a,Seed,G>(
    program:common::Program<Seed,G>, seed:Seed, view:raw::Public, own:Seq<send::Move>,
    original:Option<(joint::Bytes,joint::Bytes,raw_history::Choice)>, chosen:Selected<'a>,
) -> bool {
    match original {
        Some((_,signal,raw_history::Choice::Original(a))) =>
            if a matches timed::Action::Ordinary(schedule::Action::NextLaunch) {
                chosen matches Selected::Launch {corrupt}
                    && {
                        let j = send::starts(own);
                        (!own.contains(send::Move::Mark(j,designation::Role::Honest))
                            && !own.contains(send::Move::Mark(j,designation::Role::Corrupt)))
                        ==> role(corrupt) == (program.designate)(seed,view,signal,j)
                    }
            } else if a is Halt { chosen is Halt }
            else { chosen matches Selected::Act(p)
                && represents_offer(p,(program.emit)(seed,view,signal,a,own)) },
        _ => chosen is NoOwnMove,
    }
}

pub open spec fn original_move<Seed,G>(
    program:common::Program<Seed,G>, seed:Seed, view:raw::Public, own:Seq<send::Move>,
    selected:Option<(joint::Bytes,joint::Bytes,raw_history::Choice)>,
) -> Option<send::Move> {
    match selected {
        Some((_,signal,raw_history::Choice::Original(a))) => Some(common::ask(program,seed,view,signal,a,own)),
        _ => None,
    }
}

pub proof fn original_dispatch<'a,Seed,G>(
    g:Slot, own:Seq<send::Move>, program:common::Program<Seed,G>, seed:Seed, view:raw::Public,
    action:Option<(joint::Bytes,joint::Bytes,raw_history::Choice)>, input:Selected<'a>,
)
    requires represents(g,own), selected_as(program,seed,view,own,action,input),
    ensures move_of(decision(g,input)) == original_move(program,seed,view,own,action),
{
    if let Selected::Launch {..} = input {
        if launched(g) {
            if own.contains(send::Move::Mark(1,designation::Role::Honest)) {
                scoped_member(own,send::Move::Mark(1,designation::Role::Honest));
            }
            if own.contains(send::Move::Mark(1,designation::Role::Corrupt)) {
                scoped_member(own,send::Move::Mark(1,designation::Role::Corrupt));
            }
        }
    }
    if let Selected::Act(proposal) = input {
        if let Some((_,signal,raw_history::Choice::Original(a))) = action {
            let emitted = (program.emit)(seed,view,signal,a,own);
            match emitted {
                send::Move::Send(c,_) => {
                    if c.socket != 0 && own.contains(send::Move::Honest(c.socket)) {
                        scoped_member(own,send::Move::Honest(c.socket));
                    }
                },
                send::Move::Return(j,_) => {
                    if j != 0 && own.contains(send::Move::Ordinary(j)) {
                        scoped_member(own,send::Move::Ordinary(j));
                    }
                },
                _ => {},
            }
            if proposal is Other {
                assert(decision(g,input) is Public);
            } else {
                assert(offer(proposal) == emitted);
            }
        }
    }
}

pub fn step<'a,Seed,G>(
    slot:&mut Slot, input:Selected<'a>,
    Ghost(own):Ghost<Seq<send::Move>>, Ghost(program):Ghost<common::Program<Seed,G>>, Ghost(seed):Ghost<Seed>,
    Ghost(view):Ghost<raw::Public>, Ghost(action):Ghost<Option<(joint::Bytes,joint::Bytes,raw_history::Choice)>>,
) -> (out:Decision<'a>)
    requires represents(*old(slot),own), selected_as(program,seed,view,own,action,input),
        recordable(*old(slot),decision(*old(slot),input)),
    ensures move_of(out) == original_move(program,seed,view,own,action),
        represents(*final(slot),append(own,out)),
{
    let ghost before = *slot;
    let ghost read = input;
    let out = slot.choose(input);
    proof {
        original_dispatch(before,own,program,seed,view,action,read);
        update_representation(before,own,out);
    }
    slot.commit(&out);
    out
}

pub proof fn original_transition<'a,Seed,D:Hash,P:Primitives,G>(
    g:Slot, s:common::State<G>, program:common::Program<Seed,G>, seed:Seed,
    epochs:emission::Epochs, source:common::Source<P,G>, input:Selected<'a>,
)
    requires represents(g,s.own),
        selected_as(program,seed,common::record(s,seq![]).history,s.own,ordinary::choice(source,s.app),input),
        recordable(g,decision(g,input)),
    ensures ({
        let chosen = decision(g,input);
        let after = common::step::<_,D,_,_>(program,seed,epochs,source,s);
        &&& after.own == append(s.own,chosen)
        &&& represents(update(g,chosen),after.own)
        &&& after.attempts == match move_of(chosen) {
            Some(m) => common::journal(epochs,m,s.attempts),
            None => s.attempts,
        }
    }),
{
    let view = common::record(s,seq![]).history;
    let action = ordinary::choice(source,s.app);
    original_dispatch(g,s.own,program,seed,view,action,input);
    update_representation(g,s.own,decision(g,input));
}

} // verus!
