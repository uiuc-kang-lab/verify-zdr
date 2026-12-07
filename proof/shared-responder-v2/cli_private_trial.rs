//! The two private experiments can return concrete CLI inputs on different activations.
use super::{Choice, Original};
use cli_input::Reader;
use confined_boundary::{client, prompt::Source};
use issued_outputs::RawPort;
use owned_application::{Checkpoint, Sessions, borrowed_ideal_receipt::late_private_port::{self as late, Deferred, PromptResult, PromptSource}};
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {

pub open spec fn cut_body<S:Source>(prior:Reader<S>, after:Reader<S>, body:Option<Seq<u8>>)->bool {
    after.events().len()==prior.events().len()+1 && after.events().last().record()==body
}

/// Each experiment reads only when both scheduled and locally ready. A read uses its own CLI reader.
pub fn poll_inputs<'p,'b,'o,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,S:Source,T:Source>(
    original:&mut Original<'o>, old_input:&mut Reader<S>, poll_old:bool,
    application:&mut Sessions<'p,C,N,R,H,Deferred<'b>>, socket:usize, wire_input:&mut Reader<T>, poll_wire:bool,
)->(out:(Option<Choice>,Option<PromptResult>))
    requires old(application).valid(),
    ensures final(application).valid(),out.0.is_some()==poll_old,out.1.is_some()==poll_wire,
        out.0.is_some() && out.0!=Some(Choice::Waiting) && out.0!=Some(Choice::Already) ==> (
            final(original).input().is_some() && cut_body(*old(old_input),*final(old_input),final(original).input().unwrap())
            && (out.0==Some(Choice::Accepted))==final(original).input().unwrap().is_some()),
        out.0.is_none() || out.0==Some(Choice::Waiting) || out.0==Some(Choice::Already) ==> *final(old_input)==*old(old_input),
        out.1.is_some() && out.1!=Some(PromptResult::Waiting) && out.1!=Some(PromptResult::Already) ==> (
            socket<final(application).seats().len() && cut_body(*old(wire_input),*final(wire_input),final(application).seats()[socket as int].port().body())
            && (out.1==Some(PromptResult::Stopped))==final(application).seats()[socket as int].port().body().is_none()),
        out.1.is_none() || out.1==Some(PromptResult::Waiting) || out.1==Some(PromptResult::Already) ==> *final(wire_input)==*old(wire_input),
        !poll_old ==> *final(original)==*old(original), !poll_wire ==> *final(application)==*old(application),
{
    let old_return=if poll_old {Some(original.prompt(old_input))}else{None};
    let wire_return=if poll_wire {Some(late::prompt(application,socket,wire_input))}else{None};
    proof {
        if let Some(r)=old_return {
            if r!=Choice::Waiting && r!=Choice::Already {
                assert(old_input.returns().last()==old_input.events().last().record());
            }
        }
        if let Some(r)=wire_return {
            if r!=PromptResult::Waiting && r!=PromptResult::Already {
                assert(wire_input.returns().last()==wire_input.events().last().record());
            }
        }
    }
    (old_return,wire_return)
}

}
