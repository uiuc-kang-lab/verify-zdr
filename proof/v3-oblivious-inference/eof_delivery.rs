//! Public EOF gating and the observable event of an earlier private return.
use crate::{adaptive_delivery as a,addressed::{self,Address},joint as j};
use vstd::prelude::*;

verus! {
pub type Eof<P> = spec_fn(P)->bool;

pub open spec fn seen<P>(h:j::History<P>,eof:Eof<P>)->bool {
    exists|i:int| 0<=i<h.len() && eof(h[i].public)
}

// This test ignores all rows from the first observed EOF onward, including
// a row that reports both EOF and a private return.
pub open spec fn early<P>(h:j::History<P>,eof:Eof<P>)->bool {
    exists|i:int| 0<=i<h.len() && h[i].private.len()>0 && !seen(h.take(i+1),eof)
}

pub struct ReleasePolicy { wait:bool, observed:bool }

impl ReleasePolicy {
    pub closed spec fn waiting(&self)->bool {self.wait}
    pub closed spec fn observed_eof(&self)->bool {self.observed}

    pub fn new(wait:bool)->(s:Self)
        ensures s.waiting()==wait && !s.observed_eof(),
    { Self{wait,observed:false} }

    // Only a previously returned public EOF can enable the waiting mode.
    // The protected functionality separately checks its own genuine writer.
    pub fn poll(&mut self,current_eof:bool)->(enable:bool)
        ensures enable==(!old(self).waiting() || old(self).observed_eof()),
            final(self).waiting()==old(self).waiting(),
            final(self).observed_eof()==(old(self).observed_eof() || current_eof),
    {
        let enable=!self.wait || self.observed;
        self.observed=self.observed || current_eof;
        enable
    }
}

pub open spec fn gated<S,A,C,P>(net:a::Transport<S,A,C,P>,eof:Eof<P>)
    -> a::Transport<(S,bool),A,C,P> {
    |s:(S,bool),act:A,coin:C| {
        let (next,public,ready)=net(s.0,act,coin);
        ((next,s.1 || eof(public)),public,s.1 && ready)
    }
}

proof fn appended<P>(h:j::History<P>,row:j::Round<P>,eof:Eof<P>)
    ensures seen(h.push(row),eof)==(seen(h,eof)||eof(row.public)),
        early(h.push(row),eof)==(early(h,eof) ||
            (row.private.len()>0 && !seen(h,eof) && !eof(row.public))),
{
    let more=h.push(row);
    assert(more[h.len() as int]==row);
    assert(more.take(more.len() as int) =~= more);
    assert forall|i:int| 0<=i<h.len() implies more[i]==h[i] && more.take(i+1)==h.take(i+1)
        by {assert(more.take(i+1) =~= h.take(i+1));}
}

// No choice of threshold, public strategy, tape, or genuine readiness
// can deliver before EOF under this gate.
pub proof fn gated_history<S,A,C,P>(owner:Address,k:nat,net:a::Transport<S,A,C,P>,eof:Eof<P>,
    env:j::Env<P,Option<Address>>,host:j::Host<P,A>,s:a::State<(S,bool)>,
    h:j::History<P>,tape:Seq<C>)
    requires s.0.1==seen(h,eof), !early(h,eof),
    ensures !early(j::run(a::arm(gated(net,eof),owner,Some(k)),env,host,s,h,tape),eof),
    decreases tape.len(),
{
    if tape.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        let world=a::arm(gated(net,eof),owner,Some(k));
        let (next,row)=j::advance(world,host,s,h,cmd,tape[0]);
        appended(h,row,eof);
        assert(!s.0.1 ==> row.private.len()==0);
        gated_history(owner,k,net,eof,env,host,next,h.push(row),tape.skip(1));
    }
}

pub proof fn positive_read<P>(h:j::History<P>,row:j::Round<P>,eof:Eof<P>)
    requires !seen(h,eof),!eof(row.public),row.private.len()>0,
    ensures early(h.push(row),eof),
{ appended(h,row,eof); }
}

verus! {
// Two possible availability schedules on the SAME public rows: a private
// poll before EOF, the public EOF, then another private poll. The protected
// writer can supply the record at either poll. The selector is independent
// of the recipient's actual availability.
pub open spec fn two_polls(owner:Address,q:crate::experiment::State<()>,early_answer:bool,
    wait_eof:bool,source:bool) -> j::History<bool>
{
    let net=|i:nat,_:(),eof:bool|(i+1,eof,if source {early_answer || i==2} else {true});
    let env=|h:j::History<bool>| Some((if h.len()==1 {None} else {Some(owner)},seq![]));
    let host=|_:j::HostHistory<bool>,_:j::Bytes|();
    let tape=seq![false,true,false];
    if source {j::run(a::arm(net,owner,None),env,host,(0nat,q,0nat),seq![],tape)}
    else if wait_eof {
        j::run(a::arm(gated(net,|b:bool|b),owner,Some(0)),env,host,((0nat,false),q,0nat),seq![],tape)
    } else {j::run(a::arm(net,owner,Some(0)),env,host,(0nat,q,0nat),seq![],tape)}
}

pub proof fn two_schedule_match(owner:Address,q:crate::experiment::State<()>,early_answer:bool,wait_eof:bool)
    requires q.0.awaiting_receipt.contains_key(addressed::key(owner)),
    ensures (two_polls(owner,q,early_answer,false,true)==two_polls(owner,q,false,wait_eof,false))
        == (early_answer!=wait_eof),
{
    reveal_with_fuel(j::run,4);
    let x=two_polls(owner,q,early_answer,false,true);
    let y=two_polls(owner,q,false,wait_eof,false);
    assert((x[0].private.len()>0)==early_answer);
    assert((y[0].private.len()>0)==!wait_eof);
}

// With the same simulator-visible state at the first poll, any fixed tape
// supplies one answer. Distinct first private rows make the two complete
// reference histories disjoint, even for guesses outside this strategy pair.
pub proof fn disjoint(owner:Address,q:crate::experiment::State<()>,first:Seq<j::PrivateReply>)
    requires q.0.awaiting_receipt.contains_key(addressed::key(owner)),
    ensures !(two_polls(owner,q,true,false,true)[0].private==first &&
              two_polls(owner,q,false,false,true)[0].private==first),
{
    reveal_with_fuel(j::run,4);
    assert(two_polls(owner,q,true,false,true)[0].private.len()==1);
    assert(two_polls(owner,q,false,false,true)[0].private.len()==0);
}
}
