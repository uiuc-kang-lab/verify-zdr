//! First-poll snapshots and the verified source of monitored client attempts.
use vstd::prelude::*;
use crate::{client,composition::Transport,effects::{self,Hash},nitro_client::{Attested,Authority,Initiator},
    policy,receipt_demand::Input,receipt_gate::{self as gate,Epoch,Leakage},transcript::{self,History,Lane,SourceReport}};

verus! {
pub struct ApprovalRecord {pub challenge:[u8;32],pub approval:client::Approval,pub log:Seq<Epoch>}
pub enum Attempt<T:Transport> { Stopped, Established {report:SourceReport<T>,context:ApprovalRecord} }
pub struct Events {pub receipt:bool,pub owner:bool,pub unissued:bool,pub collision:bool,pub reuse:bool}
impl<T:Transport> Attempt<T> {
    pub open spec fn input(self)->Input {
        match self {
            Attempt::Stopped=>Input {leak:Leakage {request:false,receipt:false,written:0},request:Seq::empty(),received:Seq::empty()},
            Attempt::Established {report,context:_}=>Input {leak:gate::leakage(report),request:gate::sent(report),received:report.received},
        }
    }
    pub open spec fn writes(self)->Seq<u8> {
        match self {Attempt::Stopped=>Seq::empty(),Attempt::Established {report,context:_}=>report.writes()}
    }
    pub open spec fn events(self,digest:spec_fn(Seq<u8>)->[u8;32])->Events {
        match self {
            Attempt::Stopped=>Events {receipt:false,owner:false,unissued:false,collision:false,reuse:false},
            Attempt::Established {report,context:c}=>Events {receipt:gate::leakage(report).receipt,
                owner:gate::good_owner(c.log,c.challenge,c.approval),unissued:gate::unissued(digest,c.log,c.approval),
                collision:gate::bad_binding(digest,c.log,c.challenge,c.approval),reuse:gate::reused_key(c.log,c.challenge,c.approval)},
        }
    }
    pub open spec fn valid<D:Hash>(self,digest:spec_fn(Seq<u8>)->[u8;32])->bool {
        (match self {Attempt::Stopped=>true,Attempt::Established {report,context:_}=>gate::request_report::<T,D>(report)})
        && ({let e=self.events(digest); !e.receipt || e.owner || e.unissued || e.collision || e.reuse})
    }
}
/// The epoch risks in the accounting theorem are derived from the actual signed
/// approval retained by the trusted Nitro client for the request that ran.
pub fn monitored<I:effects::Io,A:Authority,N:Initiator,D:Hash>(io:&mut I,p:&mut Attested<A,N>,
    expected:policy::Policy,nonce:&[u8;32],offer:&mut[u8],id:&[u8;8],body:&[u8],record:&mut[u8],
    out:&mut[u8],incoming:&mut[u8],plain:&mut[u8],Ghost(log):Ghost<Seq<Epoch>>)
    ->(m:Ghost<Attempt<effects::ClientTransport<Attested<A,N>>>>)
    ensures m@.valid::<D>(|x:Seq<u8>| N::digest(x)),
        match m@ {
            Attempt::Stopped=>m@.writes().len()==0,
            Attempt::Established {report,context:c}=>c.challenge==*nonce && c.log==log
                && report.after==final(io).observed()
                && (exists|n:int| 176<=n<=final(offer)@.len()
                    && client::approval_matches::<Attested<A,N>>(expected,#[trigger] final(offer)@.take(n),nonce,c.approval)
                    && crate::nitro_client::authenticated::<A>(final(offer)@.subrange(176,n),c.approval.claims))
                && (m@.input().leak.receipt ==> exists|channel:client::Established<effects::ClientTransport<Attested<A,N>>>|
                    channel.approval()==c.approval && #[trigger] transcript::receipt_wire::<Attested<A,N>>(
                        old(io).received(),final(io).received(),final(offer)@,expected,nonce,channel,report.received))
                && (m@.input().leak.receipt ==> exists|n:int| 26<=n<=final(incoming)@.len()
                    && report.received==#[trigger] final(incoming)@.take(n)
                    && crate::records::response_valid(final(plain)@.take(n-16),id@,c.approval.max_response as usize)
                    && exists|before:effects::ClientTransport<Attested<A,N>>|
                        before.session().key==c.approval.key && before.session().binding==c.approval.binding
                        && #[trigger] before.incoming(report.received)==Some(final(plain)@.take(n-16))),
        },
{
    let audit=gate::nitro_attempt::<I,A,N,D>(io,p,expected,nonce,offer,id,body,record,out,incoming,plain,Ghost(log));
    let ghost attempt=match audit@.request {
        None=>Attempt::Stopped,
        Some(report)=>Attempt::Established {report,context:ApprovalRecord {challenge:*nonce,
            approval:audit@.approved.unwrap().approval(),log}},
    };
    Ghost(attempt)
}
pub proof fn source_input<T:Transport,D:Hash>(a:Attempt<T>,digest:spec_fn(Seq<u8>)->[u8;32])
    requires a.valid::<D>(digest),
    ensures a.writes()==gate::simulate::<D>(a.input().leak,a.input().request,a.input().received),
{
    match a {Attempt::Stopped=>{assert(a.writes() =~= gate::simulate::<D>(a.input().leak,a.input().request,a.input().received));},
        Attempt::Established {report,context:_}=>gate::reconstruct::<T,D>(report)}
}

/// History at the first poll fixes this lane's oracle result for all later polls.
/// Previously unseen lanes may be created as a function of the current history.
pub open spec fn first(h:History,lane:Lane)->nat decreases h.len() {
    if h.len()==0 {0} else {
        let n=first(h.drop_last(),lane);
        if n<h.len()-1 || h.last().poll.lane==lane {n} else {h.len()}
    }
}
pub open spec fn origin(h:History,lane:Lane)->History {h.take(first(h,lane) as int)}
pub proof fn first_bound(h:History,lane:Lane)
    ensures first(h,lane)<=h.len(),
        (first(h,lane)==h.len()) <==> forall|i:int| 0<=i<h.len() ==> #[trigger] h[i].poll.lane!=lane,
    decreases h.len(),
{
    if h.len()>0 {
        let prior=h.drop_last();first_bound(prior,lane);
        assert(h.last()==h[h.len()-1]);
        if first(prior,lane)==prior.len() && h.last().poll.lane!=lane {
            assert forall|i:int| 0<=i<h.len() implies #[trigger] h[i].poll.lane!=lane by {
                if i<prior.len() {assert(prior[i]==h[i]);}
            }
        } else if first(prior,lane)<prior.len() {
            let i=choose|i:int| 0<=i<prior.len() && #[trigger] prior[i].poll.lane==lane;
            assert(prior[i]==h[i]);
        }
    }
}
pub proof fn stable_origin(h:History,next:transcript::Output,lane:Lane)
    requires first(h,lane)<h.len() || next.poll.lane==lane,
    ensures origin(h.push(next),lane)==origin(h,lane),
{
    first_bound(h,lane);
    assert(h.push(next).drop_last() =~= h);
    assert(origin(h.push(next),lane) =~= origin(h,lane));
}
}
