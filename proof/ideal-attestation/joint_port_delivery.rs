// Connect the actual return value of the verified admission facade to the
// private channel of the joint environment. Classification is internal.
use vstd::prelude::*;
use confined_boundary::{composition::Handler, noise_nk::Primitives};
use application_scheduler::{
    PrivateResponse, SecondReply, application_lane::Digest,
    flight_sessions::{TrafficOracle, first_read_pool::flight_stream::flight_history::PublicProjection},
    private_ports::{Grant, ideal_port_events::{Account, Delivered, Event, Ledger, Phase}},
};
use joint_environment::{Bytes, PrivateReply, Reply, Round};

verus! {

pub open spec fn answer(g:Grant, bytes:Bytes) -> Seq<PrivateReply> {
    seq![PrivateReply { address:g.address(), reply:Reply::Record(bytes) }]
}
pub open spec fn returned(g:Grant, value:Option<PrivateResponse>) -> Seq<PrivateReply> {
    match value { None=>Seq::empty(), Some(p)=>answer(g,p.record@) }
}

// Read only the new event for this call. A stale Complete at the previous
// tail must not become another observation on a retry or a suppressed return.
pub open spec fn completion_delta<A:Handler>(before:Seq<Event<A>>, after:Seq<Event<A>>)
    -> Seq<PrivateReply>
{
    if after.len()==before.len()+1 && before.is_prefix_of(after) {
        match after.last() {
            Event::Complete(g,_,bytes,_,_,_,_) => answer(g,bytes),
            _ => Seq::empty(),
        }
    } else { Seq::empty() }
}

// Calls the scoped port’s classified delivery once. A mismatched authenticated record
// reaches the environment in full even when there is no ideal Complete.
pub fn deliver<'brand,G:TrafficOracle,P:PublicProjection,H:Digest,X:Primitives,A:Handler>(
    account:&mut Account<'brand>, ledger:&mut Ledger<'brand,G,P,H,X,A>,
) -> (out:Option<PrivateResponse>)
    where G::Reply:SecondReply,
    requires old(ledger).valid(), old(account).disciplined(),
    ensures final(ledger).valid(), final(account).disciplined(), final(account).grant()==old(account).grant(),
        ({
            let g=old(account).grant();
            let observed=returned(g,out);
            let ideal=completion_delta(old(ledger).log(),final(ledger).log());
            let mismatch=out.is_some() && final(account).phase()==Phase::ValidatedOnly;
            &&& (observed!=ideal)==mismatch
            &&& out.is_some() ==> observed.len()==1 && observed[0].address==g.address()
                && observed[0].reply==Reply::Record(out.unwrap().record@)
            &&& out.is_some() ==> old(ledger).base().matches(g)
                && old(ledger).base().view().at(g.seat()).released()
                && old(ledger).base().view().at(g.seat()).pending()==out
                && !final(ledger).base().view().active(g.seat())
            &&& mismatch ==> ideal.len()==0 && observed==answer(g,out.unwrap().record@)
                && !old(ledger).qualified(g,old(account).body())
            &&& out.is_some() && !mismatch ==> final(ledger).log().last().permitted()
                && observed==ideal && ideal.len()==1
            &&& out.is_none() ==> observed.len()==0 && ideal.len()==0 && *final(account)==*old(account)
                && final(ledger).base().view()==old(ledger).base().view()
        }),
{
    let ghost prior=ledger.log();
    let ghost g=account.grant();
    let ghost before=*ledger;
    let ghost body=account.body();
    let outcome=account.deliver(ledger);
    match outcome {
        None=>{
            assert(completion_delta(prior,ledger.log()).len()==0);
            None
        },
        Some(Delivered::Unmatched(p))=>{
            assert(completion_delta(prior,ledger.log()).len()==0);
            assert(before.base().view().at(g.seat()).pending()==Some(p));
            assert(returned(g,Some(p)).len()==1);
            Some(p)
        },
        Some(Delivered::Qualified(p))=>{
            proof {
                let next=ledger.log();
                let w=before.witness(g).unwrap();
                let at=before.base().view().at(g.seat());
                let event=Event::Complete(g,body,p.record@,w.source(),w.output(),w.completion(),at.limit());
                assert(next==prior.push(event));
                assert(next.last()==event && event.permitted());
                assert(prior.is_prefix_of(next)) by {
                    assert forall|i:int| 0<=i<prior.len() implies #[trigger] next[i]==prior[i] by {
                        assert(next==prior.push(next.last()));
                    }
                }
                assert(completion_delta(prior,next)==answer(g,p.record@));
                assert(returned(g,Some(p))==answer(g,p.record@));
            }
            Some(p)
        }
    }
}

// On a delivery-only step, equal public rows still leave an observable
// discrepancy exactly when the actual and authorized private returns differ.
pub proof fn delivery_step<P,A:Handler>(signal:Bytes,public:P,g:Grant,actual:Option<PrivateResponse>,
    before:Seq<Event<A>>,after:Seq<Event<A>>)
    ensures ({
        let observed_round=Round { signal, public, private:returned(g,actual) };
        let ideal=Round { signal, public, private:completion_delta(before,after) };
        &&& joint_environment::host_history(seq![observed_round])==joint_environment::host_history(seq![ideal])
        &&& (observed_round!=ideal)==(observed_round.private!=ideal.private)
    }),
{
    let observed_round=Round { signal, public, private:returned(g,actual) };
    let ideal=Round { signal, public, private:completion_delta(before,after) };
    joint_environment::host_prefix_equal(seq![observed_round],seq![ideal]);
}

}
