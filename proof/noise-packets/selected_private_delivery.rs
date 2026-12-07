// The return value of the private capability decides which theorem applies.
use super::*;

verus! {
pub fn deliver<'b,'m,'p,G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,
    L:Loader,C:client::Primitives,F:FnMut()->bool,K:Selection>(
    port:&Client<'b>,r:&mut Registry<'b,G,P,D,X,Pinned<'m,'p,L,C,F,K>>,Ghost(selected):Ghost<Seq<u8>>,
)->(out:Option<Delivered>) where G::Reply:SecondReply,
    requires old(r).valid(),confined_boundary::source_transport_handoff::primitive_laws::<X>(),
        L::hash_model(selected)==K::DIGEST,
    ensures final(r).valid(),
        shared::foreign(old(r).rows(),final(r).rows(),old(r).log(),final(r).log(),port.binding().seat()),
        out.is_some()==shared::deliverable(old(r),port.binding()),
        (out matches Some(d) ==> shared::released_record(old(r),port.binding(),d.returned())),
        shared::relayed_owner(old(r),port.binding()) ==> (out matches Some(Delivered::Qualified(p)) &&
            p.record@==old(r).ledger().base().view().entries()[port.binding().seat() as int].live().rsend.unwrap().named),
        forall|qi:usize,ri:usize| #[trigger] shared::unique_owners(old(r),port.binding(),qi,ri)
            ==> out matches Some(Delivered::Qualified(_)),
        match out {
            None=>final(r).rows()==old(r).rows() && final(r).log()==old(r).log(),
            Some(Delivered::Unmatched(p))=>{
                let k=port.binding().seat() as int;let row=final(r).rows()[k];
                &&& row.binding()==port.binding() && row.phase()==AccountPhase::ValidatedOnly
                &&& row.completed().is_none() && final(r).log()==old(r).log()
                &&& shared::delivery_failure(old(r),port.binding())
            },
            Some(Delivered::Qualified(p))=>{
                let g=port.binding();let k=g.seat() as int;let row=final(r).rows()[k];
                let trace=shared::for_grant(final(r).log(),g);
                &&& row.binding()==g && row.phase()==AccountPhase::Completed
                &&& row.submitted()==old(r).rows()[k].submitted() && row.completed()==Some(p.record@)
                &&& trace.len()==3 && explains(row,trace[2],selected)
                &&& trace[2] matches Event::Complete(gg,body,wire,h,o,c,limit) && gg==g && wire==p.record@
                    && row.submitted()==Some(body)
            },
        },
{
    proof {
        assert forall|qi:usize,ri:usize| #[trigger] shared::unique_owners(old(r),port.binding(),qi,ri)
            implies shared::relayed_owner(old(r),port.binding()) by {shared::unique_relays(old(r),port.binding(),qi,ri);}
    }
    let out=port.deliver(r);
    if let Some(Delivered::Qualified(_))=&out {
        proof {owner(r,port.binding().seat(),selected);}
    }
    out
}
}
