//! Install the selected ordinary producer from the same public model as the issued epoch.
use crate::selected_producer::{Selected,MODEL_SHA256};
use confined_boundary::{client,composition::Handler,noise_nk as nk,policy,server};
use confined_inference::{native_float,text};
use confined_producer as model;
use issued_outputs::{opaque_challenger::Program,RawPort};
use public_external::{application_lane::Digest,ModelEpoch};
use run_custody::{AnonymousLane,ApplicationRoute,Prepared,Profile,Run};
#[cfg(verus_keep_ghost)] use run_custody::model_at;
use wire_origin::{Answer,Owner};
use vstd::prelude::*;

verus! {
pub fn anonymous<'m,'w:'a,'a,G:RawPort,P:server::Primitives,D:Digest,C:client::Primitives,K:nk::Primitives,F:FnMut()->bool>(
    run:&mut Run<G,Profile<'m,'w,P,D>>,ctx:usize,first:&[u8;48],primitive:K,
    cache:&'a mut[u32],buffers:text::Buffers<'a>,cancel:F,
)->(out:(Option<(Answer,Owner)>,Option<AnonymousLane<'m,'w,P,D,K,Selected<'a,C,F>>>))
    requires old(run).valid(),native_float::native_model(),forall|f:F| f.requires(()),
    ensures final(run).valid(),final(run).route()==old(run).route(),
        final(run).relay().schedule().owners()==old(run).relay().schedule().owners(),
        out.0 matches Some((_,o)) ==> o==Owner::Missing,
        out.1.is_some()==(out.0 matches Some((Answer::External(_),Owner::Missing))),
        out.1 matches Some(AnonymousLane::Model(v)) ==> ({
            let m=v.profile;let h=v.record.installed().handler();let caps=v.record.installed().limits();let offer=m.epoch().offer();
            &&& model_at(old(run).slots(),ctx,m) && old(run).route().prepared(Prepared::WithModel(m))
            &&& run_custody::born::<Profile<P,D>>(Prepared::WithModel(m),ctx,old(run).raw())
            &&& m.selected() && m.epoch().context()==ctx && v.record.valid()
            &&& m.model().approval()==MODEL_SHA256@ && h.bytes()==m.model().bytes() && C::digest(h.bytes())==MODEL_SHA256
            &&& h.ready() && h.shape()==buffers.shape()
            &&& caps.0==model::MAX_INPUT+8 && caps.1==model::MAX_OUTPUT && caps.0==confined_boundary::offer::word(offer,164)
            &&& caps.1==confined_boundary::offer::word(offer,168)
            &&& v.record.slot().cursor().address()==ctx && v.record.slot().material().first==*first
            &&& run_custody::released(final(run).raw().last(),ctx,*first,v.record.slot().material())
        }),
{
    let program=match run.anonymous_profile(ctx) {
        Some(m) if policy::same_bytes(&m.approved_checkpoint(),&MODEL_SHA256)=>{
            let h=Selected::<C,F>::new(m.checkpoint(),cache,buffers,cancel);
            match h {Some(h)=>Some(Program::new(primitive,h,(model::MAX_INPUT+8) as u32,model::MAX_OUTPUT as u32)),None=>None}
        },
        _=>None,
    };
    run.anonymous_traffic(ctx,first,program)
}
}
