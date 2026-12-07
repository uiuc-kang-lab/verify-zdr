//! Each public decision precedes its own addressed submission and header read.
use committed_application as committed;
use confined_boundary::{client,effects,offer};
use handoff_calibration::response_deadline_record as rounds;
use issued_outputs::RawPort;
use owned_application as real;
use crate::buckets;
use real::selected_producer::Selected;
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {

pub open spec fn observed(publication:bool)->Seq<u8> {
    if publication {seq![0u8,0u8,0u8]} else {Seq::empty()}
}

pub fn real_sample<'p,'a,C:client::Primitives,G:RawPort,R:ApplicationRoute,X:client::Primitives,
    F:FnMut()->bool,P:real::PrivatePort<Selected<'a,X,F>>>(
    app:&mut real::Sessions<'p,C,G,R,Selected<'a,X,F>,P>,
    journal:&mut real::response_cut_observer::Journal<Selected<'a,X,F>>,socket:usize,
    enabled:bool,deadlines:&mut real::Deadlines,poll:Option<usize>,
)->(out:(Option<real::Outcome>,Vec<u8>,bool))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(socket).is_some(),
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let c=final(journal).rows().last(); let o=old(app).seats()[socket as int].account()->Active_0.order();
        &&& final(journal).rows()==old(journal).rows().push(c)
        &&& c.socket==socket && c.poll==poll && c.count==Some(3usize)
        &&& out.1@==c.bytes && out.2==c.reply.is_some()
        &&& c.initial_header()==(out.0==Some(real::Outcome::Published))
        &&& !c.initial_header() ==> c.bytes.len()==0
        &&& crate::budget::table_bound() && crate::application::within(o.request(),1)
            ==> out.1@==observed(out.0==Some(real::Outcome::Published))
    }),
{
    let d=buckets::choose(socket,1,0,0);
    let (result,bytes,delivered,Ghost(c))=rounds::real_round(app,journal,enabled,&d,deadlines,3,poll);
    proof {
        if crate::budget::table_bound() && c.initial_header()
            && crate::application::within(c.work.unwrap().order().request(),1) {
            crate::application::addressed_header::<C,X,F>(c,1);
        }
        if !c.initial_header() {assert(c.bytes =~= Seq::<u8>::empty());}
    }
    (result,bytes,delivered)
}

/// Third-byte agreement on the addressed source call for every public slot.
/// The genuine body enters only this proof.
pub proof fn source_slot<C:client::Primitives,X:client::Primitives,F:FnMut()->bool>(
    c:real::response_cut_observer::Cut<Selected<'_,X,F>>, upper:u32, cap:u32, slot:u32,
)
    requires crate::budget::table_bound(),c.valid::<C>(),c.initial_header(),c.count==Some(3usize),
        crate::application::within(c.work.unwrap().order().request(),upper as nat),
        cap==c.work.unwrap().order().ep().response,cap<=61440,upper<=256,
        slot<buckets::bands(upper,cap),
    ensures ({
        let b=c.work.unwrap().response().unwrap().produced().bytes().skip(10).len() as u32;
        &&& c.bytes==buckets::prefix(b)
        &&& (c.bytes==buckets::prefix(buckets::representative(slot)))==(buckets::bucket(b)==slot)
    }),
{
    let w=c.work.unwrap(); let r=w.response().unwrap(); let p=r.produced();
    crate::application::addressed_header::<C,X,F>(c,upper as nat);
    c.header_bytes::<C>();
    assert(r.valid(w.order(),w.grant().unwrap()));
    assert(p.valid(w.order().request(),cap));
    let b=p.bytes().skip(10).len() as u32;
    assert(b<=cap && b<=144*upper);
    assert(r.ciphertext().len()==26+b);
    assert(w.response_write().unwrap().wire()==effects::frame(r.ciphertext()));
    assert((offer::word_bytes((26+b) as u32)+r.ciphertext()).take(3) =~= buckets::prefix(b));
    buckets::exact_slot(upper,cap,b,slot);
}

pub fn committed_sample<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,
    P:committed::PrivatePort<K>>(
    app:&mut committed::Sessions<'p,C,G,R,K,P>,
    journal:&mut committed::response_cut_observer::Journal<K>,socket:usize,enabled:bool,poll:Option<usize>,
    upper:u32,cap:u32,slot:u32,
)->(out:(Option<committed::Outcome>,Vec<u8>,bool))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(socket).is_some(),
        old(app).seats()[socket as int].account()->Active_0.order().ep().response==cap,
        cap<=61440,upper<=256,slot<buckets::bands(upper,cap),
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let c=final(journal).rows().last();
        &&& final(journal).rows()==old(journal).rows().push(c)
        &&& c.socket==socket && c.poll==poll && c.count==Some(3usize)
        &&& out.1@==c.bytes && out.2==c.reply.is_some()
        &&& c.initial_header()==(out.0==Some(committed::Outcome::Published))
        &&& out.1@==(if c.initial_header(){buckets::prefix(buckets::representative(slot))}else{Seq::empty()})
        &&& upper<=1 ==> out.1@==observed(out.0==Some(committed::Outcome::Published))
    }),
{
    let d=buckets::choose(socket,upper,cap,slot);
    let (result,bytes,delivered,Ghost(record))=rounds::committed_round(app,journal,enabled,&d,3,poll);
    proof {
        let c=record.cut();
        if c.initial_header() {
            let w=c.work.unwrap(); let r=w.response().unwrap(); let b=buckets::representative(slot);
            c.header_bytes::<C>();
            assert(r.valid(w.order(),w.grant().unwrap()));
            assert(w.order().response_packet().len()==10+b);
            assert(r.ciphertext().len()==26+b);
            assert(w.response_write().unwrap().wire()==effects::frame(r.ciphertext()));
            assert((offer::word_bytes((26+b) as u32)+r.ciphertext()).take(3) =~= buckets::prefix(b));
            if upper<=1 {
                buckets::band_limits(upper,cap);
                assert(slot==0);
                assert(b==0);
                assert((26u32>>24) as u8==0 && (26u32>>16) as u8==0 && (26u32>>8) as u8==0) by(bit_vector);
                assert(buckets::prefix(b) =~= seq![0u8,0u8,0u8]);
            }
        } else {assert(c.bytes =~= Seq::<u8>::empty());}
    }
    (result,bytes,delivered)
}
}
