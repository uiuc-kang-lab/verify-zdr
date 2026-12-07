use vstd::prelude::*;
use crate::{advantage, binding_game as game, binding_monitor::Query, extraction::Report,
    fork_game as pair, fork_origin, fork_population::Row, fork_source, joint_source as source,
    nitro_client::{Authority,Initiator}, signed_origin as origin};

verus! {

pub struct Oracles {pub verify:game::Verify,pub hash:game::Hash256}
pub struct Context {pub prior:Seq<game::Call>,pub world:spec_fn(Row,Row)->Option<Oracles>}

// This inventory tests the game's actual enrolled key/message table at the draw
// cut. It can include duplicates or unrelated statements. No nonce is supplied.
pub open spec fn complete(prior:Seq<game::Call>,inv:Seq<Seq<u8>>)->bool {
    forall|k:Seq<u8>,m:Seq<u8>| (#[trigger]game::tables(prior).signed.contains((k,m))) &&
        advantage::tagged(m) ==> inv.contains(m)
}

proof fn tagged<A:Authority,N:Initiator>(r:Report,t:crate::setup::Trial)
    requires r.sound::<A,N>(t), ensures advantage::tagged(r.message@),
{
    reveal(Report::sound);
    let (a,u)=t.approval.unwrap();
    let (v,now,e,c)=choose|v:A,now:u64,e:crate::attestation_parser::Envelope,c:crate::attestation_document::ParsedClaims|
        #[trigger]origin::verified::<A>(v,now,u.bytes,t.approval.unwrap().0.claims,e,c,u.raw.leaf)
        && origin::tbs(e.payload@)==u.raw.input && e.signature@==u.raw.signature;
    assert(r.message@.take(18) =~= advantage::report_prefix());
}

pub open spec fn pair_run(x:Row,y:Row,ctx:Context,w:Oracles)->pair::Run {
    let before=source::verified(source::verified(ctx.prior,x.outcome),y.outcome);
    pair::Run{calls:source::log(ctx.prior,x.outcome,y.outcome),at:before.len() as int,verify:w.verify,hash:w.hash}
}

// Masking off non-collisions is only for the predecessor's counting lemma. The
// actual driver still emits every reached check and comparison on every cell.
pub open spec fn collision_kernel(inv:Seq<Seq<u8>>,ctx:Context)->pair::Kernel {
    |x:Row,y:Row| if pair::charge(x,y,inv) && (ctx.world)(x,y).is_some() {
        Some(pair_run(x,y,ctx,(ctx.world)(x,y).unwrap()))
    } else {None}
}

pub open spec fn attributed(x:Row,ctx:Context,w:Oracles)->bool {
    let r=x.outcome.unwrap().report.unwrap().raw();
    game::tables(ctx.prior).keys.contains(r.leaf) && (w.verify)(r.leaf,r.input,r.signature)
}

pub open spec fn price<N:Initiator>(x:Row,y:Row,inv:Seq<Seq<u8>>,ctx:Context)->bool {
    let world=(ctx.world)(x,y);
    match world {
        None=>fork_origin::outside(x,inv) || pair::charge(x,y,inv),
        Some(w)=>{
            let r=pair_run(x,y,ctx,w);
            game::lost(r.calls,w.verify,w.hash)
            || (fork_origin::outside(x,inv) && (!complete(ctx.prior,inv) || !attributed(x,ctx,w)))
            || (pair::charge(x,y,inv) && !pair::matches::<N>(r,x,y))
        }
    }
}

pub proof fn source_charge<A:Authority,N:Initiator>(x:Row,y:Row,inv:Seq<Seq<u8>>,ctx:Context)
    requires x.outcome.is_some() ==> x.outcome.unwrap().sound::<A,N>(),
        y.outcome.is_some() ==> y.outcome.unwrap().sound::<A,N>(),
    ensures
        (if fork_origin::outside(x,inv){1nat}else{0})+
        (if pair::paid::<N>(x,y,inv,(collision_kernel(inv,ctx))(x,y)){1nat}else{0})
        <= if price::<N>(x,y,inv,ctx){1nat}else{0nat},
{
    if pair::charge(x,y,inv) {
        let a=x.outcome.unwrap();let m=a.report.unwrap().message@;
        assert(inv.contains(m));
        pair::cell::<A,N>(x,y,inv,(collision_kernel(inv,ctx))(x,y));
    } else if fork_origin::outside(x,inv) && (ctx.world)(x,y).is_some() {
        let w=(ctx.world)(x,y).unwrap();let p=ctx.prior;
        if complete(p,inv) && attributed(x,ctx,w) {
            let a=x.outcome.unwrap();let r=a.report.unwrap();let raw=r.raw();
            tagged::<A,N>(r,a.trial@);
            assert(!game::tables(p).signed.contains((raw.leaf,raw.input)));
            let c=source::log(p,x.outcome,y.outcome);let i=p.len() as int;
            assert(c.take(i) =~= p);
            assert(c[i]==game::Call::Submit(Query::Verify(raw)));
            assert(game::alarm(game::before(c,i),Query::Verify(raw),w.verify,w.hash));
            assert(game::lost(c,w.verify,w.hash));
        }
    }
}
}
