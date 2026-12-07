//! Apply one fixed family of original-row certificates to a weighted arm.
use crate::{all_policy_application as all, envelope as host, hybrid, machine as m,
    optional_application as app, optional_arm as arm, optional_host_mixture as mix,
    packet_chunks as chunks, packet_coverage as packet, policy_cuts as cuts,
    population as pop, raw_application as raw, silent_stop as silent, soundness,
    timing_session as timing};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, support, workers as w};
use vstd::prelude::*;

verus! {

pub type Row<X> = (w::Rows,X);

#[verifier::reject_recursive_types(X)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(G)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(V)]
pub struct Source<X,M,B,C,G,K,Q,V> {
    pub allowed: packet::Allowed<Q,V>,
    pub certificate: spec_fn(Row<X>) -> cuts::Closure<M,B,C,G,K,Q,V>,
    pub supports: spec_fn(Row<X>, packet::Cursor<B,C,G,K,Q,V>) -> bool,
}

pub open spec fn original_row<N:noise::Primitives,D:Hash,P:Primitives,L,X,M,B,C,G,K,Q,V,Z>(
    base: timing::Setup<P,B,C,G,K,Q,V,Z>, enrollment: mix::Enrollment<Q,V>, game: app::Game<B,C,G,K,Q,V,Z>,
    original: all::Original<L,X,M,Z,Q,V>, joined: all::PacketCuts<X,packet::State<B,C,G,K,Q,V>,M,Q,V>,
    source: Source<X,M,B,C,G,K,Q,V>, row:Row<X>, bit:bool,
) -> bool {
    let c = (source.certificate)(row);
    let supports = |at| (source.supports)(row,at);
    let (_,model,tape) = (original.map)(row);
    let channels = hybrid::channels::<N>(game.roster,row.0,bit) + seq![];
    let at = chunks::Cursor { state: m::initial(game.initial,channels.len()), remaining:game.fuel };
    &&& tape == base.native.tape && c.allowed == source.allowed
    &&& c.guide == (joined.guides)(row)
    &&& c.table == original.arm.right && c.missing == original.arm.right_missing && c.width == original.arm.width
    &&& (c.guide.cursor)(model) == at && supports(at)
    &&& (c.supports)(model,original.arm.history,original.arm.depth)
    &&& packet::stable::<D,_,_,_,_,_,_,_,_>(base,enrollment.boundary,enrollment.returned,
        enrollment.terminal,channels,c.allowed,supports)
    &&& cuts::closed::<D,_,_,_,_,_,_,_,_,_>(base,enrollment.boundary,enrollment.returned,
        enrollment.terminal,game,channels,c,original.arm.depth)
}

pub open spec fn original_arm<N:noise::Primitives,D:Hash,P:Primitives,L,X,M,B,C,G,K,Q,V,Z>(
    base: timing::Setup<P,B,C,G,K,Q,V,Z>, enrollment: mix::Enrollment<Q,V>, game: app::Game<B,C,G,K,Q,V,Z>,
    original: all::Original<L,X,M,Z,Q,V>, joined: all::PacketCuts<X,packet::State<B,C,G,K,Q,V>,M,Q,V>,
    source: Source<X,M,B,C,G,K,Q,V>, bit:bool,
) -> bool {
    let ws = hybrid::laws(game.roster);
    let rows = soundness::attached_rows(game.roster,original.kernel);
    &&& original.arm.width > 0 && original.copies > 0 && support::mass(ws) > 0
    &&& raw::balanced(pop::rows(ws),original.kernel,original.copies)
    &&& arm::normalized(original.arm.left,original.arm.width) && arm::normalized(original.arm.right,original.arm.width)
    &&& forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==> {
        let x = rows[i].0;
        &&& (original.source.packet_covered)(x) ==> (joined.claimed)(x)
        &&& (joined.claimed)(x) ==> original_row::<N,D,_,_,_,_,_,_,_,_,_,_,_>(
            base,enrollment,game,original,joined,source,x,bit)
    }
}

pub proof fn packet_qualified_for_any_policy<N:noise::Primitives,D:Hash,P:Primitives,L,X,M,B,C,G,K,Q,V,Z>(
    base: timing::Setup<P,B,C,G,K,Q,V,Z>, enrollment: mix::Enrollment<Q,V>, game: app::Game<B,C,G,K,Q,V,Z>,
    original: all::Original<L,X,M,Z,Q,V>, joined: all::PacketCuts<X,packet::State<B,C,G,K,Q,V>,M,Q,V>,
    source: Source<X,M,B,C,G,K,Q,V>, bit:bool, policy: all::Policy<Z,Q,V>,
)
    requires game.test == base.test,
        forall|s:packet::State<B,C,G,K,Q,V>| #[trigger] (game.journal)(s) == s.timed.journal,
        host::lawful(policy,base.native.tape,source.allowed),
        original_arm::<N,D,_,_,_,_,_,_,_,_,_,_,_>(base,enrollment,game,original,joined,source,bit),
    ensures ({
        let p = cuts::with_policy(base,policy);
        let selected = cuts::selected_game::<D,_,_,_,_,_,_,_,_>(
            p,enrollment.boundary,enrollment.returned,enrollment.terminal,game);
        all::packet_qualified::<N,D,_,_,_,_,_,_,_,_,_,_,_>(p,enrollment,selected,original,joined,bit)
    }),
{
    let p = cuts::with_policy(base,policy);
    let selected = cuts::selected_game::<D,_,_,_,_,_,_,_,_>(
        p,enrollment.boundary,enrollment.returned,enrollment.terminal,game);
    let rows = soundness::attached_rows(game.roster,original.kernel);
    let legal = app::terminal_covered::<N,D,_,_,_,_,_,_,_,_,_>(p,enrollment.terminal,selected,joined.claimed,bit);
    assert forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0
        && (joined.claimed)(rows[i].0) implies {
        let x = rows[i].0;
        let g = (joined.guides)(x);
        let (_,model,tape) = (original.map)(x);
        let cs = hybrid::channels::<N>(selected.roster,x.0,bit) + seq![];
        &&& legal(x)
        &&& (g.cursor)(model) == (chunks::Cursor {
            state: m::initial(selected.initial,cs.len()), remaining:selected.fuel,
        })
        &&& silent::covered(selected,g,original.arm.right,original.arm.right_missing,
            cs,tape,model,original.arm.history,original.arm.width,original.arm.depth)
    } by {
        let x = rows[i].0;
        let (_,model,_) = (original.map)(x);
        let supports = |at| (source.supports)(x,at);
        cuts::covers_original_row::<N,D,_,_,_,_,_,_,_,_,_,_>(
            base,enrollment.boundary,enrollment.returned,enrollment.terminal,game,
            (source.certificate)(x),model,original.arm.history,original.arm.depth,
            joined.claimed,x,bit,supports,policy);
    }
    assert forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 && legal(rows[i].0) implies ({
        let x = rows[i].0;
        let g = (joined.guides)(x);
        let (_,model,tape) = (original.map)(x);
        let cs = hybrid::channels::<N>(selected.roster,x.0,bit) + seq![];
        &&& (g.cursor)(model) == (chunks::Cursor {
            state: m::initial(selected.initial,cs.len()), remaining:selected.fuel,
        })
        &&& silent::covered(selected,g,original.arm.right,original.arm.right_missing,
            cs,tape,model,original.arm.history,original.arm.width,original.arm.depth)
    }) by {
        assert((joined.claimed)(rows[i].0));
    }
}

}
