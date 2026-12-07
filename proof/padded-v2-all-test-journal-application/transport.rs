//! Reuse original optional-ticket qualifications for a different journal test.
use crate::{adaptive_law as law, covered_absence, direct_receive as direct, hybrid, machine as m,
    native_scored as native, optional_application as app, optional_arm, packet_chunks as chunks,
    population as pop, prepending_terminal as terminal, raw_application as raw,
    serial_timing as serial, substitution as sub, timing_session as timed};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, workers as w};
use vstd::prelude::*;

verus! {

pub type Missing<L,Q,V> = law::Missing<L,timed::Round<Q,V>>;
pub type Attachment<X,L,M,B,C,G,K,Q,V,Z> =
    app::Attachment<X,L,M,serial::Session<B,C,G,K,Q,V>,Z,Q,V>;

pub open spec fn retest_arm<L,M,Q,V,Z>(
    arm:app::Arm<L,M,Q,V>, tape:Z, test:sub::Test<Z,Q,V>, left_missing:Missing<L,Q,V>,
) -> app::Arm<L,M,Q,V> {
    optional_arm::Arm { left_missing, right_missing: |_:M,h:timed::History<Q,V>| test(tape,h), ..arm }
}

pub open spec fn qualified_tape<N:noise::Primitives,D:Hash,P:Primitives,X,L,M,B,C,G,K,Q,V,Z>(
    p:timed::Setup<P,B,C,G,K,Q,V,Z>, boundary:serial::Source<Q,V>, returns:direct::Source<Q,V>,
    stops:terminal::Source<Q,V>, roster:hybrid::Roster, body:native::Body<B,C,G,K,Q,V>,
    epoch:nat, address:nat, fuel:nat, cuts:Attachment<X,L,M,B,C,G,K,Q,V,Z>, bit:bool,
) -> bool {
    let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,roster,body,epoch,address,fuel);
    let rows = raw::paired(pop::rows(hybrid::laws(roster)),cuts.kernel);
    let mask = app::terminal_covered::<N,D,_,_,_,_,_,_,_,_,_>(p,stops,game,cuts.claimed,bit);
    forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 && mask(rows[i].0)
        ==> (cuts.map)(rows[i].0).2 == p.native.tape
}

pub proof fn same_mask<N:noise::Primitives,D:Hash,P:Primitives,X,B,C,G,K,Q,V,Z>(
    p:timed::Setup<P,B,C,G,K,Q,V,Z>, test:sub::Test<Z,Q,V>,
    boundary:serial::Source<Q,V>, returns:direct::Source<Q,V>, stops:terminal::Source<Q,V>,
    roster:hybrid::Roster, body:native::Body<B,C,G,K,Q,V>,
    epoch:nat, address:nat, fuel:nat, claimed:spec_fn((w::Rows,X))->bool, bit:bool,
)
    ensures ({
        let q = sub::retest(p,test);
        let a = terminal::experiment::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,roster,body,epoch,address,fuel);
        let b = terminal::experiment::<D,_,_,_,_,_,_,_,_>(q,boundary,returns,stops,roster,body,epoch,address,fuel);
        app::terminal_covered::<N,D,_,_,_,_,_,_,_,_,_>(p,stops,a,claimed,bit)
            == app::terminal_covered::<N,D,_,_,_,_,_,_,_,_,_>(q,stops,b,claimed,bit)
    }),
{
    hide(chunks::advance);
    let q = sub::retest(p,test);
    let a = terminal::experiment::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,roster,body,epoch,address,fuel);
    let b = terminal::experiment::<D,_,_,_,_,_,_,_,_>(q,boundary,returns,stops,roster,body,epoch,address,fuel);
    sub::terminal_motion::<D,_,_,_,_,_,_,_,_>(p,test,boundary,returns,stops);
    assert(a.roster == roster && b.roster == roster && a.initial == b.initial && a.fuel == b.fuel);
    let old = app::terminal_covered::<N,D,_,_,_,_,_,_,_,_,_>(p,stops,a,claimed,bit);
    let new = app::terminal_covered::<N,D,_,_,_,_,_,_,_,_,_>(q,stops,b,claimed,bit);
    assert(old =~= new) by {
        assert forall|row:(w::Rows,X)| #[trigger] old(row) == new(row) by {
            let cs = hybrid::channels::<N>(roster,row.0,bit) + seq![];
            let start = chunks::Cursor { state:m::initial(a.initial,cs.len()), remaining:a.fuel };
            if old(row) {
                assert forall|n:nat| n <= b.fuel implies
                    terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(q,stops,
                        (#[trigger] chunks::advance(cs,b.driver,start,n)).state.local) by {
                    let prior = chunks::advance(cs,a.driver,start,n);
                    assert(terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(p,stops,prior.state.local));
                    sub::same_advance(cs,a.driver,b.driver,start,n);
                }
                assert(new(row));
            }
            if new(row) {
                assert forall|n:nat| n <= a.fuel implies
                    terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(p,stops,
                        (#[trigger] chunks::advance(cs,a.driver,start,n)).state.local) by {
                    let after = chunks::advance(cs,b.driver,start,n);
                    assert(terminal::coverage_admissible::<D,_,_,_,_,_,_,_,_>(q,stops,after.state.local));
                    sub::same_advance(cs,a.driver,b.driver,start,n);
                }
                assert(old(row));
            }
        }
    }
}

pub proof fn qualifies<N:noise::Primitives,D:Hash,P:Primitives,X,L,M,B,C,G,K,Q,V,Z>(
    p:timed::Setup<P,B,C,G,K,Q,V,Z>, test:sub::Test<Z,Q,V>,
    boundary:serial::Source<Q,V>, returns:direct::Source<Q,V>, stops:terminal::Source<Q,V>,
    roster:hybrid::Roster, body:native::Body<B,C,G,K,Q,V>, epoch:nat, address:nat, fuel:nat,
    arm:app::Arm<L,M,Q,V>, cuts:Attachment<X,L,M,B,C,G,K,Q,V,Z>, bit:bool, left_missing:Missing<L,Q,V>,
)
    requires ({
        let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,roster,body,epoch,address,fuel);
        app::qualifies::<N,D,_,_,_,_,_,_,_,_,_,_,_>(p,stops,game,arm,cuts,bit)
    }),
    qualified_tape::<N,D,_,_,_,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,roster,body,epoch,address,fuel,cuts,bit),
    ensures ({
        let q = sub::retest(p,test);
        let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(q,boundary,returns,stops,roster,body,epoch,address,fuel);
        app::qualifies::<N,D,_,_,_,_,_,_,_,_,_,_,_>(
            q,stops,game,retest_arm(arm,p.native.tape,test,left_missing),cuts,bit)
    }),
{
    hide(chunks::advance);
    hide(crate::silent_stop::covered);
    hide(app::terminal_covered);
    let q = sub::retest(p,test);
    let old_game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,roster,body,epoch,address,fuel);
    let new_game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(q,boundary,returns,stops,roster,body,epoch,address,fuel);
    let old = app::terminal_covered::<N,D,_,_,_,_,_,_,_,_,_>(p,stops,old_game,cuts.claimed,bit);
    let new = app::terminal_covered::<N,D,_,_,_,_,_,_,_,_,_>(q,stops,new_game,cuts.claimed,bit);
    same_mask::<N,D,_,_,_,_,_,_,_,_,_>(p,test,boundary,returns,stops,roster,body,epoch,address,fuel,cuts.claimed,bit);
    assert(old == new);
    assert(old_game.roster == roster && new_game.roster == roster && old_game.initial == new_game.initial
        && old_game.fuel == fuel && new_game.fuel == fuel);
    let next_arm = retest_arm(arm,p.native.tape,test,left_missing);
    let rows = raw::paired(pop::rows(hybrid::laws(roster)),cuts.kernel);
    assert forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 && new(rows[i].0) implies ({
        let x = rows[i].0;
        let g = (cuts.guides)(x);
        let (_,model,tape) = (cuts.map)(x);
        let cs = hybrid::channels::<N>(roster,x.0,bit) + seq![];
        &&& (g.cursor)(model) == (chunks::Cursor { state:m::initial(new_game.initial,cs.len()), remaining:fuel })
        &&& crate::silent_stop::covered(new_game,g,next_arm.right,next_arm.right_missing,cs,tape,model,
            next_arm.history,next_arm.width,next_arm.depth)
    }) by {
        let x = rows[i].0;
        let g = (cuts.guides)(x);
        let (_,model,tape) = (cuts.map)(x);
        let cs = hybrid::channels::<N>(roster,x.0,bit) + seq![];
        assert(old(x) && tape == p.native.tape);
        covered_absence::any_journal_test::<D,_,_,_,_,_,_,_,_,_>(
            p,test,boundary,returns,stops,roster,body,epoch,address,fuel,g,arm.right,arm.right_missing,
            cs,model,arm.history,arm.width,arm.depth);
    }
}

} // verus!
