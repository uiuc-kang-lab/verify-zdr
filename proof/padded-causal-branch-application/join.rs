//! Use the causal packet model in both branch-certified exterior comparisons.
use crate::{
    branch, causal, deterministic as det, envelope as host, host_composition as combined,
    hybrid, joint, machine as m, ordinary, packet_chunks as chunks, population as pop,
    raw_application::{self as raw, packet_rate as rate},
};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, support, traffic, two, workers as w};
use vstd::prelude::*;

verus! {

pub type Private = Seq<joint::PrivateReply>;
pub type Round = host::Round<causal::Action, causal::Public, Private>;

pub struct Model<B, C, G> {
    pub channels: Seq<m::Channel>,
    pub cursor: causal::Cursor<B, C, G>,
}

pub type Arm<L, Z, B, C, G> =
    combined::Arm<L, Model<B, C, G>, Z, causal::Action, causal::Public, Private>;
pub type Reserve<L, B, C, G> = branch::Reserve<L, Model<B, C, G>, Round>;
pub type Exterior<L, Z, X> = spec_fn((w::Rows, X)) -> (L, Z);

// The packet row is retained in the modeled state even if two rows have
// identical initial machine cursors. Only the generated reply is exposed.
pub open spec fn model_next<D: Hash, P: Primitives, B, C, G>(p: ordinary::Setup<P, B, C, G>)
    -> det::Next<Model<B, C, G>, causal::Action, causal::Public, Private>
{
    |s: Model<B, C, G>, _, action| {
        let cut = causal::follow::<D, _, _, _, _>(s.channels, p, s.cursor, action);
        (Model { cursor: cut.cursor, ..s }, causal::reply(cut.row))
    }
}

pub open spec fn model_guide<D: Hash, P: Primitives, B, C, G>(p: ordinary::Setup<P, B, C, G>)
    -> chunks::Guide<causal::Original<B, C, G>, Model<B, C, G>, causal::Action, causal::Public, Private>
{
    chunks::Guide {
        cursor: |s: Model<B, C, G>| s.cursor,
        steps: |s: Model<B, C, G>, _, action|
            causal::follow::<D, _, _, _, _>(s.channels, p, s.cursor, action).steps,
        next: model_next::<D, _, _, _, _>(p),
    }
}

pub proof fn original_segment<Z, D: Hash, P: Primitives, B, C, G>(
    p: ordinary::Setup<P, B, C, G>, policy: causal::Policy<Z>, tape: Z, test: causal::Test<Z>,
    s: Model<B, C, G>, history: causal::History, depth: nat,
)
    requires causal::scheduled::<_, D, _, _, _, _>(s.channels, p, policy, tape, test, s.cursor, history, depth),
    ensures chunks::conforms(model_guide::<D, _, _, _, _>(p), s.channels,
        ordinary::driver::<D, _, _, _, _>(p), policy, tape, test, s, history, depth),
    decreases depth,
{
    if depth > 0 {
        if let Some(action) = host::host_action(policy, tape, history) {
            let cut = causal::follow::<D, _, _, _, _>(s.channels, p, s.cursor, action);
            causal::reached::<D, _, _, _, _>(s.channels, p, s.cursor, action);
            let row = model_next::<D, _, _, _, _>(p)(s, history, action);
            assert(row.0.channels == s.channels);
            original_segment::<_, D, _, _, _, _>(p, policy, tape, test, row.0,
                history.push(host::Round { action, reply: row.1 }), (depth - 1) as nat);
        }
    }
}

pub proof fn erase_model_tag<Z, D: Hash, P: Primitives, B, C, G>(
    p: ordinary::Setup<P, B, C, G>, policy: causal::Policy<Z>, tape: Z,
    s: Model<B, C, G>, history: causal::History, depth: nat,
)
    ensures ({
        let after = det::end(model_next::<D, _, _, _, _>(p), policy, tape, s, history, depth);
        let raw_after = det::end(causal::guide::<D, _, _, _, _>(s.channels, p).next,
            policy, tape, s.cursor, history, depth);
        &&& after.0.channels == s.channels
        &&& after.0.cursor == raw_after.0 && after.1 == raw_after.1
    }),
    decreases depth,
{
    if depth > 0 {
        if let Some(action) = host::host_action(policy, tape, history) {
            let row = model_next::<D, _, _, _, _>(p)(s, history, action);
            let raw_row = (causal::guide::<D, _, _, _, _>(s.channels, p).next)(s.cursor, history, action);
            assert(row.0.cursor == raw_row.0 && row.1 == raw_row.1);
            erase_model_tag::<_, D, _, _, _, _>(p, policy, tape, row.0,
                history.push(host::Round { action, reply: row.1 }), (depth - 1) as nat);
        }
    }
}

pub proof fn original_transcript<Z, D: Hash, P: Primitives, B, C, G>(
    p: ordinary::Setup<P, B, C, G>, policy: causal::Policy<Z>, tape: Z, test: causal::Test<Z>,
    s: Model<B, C, G>, history: causal::History, depth: nat,
)
    requires causal::scheduled::<_, D, _, _, _, _>(s.channels, p, policy, tape, test, s.cursor, history, depth),
        causal::external_history(history) == causal::packet_history(s.cursor.state.local.history),
    ensures ({
        let end = det::end(model_next::<D, _, _, _, _>(p), policy, tape, s, history, depth);
        causal::external_history(end.1) == causal::packet_history(end.0.cursor.state.local.history)
    }),
{
    erase_model_tag::<_, D, _, _, _, _>(p, policy, tape, s, history, depth);
    causal::transcript::<_, D, _, _, _, _>(s.channels, p, policy, tape, test, s.cursor, history, depth);
}

pub open spec fn model_start<N: noise::Primitives, B, C, G>(
    roster: hybrid::Roster, row: w::Rows, bit: bool, initial: causal::Original<B, C, G>, fuel: nat,
) -> Model<B, C, G>
{
    let cs = hybrid::channels::<N>(roster, row, bit) + seq![];
    Model { channels: cs, cursor: chunks::Cursor { state: m::initial(initial, cs.len()), remaining: fuel } }
}

pub proof fn retains_orientation<N: noise::Primitives, B, C, G>(
    roster: hybrid::Roster, row: w::Rows, bit: bool, initial: causal::Original<B, C, G>, fuel: nat,
)
    ensures ({
        let at = model_start::<N, _, _, _>(roster, row, bit, initial, fuel);
        let channels = hybrid::channels::<N>(roster, row, bit) + seq![];
        at.channels == channels && at.cursor.remaining == fuel
            && at.cursor.state == m::initial(initial, channels.len())
    }),
{}

pub open spec fn map_start<N: noise::Primitives, L, Z, X, B, C, G>(
    exterior: Exterior<L, Z, X>, roster: hybrid::Roster, bit: bool,
    initial: causal::Original<B, C, G>, fuel: nat,
) -> rate::MapStart<(w::Rows, X), L, Model<B, C, G>, Z>
{
    |x: (w::Rows, X)| {
        let out = exterior(x);
        (out.0, model_start::<N, _, _, _>(roster, x.0, bit, initial, fuel), out.1)
    }
}

pub open spec fn causal_arm<N: noise::Primitives, D: Hash, P: Primitives, L, Z, X, B, C, G>(
    arm: Arm<L, Z, B, C, G>, kernel: raw::Kernel<X>, exterior: Exterior<L, Z, X>, copies: nat,
    p: ordinary::Setup<P, B, C, G>, policy: causal::Policy<Z>, test: causal::Test<Z>,
    roster: hybrid::Roster, bit: bool, initial: causal::Original<B, C, G>, fuel: nat,
) -> bool
{
    let base = pop::rows(hybrid::laws(roster));
    let rows = raw::paired(base, kernel);
    let map = map_start::<N, _, _, _, _, _, _>(exterior, roster, bit, initial, fuel);
    &&& raw::balanced(base, kernel, copies)
    &&& arm.starts == rate::starts(rows, map)
    &&& arm.system.right == det::repeated(model_next::<D, _, _, _, _>(p), arm.width)
    &&& causal::external_history(arm.history) == causal::packet_history(initial.history)
    &&& forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==> ({
        let at = rate::setup(rows[i], map);
        causal::scheduled::<_, D, _, _, _, _>(at.right.channels, p, policy, at.tape, test,
            at.right.cursor, arm.history, arm.depth)
    })
}

pub proof fn roster_cuts<N: noise::Primitives, D: Hash, P: Primitives, L, Z, X, B, C, G>(
    arm: Arm<L, Z, B, C, G>, kernel: raw::Kernel<X>, exterior: Exterior<L, Z, X>, copies: nat,
    p: ordinary::Setup<P, B, C, G>, policy: causal::Policy<Z>, test: causal::Test<Z>,
    roster: hybrid::Roster, bit: bool, initial: causal::Original<B, C, G>, fuel: nat,
)
    requires causal_arm::<N, D, _, _, _, _, _, _, _>(
        arm, kernel, exterior, copies, p, policy, test, roster, bit, initial, fuel),
    ensures ({
        let map = map_start::<N, _, _, _, _, _, _>(exterior, roster, bit, initial, fuel);
        let guides = |_: (w::Rows, X)| model_guide::<D, _, _, _, _>(p);
        let driver = ordinary::driver::<D, _, _, _, _>(p);
        rate::row_cuts::<N, _, _, _, _, _, _, _, _>(
            arm, kernel, map, copies, guides, policy, test, roster, driver, initial, fuel, bit)
    }),
{
    let rows = raw::paired(pop::rows(hybrid::laws(roster)), kernel);
    let map = map_start::<N, _, _, _, _, _, _>(exterior, roster, bit, initial, fuel);
    let guides = |_: (w::Rows, X)| model_guide::<D, _, _, _, _>(p);
    let driver = ordinary::driver::<D, _, _, _, _>(p);
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 implies ({
        let r = rate::setup(rows[i], map);
        let guide = guides(rows[i].0);
        let cs = hybrid::channels::<N>(roster, rows[i].0.0, bit) + seq![];
        &&& (guide.cursor)(r.right) == (chunks::Cursor { state: m::initial(initial, cs.len()), remaining: fuel })
        &&& det::agrees(arm.system.right, guide.next, policy, r.tape, r.right, arm.history, arm.width, arm.depth)
        &&& chunks::conforms(guide, cs, driver, policy, r.tape, test, r.right, arm.history, arm.depth)
    }) by {
        let r = rate::setup(rows[i], map);
        let next = model_next::<D, _, _, _, _>(p);
        retains_orientation::<N, _, _, _>(roster, rows[i].0.0, bit, initial, fuel);
        original_segment::<_, D, _, _, _, _>(p, policy, r.tape, test, r.right, arm.history, arm.depth);
        det::repeat_agrees(next, policy, r.tape, r.right, arm.history, arm.width, arm.depth);
    }
}

pub proof fn roster_rate<N: noise::Primitives, D: Hash, P: Primitives, L, Z, X, B, C, G>(
    arm: Arm<L, Z, B, C, G>, kernel: raw::Kernel<X>, exterior: Exterior<L, Z, X>, copies: nat,
    p: ordinary::Setup<P, B, C, G>, policy: causal::Policy<Z>, test: causal::Test<Z>,
    roster: hybrid::Roster, bit: bool, initial: causal::Original<B, C, G>, fuel: nat,
)
    requires causal_arm::<N, D, _, _, _, _, _, _, _>(
        arm, kernel, exterior, copies, p, policy, test, roster, bit, initial, fuel),
    ensures ({
        let c = combined::counts(arm, policy, test);
        let mass = support::mass(hybrid::laws(roster));
        let driver = ordinary::driver::<D, _, _, _, _>(p);
        let score = hybrid::score::<N, _>(roster, seq![], driver, initial, fuel, bit);
        c.modeled * mass == score * c.total
    }),
{
    let map = map_start::<N, _, _, _, _, _, _>(exterior, roster, bit, initial, fuel);
    let guides = |_: (w::Rows, X)| model_guide::<D, _, _, _, _>(p);
    let driver = ordinary::driver::<D, _, _, _, _>(p);
    roster_cuts::<N, D, _, _, _, _, _, _, _>(arm, kernel, exterior, copies, p, policy, test, roster, bit, initial, fuel);
    rate::realizes_from_cuts::<N, _, _, _, _, _, _, _, _>(
        arm, kernel, map, copies, guides, policy, test, roster, driver, initial, fuel, bit);
    rate::rate::<N, _, _, _, _, _, _, _, _>(
        arm, kernel, map, copies, policy, test, roster, driver, initial, fuel, bit);
}

pub proof fn application<N: noise::Primitives, D: Hash, P: Primitives, L, R, Z, X, Y, B, C, G>(
    real_arm: Arm<L, Z, B, C, G>, ideal_arm: Arm<R, Z, B, C, G>,
    real_reserve: Reserve<L, B, C, G>, ideal_reserve: Reserve<R, B, C, G>,
    real_kernel: raw::Kernel<X>, ideal_kernel: raw::Kernel<Y>,
    real_start: Exterior<L, Z, X>, ideal_start: Exterior<R, Z, Y>, real_copies: nat, ideal_copies: nat,
    p: ordinary::Setup<P, B, C, G>, policy: causal::Policy<Z>, test: causal::Test<Z>,
    roster: hybrid::Roster, initial: causal::Original<B, C, G>, fuel: nat,
    precision: nat, caps: Seq<nat>,
)
    requires branch::arm_certificate(real_arm, real_reserve, policy, test),
        branch::arm_certificate(ideal_arm, ideal_reserve, policy, test),
        causal_arm::<N, D, _, _, _, _, _, _, _>(
            real_arm, real_kernel, real_start, real_copies, p, policy, test, roster, true, initial, fuel),
        causal_arm::<N, D, _, _, _, _, _, _, _>(
            ideal_arm, ideal_kernel, ideal_start, ideal_copies, p, policy, test, roster, false, initial, fuel),
        precision > 0, support::mass(hybrid::laws(roster)) > 0, two::scale() > 0,
        hybrid::sensitive::qualified::<N, _>(
            roster, seq![], ordinary::driver::<D, _, _, _, _>(p), initial, fuel, precision, caps),
    ensures ({
        let driver = ordinary::driver::<D, _, _, _, _>(p);
        let packet = rate::packet::<N, _>(roster, driver, initial, fuel, precision, caps);
        let a = branch::counts(real_arm, real_reserve, policy, test);
        let b = branch::counts(ideal_arm, ideal_reserve, policy, test);
        &&& combined::compatible(a, b, packet)
        &&& (packet.precision * packet.roster) as int * combined::score(a, b) <= combined::numer(a, b, packet)
        &&& -(packet.precision * packet.roster) as int * combined::score(a, b) <= combined::numer(a, b, packet)
    }),
{
    roster_rate::<N, D, _, _, _, _, _, _, _>(
        real_arm, real_kernel, real_start, real_copies, p, policy, test, roster, true, initial, fuel);
    roster_rate::<N, D, _, _, _, _, _, _, _>(
        ideal_arm, ideal_kernel, ideal_start, ideal_copies, p, policy, test, roster, false, initial, fuel);
    let driver = ordinary::driver::<D, _, _, _, _>(p);
    hybrid::sensitive::telescope::<N, _>(roster, seq![], driver, initial, fuel, precision, caps);
    let packet = rate::packet::<N, _>(roster, driver, initial, fuel, precision, caps);
    assert(combined::distance(packet.precision * packet.ideal, packet.precision * packet.real)
        == traffic::dist(packet.precision * packet.ideal, packet.precision * packet.real));
    branch::application(real_arm, ideal_arm, real_reserve, ideal_reserve, policy, test, packet);
}

}
