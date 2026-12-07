//! Stateful operand costs for the reachable 32-bit DIV in the BF16 scan.
use vstd::prelude::*;
verus! {
pub struct Operands { pub high: nat, pub low: nat, pub divisor: nat }

pub open spec fn instruction(k: nat) -> Operands {
    Operands { high: 0, low: k % 155582464, divisor: 1024 }
}

// The transition can depend on the whole preceding divider history through
// its state. Other hardware effects may independently change that state.
pub type Model<S> = spec_fn(S, Operands) -> (S, nat);

pub open spec fn spent<S>(initial: S, k: nat, model: Model<S>) -> (S, nat)
    decreases k
{
    if k == 0 { (initial, 0) } else {
        let p = (k - 1) as nat;
        let (before, total) = spent(initial, p, model);
        let (after, cost) = model(before, instruction(p));
        (after, total + cost)
    }
}

pub open spec fn observed<S>(initial: S, operands: Seq<Operands>, model: Model<S>) -> (S, nat)
    decreases operands.len()
{
    if operands.len() == 0 { (initial, 0) } else {
        let (before, total) = observed(initial, operands.drop_last(), model);
        let (after, cost) = model(before, operands.last());
        (after, total + cost)
    }
}

pub proof fn observed_prefix<S>(initial: S, ops: Seq<Operands>, model: Model<S>)
    requires ops.len() <= 40762605568,
        forall|i:int| 0 <= i < ops.len() ==> #[trigger] ops[i] == instruction(i as nat),
    ensures observed(initial, ops, model) == spent(initial, ops.len(), model),
    decreases ops.len()
{
    if ops.len() > 0 {
        let p = ops.drop_last();
        assert forall|i:int| 0 <= i < p.len() implies #[trigger] p[i] == instruction(i as nat) by {
            assert(p[i] == ops[i]);
        }
        observed_prefix(initial, p, model);
        assert(ops.last() == instruction(p.len()));
    }
}

// Counts and sum are for completed divide instructions. A stop inside an
// instruction can also expose its partial progress.
pub proof fn prefix_cost<S>(initial: S, earlier: nat, later: nat, model: Model<S>, budget: nat)
    requires earlier <= later <= 40762605568,
        forall|k:nat| earlier <= k < later ==>
            (#[trigger] model(spent(initial, k, model).0, instruction(k))).1 <= budget,
    ensures spent(initial, earlier, model).1 <= spent(initial, later, model).1,
        spent(initial, later, model).1 <= spent(initial, earlier, model).1 + (later-earlier)*budget,
    decreases later
{
    if earlier < later {
        let p = (later-1) as nat;
        prefix_cost(initial, earlier, p, model, budget);
        assert((later-earlier)*budget == (p-earlier)*budget + budget) by(nonlinear_arith)
            requires p+1 == later;
    }
}
}
