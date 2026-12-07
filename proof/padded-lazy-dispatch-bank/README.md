# Deferred worker selection for the dynamic public dispatcher

The protected cursor starts empty. On an honest launch or positive send to an in-range address, it checks only the newly needed prefix of the original roster. It uses the existing bounded worker selector and retains each successful context and arbitrary-width coordinate. The first unsuccessful selection is recorded once. Every later missing address returns an empty handle, even if its own tape would have succeeded. A designation or ordinary enrollment by itself requests no row. Looking up a later honest worker still checks any preceding, previously unexamined ordinary-role indices, because an exhaustion there blocks the rest of this bank. Repeating a lookup uses the cached result. [Native cursor and address lookup](lazy.rs) · [Original worker selector](../padded-public-stopped-candidate/decoding.rs)

For every tape, public policy, environment and finite fuel horizon of the modeled dynamic dispatcher, `every_cut` proves equality of the entire stopped dispatcher state. The lazy run calls the original `turn`, `chosen` and `apply` routines. Its comparison includes host and private histories, saved participant states, inboxes and the attempt journal. The address examined at each step depends only on the reached move. `same_tally` replaces the eager vote in the original full retry-tape sum without changing any successful or exhausted vote or the experiment’s denominator. This equality is pointwise and requires no agreement between two separately supplied native execution laws. [Dispatcher](../padded-dynamic-emission/dispatch.rs) · [Original tally](../padded-dynamic-dispatch-population/population.rs)

The work bound uses **H**, one plus the highest in-range address requested by an honest launch or positive send before the stop, or zero if there was none. Let **K** be the number of consecutive successful worker selections from the front of the original full tape. The cursor makes exactly **min(H, K + 1)** worker-selector calls, retaining **min(H, K)** handles. When H ≤ K, no failure is reached. The original eager dispatcher defines H independently of the lazy cursor. The `work` lemma determines the final cursor, and the executable `seek`/ `lookup` contracts count each underlying selector invocation. These are worker calls, each of which can consume multiple candidate words. [Cost and native refinement](lazy.rs)

The executable cursor receives borrowed worker input slices satisfying the existing encoding preconditions. The proof does not generate those slices from a physical entropy device. The hybrid’s construction of Noise epoch states and its environment and policy callbacks remain the original specification functions. The equality applies to the modeled stopped histories. Native provisioning times, memory accesses, blocked operations and the cost or efficiency of an arbitrary policy still require separate evidence.

## Reproduce

Use the repository’s qualified Verus and Rust 1.100.0 environment. The full checker validates the predecessor source pins, rebuilds strict boundary and roster exports, checks the joined graph and exercises semantic changes to the first exhaustion, lazy lookup, work count and stopped vote.

```sh
python3.11 -B proof/padded-lazy-dispatch-bank/check.py > /tmp/lazy-dispatch-bank.json
```

[Checker](check.py) · [Verification receipt](evidence.json)
