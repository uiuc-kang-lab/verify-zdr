# Substituting the game's real signing-slot budget

The public approval threshold can use the game's own `Nleaf × Nissue` ceiling. Each allocated leaf slot records its public key bytes and the positions of its permitted signing calls in the common chronological trace. Every actual Sign with a report-tagged raw message must have an index naming that exact occurrence and key. There are at most `Nleaf` slots and at most `Nissue` positions per slot. The budget allows repeated messages and repeated key encodings in distinct slots. Extra or duplicate listed positions cannot cover two different ordinals with one entry. An archived tracked signature must also be explained by an actual earlier signing in the common game history.

`replication_capacity` walks from each element of the original signed-message inventory to its actual Sign occurrence. It proves that inventory is a subset of the union of messages read from the indexed positions and bounds the union by the product. `slot_residual` substitutes this product directly into the preceding weighted `single_game_floor`. When the index condition holds on every positive-weight ideal trajectory, the residual union consists only of the uncovered distinct-challenge quota excess and disagreement on a reached comparison's hash. `approval_capacity` applies the same result to the original chronological Verify/Compare path. An external reduction must realize this schedule and common loss event with the game keys, oracle semantics, time and query budgets. No physical signer or bound on ordinary deployment behavior is obtained from these administrative positions. [Checked slot theorem](resources.rs) · [Observer and weighted inequality](README.md)

Replay the frozen source and executable article, then its modular extension.

```sh
source scripts/env.sh
python3 -B proof/approval-statement-reuse/check.py --check
python3 -B proof/approval-statement-reuse/check_resources.py --check
```

The additional checker reconstructs the same compiled-stage sources, checks all predecessor and tool pins, appends only this proof module, and verifies every obligation in that module. It rejects proof-escape constructs in the extension. The canonical `--check` replay also verifies the production crate and supplement together with `--no-cheating`. Use `--full` to regenerate that complete receipt; omitting both flags selects a modular development check with a null full-join count. It checks that the mutations actually fail the intended proof obligation. The parent crate does not reference the extension. [Replay](check_resources.py)
