# First-return refinement of the keyed CTR scalar law

For the selected client under the predecessor’s restricted ideal-cipher experiment, the first output triple uses a fresh initial key. If the scalar from that triple is in range, the application returns it immediately. Its rekey can hit an earlier key label without changing any scalar, waiting or exhaustion decision in that invocation.

Let `B=2^128`, `T=B(B−1)(B−2)`, `O=2^96−2^32−1`, and `H=(B−3)(B−4)`. For a fixed positive returning horizon of at most 100 draws and `F` additional reserved labels, the additive error for each source event is at most

    (O/T) · (n(F+1) + n(n−1)/2) / H.

At 100 draws with no additional labels this is less than `2^-531`. For example, the exhaustion probability is bounded above by `(O/T)^99 + (O/T)·5050/H`. The general first-key-collision bound stays as given in [the predecessor](../client-ctr-rekey-law/README.md). Real AES replacement, seed quality, complete returning successful imports, the fixed private-generator lifetime and the absence of other cipher queries remain the same premises.

[sharp.rs](sharp.rs) proves exact equality of actual and reference scores on every accepted first-output row by executing the stored-table interpreter through its original source transition. It sums both sides over every first triple, charging the earlier additive error exactly on the `O` over-range rows. The result is a joint event bound for supported scalar rank intervals, waiting and exhaustion. It does not assign an exact conditional distribution to deployed draws.

    python3 proof/client-ctr-first-return-law/check.py --verus /path/to/verus --check proof/client-ctr-first-return-law/evidence.json

In a sparse checkout use `--source` for the unchanged inherited consumer modules and `--baseline` for the checkout containing the frozen immediate predecessor. The checker pins its parent, loaded sources and tools, replays the complete strict crate, and checks three semantic mutations.
