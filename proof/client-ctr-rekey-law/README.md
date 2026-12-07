# An ideal-cipher bound for the selected client's repeated private draws

A successful 48-byte private AES-256 CTR_DRBG call emits three consecutive counter blocks, installs blocks four and five as its next key, and installs block six as its next counter. The native binding and callback controls are in [the predecessor](../client-ctr-block-state/README.md). This article replaces the predecessor’s assumption of a newly sampled distinct output triple at each step with a restricted ideal-cipher experiment. Each AES key has one independent uniformly random permutation of the 128-bit block alphabet, retained across reuse. The seed key and counter can be fixed.

Let `B=2^128`, `T=B(B−1)(B−2)`, `H=(B−3)(B−4)` and `O=2^96−2^32−1`. Let `F` be the number of additional reserved key labels before this run. For at most `n` returning draws, the chance that a derived two-block key first hits a prior or reserved key is at most

    (n(F+1) + n(n−1)/2) / H.

For 100 draws this is `(100F+5050)/H`. With no reserved labels it is less than `2^-243`. The count charges the final rekey as well. The same formula applies to stopped prefixes and to the 99 transitions before the hundredth call. A duplicate in the supplied list of reserved labels only makes the bound looser.

For every fixed horizon and every supported scalar rank interval, waiting event or exhaustion event, the keyed experiment’s event probability differs from the predecessor’s probability by at most this additive error. In the comparison distribution, waiting through `n≤99` draws has probability `(O/T)^n`, and exhaustion by the hundredth draw has probability `(O/T)^99`. Retained scalar ranks have equal mass in that comparison. The additive statement concerns the original joint events. Conditioning on retention would also require accounting for its probability. A real permutation still excludes repeated blocks and zero on each call, including when the key repeats.

## Derivation

* [permutation.rs](permutation.rs) gives two inverse descriptions of a finite table on its in-domain inputs. Each valid table exposes a unique triple ticket `z`, ordered rekey-pair ticket `q` and final counter ticket `r`. Its residual permutation fixes the first six positions. Composition and removal of that residual are mutually inverse on the block alphabet. Every `(z,q,r)` has the same number of full completions. Reindexing by the incoming counter covers counter wrap.
* [coupling.rs](coupling.rs) installs a table when a key is first reached. A reused key reads the original permutation at the new counter. The state consumes actual output blocks 1–3 in the predecessor’s original range transition, concatenates blocks 4–5, and retains block 6. The keyed and fresh-triple executions agree before a charged label occurs. `honest_step` proves the source comparison and absence of a zero restart for any used valid table, independently of collisions.
* [mass.rs](mass.rs) fixes the *entire* sequence of reference output triples. At fixed `z`, each forbidden label occurs at most once among the `H` ordered two-block tickets. The induction counts the original finite pair-tape tree while allowing all previously derived labels to depend on earlier choices. Fixing the whole output row retains this bound when the current output determines whether the source continues.
* [transfer.rs](transfer.rs) counts the result of the same keyed interpreter over pair tapes. Its per-row bound covers any source stopping policy driven by the current returning ordinal and range outcome. For a fixed returning horizon `source_transfer` sums both sides over output tickets, identifies the comparison sum with the predecessor’s exact `sampling::mass` and proves both directions of the error inequality. The bound holds for each fixed sequence of sixth-block tickets and completing permutations. Independent uniform choices for those objects preserve it.
* [finite.py](finite.py) exhausts all 40,320 labelled permutations on eight blocks. It checks exposure multiplicity, conditional rekey counts for 250 continued rows, 8,000 three-step pair tapes and an explicit repeated key at a changed counter.

## Experiment boundary

The initial seed and reserved labels are fixed independently of unqueried ideal tables. All initially installed tables lie under reserved labels, and the initial key is fresh. The experiment accounts for every key query in this private sequence. It assumes successful calls on one live generator, unchanged provider selection, fixed key width, successful caller import, no additional input, no reseed, and no concurrent external cipher queries, state resets or mutation. An exhausted or successful range call stops consuming answers. The cost is measured in returning calls. Real AES ideal-cipher replacement, real seed quality and independence, OS/provider lifetime, failing calls, timing and operator approval remain external.

## Replay

From the repository root with the pinned Verus distribution, its Rust toolchain and Z3 on the configured paths, run

    python3 proof/client-ctr-rekey-law/check.py --verus /path/to/verus --check proof/client-ctr-rekey-law/evidence.json

Use `--source /path/to/checkout` to locate the unchanged parent articles in a sparse checkout. The checker validates all selected source identities and the native predecessor receipt, runs the complete staged crate with one verifier thread and no cheating, checks semantic mutations and repeats the finite experiment. It requires no new native binaries, service access or signing material.
