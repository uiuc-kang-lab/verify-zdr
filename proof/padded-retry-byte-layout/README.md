# From interleaved bytes to heterogeneous retry tapes

Fix the worker count and a plan giving the byte width and attempt limit for each worker's context and coordinate draws. In canonical order, reserve every context attempt and then every coordinate attempt for each worker. A word occupies exactly its specified number of consecutive bytes in little-endian order. For a plan reserving `B` bytes, every one of the `256^B` byte strings corresponds to exactly one valid family of rank tapes. Each word of width `w` contributes one rank from 0 through `256^w − 1`. Width zero therefore contributes a zero rank **for every attempt**. An attempt count of zero contributes the empty tape. [Layout and inverse proofs](layout.rs)

`read_back` and `write_back` invert the word operations. `from_bytes` and `from_ranks` lift them to all workers, preserving rejected words and all unconsumed words after acceptance, failure or a scheduler stop. `membership` identifies the image with the full Cartesian product of the per-word rank ranges. The executable `select` calls the existing selector on actual byte vectors. Its returned attempt index and row satisfy the original `joint_law::first` and weighted-row draw contracts on the ranks decoded from the flattened bytes. [Executable selector](../padded-retry-selector/selector.rs)

For every Boolean event on the complete rank tapes, `law` proves that the count of stream inputs yielding that event under the causal interleaving equals the number of valid rank families satisfying it. The scheduler uses the public cell labels and prior returned history. Its stopping rule preserves the unused suffix in canonical order. The theorem `denominator` equates the byte-space cardinality with the original `joint_law::all(workers,plan)`, including an empty worker list. Under a jointly uniform complete input stream conditioned on the fixed inputs, division by that common denominator gives the independent uniform rank-tape probability for any such event. [Interleaving law](../padded-interleaved-entropy/interleaved.rs) · [Original rank denominator](../padded-rank-joint-law/law.rs)

Deployment still needs to identify the reserved positions and public plan with the calls made by the measured executable, justify the scheduler's information at each return, and establish the conditional joint byte law and treatment of provider errors. This finite theorem gives no bound on the time required for a pending call to return.

Run from the repository root using the pinned Rust and Verus toolchain. Set `ZDR_VERUS` to the verifier executable. If using a launcher, set `ZDR_VERUS_TOOLS` to the directory containing the pinned verifier files.

```sh
python3 -B proof/padded-retry-byte-layout/check.py > /tmp/padded-retry-byte-layout.json
```

The checker rebuilds the boundary, privacy and roster imports and compiles the complete staged article with strict verification. Its three controls discard zero-width attempts, reverse byte order, and reuse context bytes for the coordinate. [Checker](check.py) · [Verification receipt](evidence.json)
