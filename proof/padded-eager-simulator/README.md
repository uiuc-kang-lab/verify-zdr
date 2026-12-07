# Receipt activation at the final response byte

The selected padded ARM64 client can enter receipt processing as soon as its 61,474-byte response read succeeds. A host that reads exactly the remaining bytes can still be at phase four in the public framing schedule until its next positive-budget read. The previously checked simulator refused a fresh receipt activation in this interval. Its application bound charged the weight of trials reaching that ordering. [ARM64 reader](../padded-client-response-read/README.md) · [Earlier ordering bound](../padded-exact-fill-bound/README.md)

The new simulator implements that ordering directly. At a receipt activation, it examines the selected worker's public cursor and the response length in the already observed header. If the complete frame is present at offset 61,474, the receipt planner temporarily treats the selected worker as ready. It retains the original observer cursor after the activation. A subsequent end probe still returns the original empty end marker. A short response, duplicate poll, and service confirmation follow their original addressed rules. The executable gate takes a borrowed socket table, examines one entry and at most four header bytes, and issues zero port queries. [Public gate, ideal transition and history theorem](eager.rs)

The checker stages the original V2 network world's proposer, private functionality and publisher, changing the receipt planner alone. The private functionality performs the original addressed poll. A receipt activation leaves the public port state unchanged. For any equal-length tapes, related initial states and adaptive bounded schedule, the eager source and this simulator have equal histories until a public read returns a different answer. This includes histories where an environment uses an earlier private delivery to select its next public signal.

For a positive-mass finite roster, let `M` be its total weight, `K` the cryptographic scale, `H` the roster's cryptographic cost for the eager history test, `R` the real-side weight of first discrepancies with the eager source model, and `D` the alternate-arm weight reaching a differing public read. The acceptance-probability bound is

```text
H / (K × M) + (R + D) / M
```

An early receipt matching the public rule contributes no separate ordering charge. The proof recomputes the cryptographic cost for the new tester. It requires the exterior trial laws to have the indicated roster marginals and the workers to satisfy the original cryptographic comparison premises. The port generator is a parameter fixed for the comparison. An approved deployment still needs a feasible generator with the prescribed access, bounds on its reached read discrepancies and on the real-side discrepancies, and the joint law of setup, scheduling and leakage. [Weighted theorem](advantage.rs) · [Single restricted port](../padded-simulator-port/README.md)

Run from the repository root using Python 3.11 or later with `cryptography`. Select Rust 1.100.0 and the pinned Verus installation through `source scripts/env.sh`. If invoking the verifier in a container, `ZDR_VERUS` can name a wrapper and `ZDR_VERUS_TOOLS` must point to the corresponding release directory. The checkout and temporary directories must be accessible at the same paths.

```sh
python3 -B proof/padded-eager-simulator/check.py > /tmp/padded-eager-simulator.json
```

The checker rebuilds the boundary, primitive base and roster, then verifies the combined application sources with `--no-cheating --compile`. The controls reject an incorrect native gate, waiting for the observer's end probe, advancing its cursor at receipt time, and discarding a differing read. [Checker](check.py) · [Strict receipt](evidence.json)
