# Stopping on the host’s public I/O

A host observer may stop after any completed public I/O item, or before the first item. Its rule receives a public seed and exactly the prefix it has seen. An item can carry a fragment and an explicit observable terminal marker. The output retains the seen items, whether the rule fired, and whether the last item carried that marker. Both flags can be true. Exhausting the available input with neither condition leaves both flags false.

## Checked statement

For a finite public stream, `first`, `shape`, and `prefix` prove that the returned prefix ends at the first trigger or terminal, and that further input preserves a decision already reached. Neither lengths beyond the current prefix nor future bytes are arguments to the rule. `Watch` implements this specification, including its empty-prefix test, for an executable implementation of the same predicate. `Matches` is a checked rule that counts a selected public transfer and optionally matches its first byte.

For equal-mass complete laws with W tickets per arm, consider any stopped test. On each arm its accepting mass is exactly that of the full test which performs the same extraction and stop, then applies the stopped test. Thus either oriented complete-test bound C carries through with its original denominator. The two fair-bit guessing numerators are at most W+C on 2W tickets. Zero mass yields a count identity. Probability statements require a positive denominator. The one-test theorem `selected_test` needs the original bound only for that lifted test. `seeded` transfers a bound covering all tests of the joint seed and complete observation.

When the public rule seed is independently sampled from a common finite law of mass M, `independent` constructs the joint seed/trace law and proves the count bound MC on MW tickets per arm. If the seed affects the experiment or correlates with it, the joint-law premise must cover that revealed seed. A two-ticket fixture has identical trace marginals and identical seed marginals in both arms, yet the seed-selected rule fires twice on one arm and never on the other.

`application` uses the measured transcript type comprising the public prelude and the original joint application history. `trials` constructs these histories by executing each sampled trial with `joint_environment::run`, its original environment, host, state and coins. An emitter can produce multiple public fragment items per prelude event or round. An application round emitter sees the public prelude, past host history, and the current host-visible signal and public result. `host_prefix` proves equal host prefixes yield equal streams through that round regardless of private delivery records. Concrete use requires the emitter to return the actual ordered observable bytes, flags and boundaries, including any genuine disclosure through an environment signal. These theorems transfer a supplied full-law security bound. An efficient-test interpretation must allow the cost of the composed extractor, rule and test within that full-law bound.

An active host may also change the continuation. `active` requires each arm’s positive-weight tickets to couple its baseline and altered run with the same seed, next-item presence, and entire next public item at every baseline prefix still waiting for input. `realized` then proves their stopped outputs agree exactly. This permits arbitrary changes after a reached stop. A host changing a write’s destination before the stop can violate the premise. The theorem supplies no coupling between arbitrary different scheduling policies.

## Recorded relay replay

The checker reads the frozen interleaved honest native relay schedules through `native_relay_stopping.py`, compiles an ordinary Rust scanner against the verified monitor, and compares every returned field and byte. Each recorded read is one complete relay frame. Each recorded write is one completed relay sendall group. The scanner tests its flags before requesting the next item, including initially. Malformed lines after an immediate stop, after the fourth token, or after a synthetic explicit terminal are left undecoded. Buffered I/O may prefetch raw bytes. The fixture makes no claim about kernel socket reads or scan timing.

| Public rule | max/honest | cortex-a53/honest | max/model-answer |
| --- | ---: | ---: | ---: |
| Stop on the empty prefix | 0 | 0 | 0 |
| First completed relay read | 1 | 1 | 1 |
| Second first-phase write to framed/service | 4 | 4 | 4 |
| First response write to framed/client starting with 1a | 122 | 122 | exhausted at 168 |
| First response write to framed/client starting with 24 | exhausted at 156 | exhausted at 156 | 130 |

The fourth token carries the fragment `307bb1`. The two honest CPU schedules have identical complete public streams. The model-answer case uses a different fixture input. These three archives contain no terminal marker. Separate synthetic streams exercise partial reads, explicit termination, simultaneous terminal and rule triggers, and a changed route before the stopping decision. The archived equality is an observation about these recorded schedules and supplies no deployment-level distribution or adversarial bound.

Run `python proof/ideal-attestation/check_stopped_public_observer.py` with the repository’s pinned Verus toolchain and rustc on PATH. The receipt records the strict proof, semantic rejection controls, exact archive inputs and native vector outputs.
