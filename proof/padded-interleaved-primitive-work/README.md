# Cryptographic work in the interleaved tester’s other workers

For a fixed challenge address, let M be the number of other workers and F the scheduler fuel. In one original two-send test, the operand-selection run and the final observer replay together perform at most **min(4M, 2F) local traffic seals**. Each other worker contributes at most two request seals and two response seals across the two runs. A challenged handshake that stops before traffic runs just one observer scan, with at most min(2M, F) local seals. These bounds include empty rosters of other workers and zero fuel. [Scan and phase accounting](scans.rs) · [Original tester](../padded-interleaved-roster/tester.rs)

The meter follows the scheduler’s actual decisions. A correctly addressed, phase-permitted submission with a present operand uses its channel’s selected arm and directional key. The charged query has nonce zero, empty associated data, and precisely that operand’s bytes. Absent operands can advance the phase but incur zero primitive work. Intercepted challenge submits, denied submits, launches, local turns, and halting incur zero local traffic seals. The instrumented scan returns the same cut as the original. The initial operand scan and the continuation through the request frame are both rerun for the final vote. Thus, for any of the imported primitive metrics, if A, B and C are the respective charges before the request cut, after the request, and after the response, selection plus replay costs exactly **2A + 2B + C**. Each charge uses the reached trace. [Instrumented evaluator, exact cut, and prices](scans.rs) · [Source send and phase transitions](../padded-interleaved-roster/machine.rs)

For a scheduler submitting valid padded sends, one locally simulated traffic seal contributes at most one ChaCha block-zero evaluation, 961 data blocks, 61,454 XOR bytes, 3,842 Poly1305 blocks, 61,454 authenticated bytes, and 61,470 returned ciphertext bytes, according to the existing packet primitive metric. Its exact charge uses the actual operand length. The theorem bounds each metric by its per-seal ceiling times the reached seal count. Arbitrary drivers can still use the exact accounting and the call-count bounds. [Padded metric bound](scans.rs) · [Original primitive-work article](../packet-exposed-tester-work/README.md)

The other channels can be initialized once before both runs. The checked evaluator builds the same channels as the weighted hybrid for the supplied rows and arm. It memoizes both public names and reuses the first flight’s associated-data hash and tag. Each row incurs the following counts for the stage it reaches. [Enrollment evaluator and roster induction](setup.rs) · [Original roster builder](../padded-interleaved-roster/hybrid.rs)

| Last stage reached | Public group evaluations | DH | Point encoding | HMAC calls | Standalone SHA calls | Empty handshake seals |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Offer rejected | 2 | 0 | 0 | 0 | 0 | 0 |
| First flight rejected | 2 | 1 | 1 | 3 | 3 | 1 |
| Second flight rejected | 3 | 2 | 2 | 6 | 5 | 2 |
| Channel opened | 3 | 2 | 2 | 9 | 5 | 2 |

The SHA column excludes hash calls internal to HMAC. The first extraction calls the population’s supplied HMAC function. Assigning it a physical SHA-256 cost requires that implementation binding. The remaining mixes call the existing Noise HMAC model. The setup evaluator gives one explicit strategy for the pure channel specification. The counts apply to each row constructed, even when the scheduler never launches it. A tester retaining its outside channels pays that setup once. An evaluator that reconstructs them for multiple invocations must sum the corresponding build costs. Supplying already-enrolled channels fixes the cost boundary at their receipt. [Handshake source](../padded-delayed-request/delayed.rs) · [HMAC and split law](../padded-split-law/split_law.rs)

This resource calculation covers local handshake and traffic cryptography for the other workers. Scheduler callbacks, population sampling, advice construction or loading, host work, and the selected worker’s challenge accesses require their own accounting. Translating operation counts to adversary time and advantage requires the operator’s resource and primitive-security inputs.

Run the checker from the checkout in the pinned native Rust and Verus environment, with `ZDR_VERUS` pointing to the verifier or its launcher and `ZDR_VERUS_TOOLS` to the qualified verifier directory when using a launcher.

```sh
python3 -B proof/padded-interleaved-primitive-work/check.py > /tmp/interleaved-primitive-work.json
```

It freshly verifies the boundary, base and roster, compiles the joined proof under `--no-cheating`, checks the pinned inputs, and challenges the accounting by dropping a replay suffix, dropping a present send, charging an intercepted send, and suppressing the second handshake-seal charge. [Checker](check.py) · [Verification receipt](evidence.json)

## Applying the meter to the dynamic registration tester

For every state of the original dynamic driver, a present request operand comes from the stock request preparer and a present response operand comes from the admitted protected result. Both satisfy the packet tester’s validity predicate. Scanning the chosen worker’s actions preserves that property for the first intercepted send and for the second send after **any** first-frame reply. This discharges the adaptive two-send legality premise for the actual observer, including contexts that halt at a rejected offer or handshake. It also applies the original count and byte/block meter to the actual driver on both completed and stopped handshakes. [Driver, tester and resource proof](dynamic.rs)

For one complete-retry ticket, assume the roster and participant tape lengths agree, each selected exponent population is represented and nonempty, the supplied HMAC is the modeled HMAC, and each second DH output used by the caller has a 32-byte encoding. The theorem then equates the existing ticket qualification with its remaining numerical primitive-price condition. This condition charges the actual tester induced on each supported prefix, with the original suffix from the hybrid. The packet-game fee includes first-extraction and expansion tests for both operands and the conditional subsequent key-schedule and traffic tests. A deployer still needs security bounds for those tests, with the cost of its actual algorithms and environment. The local traffic counts and handshake setup counts describe only the operations included in their meters. Separate costs for corpus sampling, callbacks and test evaluation can affect the applicable primitive advantages. [Complete ticket qualification](../padded-dynamic-retry/complete.rs) · [Single-worker fee](../padded-two-starts/two.rs) · [First extraction and conditional traffic](../padded-odh-traffic/README.md)

The separate checker compiles the original resource meter and complete dynamic-dispatch population together. It tests changes to intercepted-operand admission, local seal costs, second-DH encoding and the remaining numerical condition. [Checker](check_dynamic.py) · [Strict receipt](dynamic-evidence.json)

```sh
python3 -B proof/padded-interleaved-primitive-work/check_dynamic.py > /tmp/dynamic-tester-work.json
```

## Final application bound on positive-weight setups

The named outer theorem accepts the numerical primitive ceilings directly. For each positive-weight live setup it checks the handshake and retry-law assumptions, address and roster widths, and the numerical price on the participant coin sequences with positive weight. Zero-weight alternatives impose no price. The proof identifies this support condition with the dynamic ticket qualification and calls the complete dispatch application theorem. The common denominator is constructed from the original setup law whenever its positive-weight atoms have positive conditional tape counts. [Outer theorem](outer.rs) · [Existing denominator construction](../padded-online-ideal-publication/setup.rs)

The conclusion preserves the real numerator, total tape population, original censored weight and the stopped rich ideal vote. Its upper bound still includes the actual first public-dispatch disagreements and exhausted-tape vote disagreements. To reproduce it, run the strict checker below. The checker compares every staged predecessor module against the existing dynamic-meter receipt before adding the outer theorem. [Checker](check_outer.py) · [Verification receipt](outer-evidence.json)

```sh
python3 -B proof/padded-interleaved-primitive-work/check_outer.py > /tmp/dynamic-outer-application.json
```

## Numerical envelope for the outer fee

For each positive-weight live setup, let `W` bound the number of worker caps and `B` bound each cap. Let `F` bound the weighted number of successful roster rows whose first public emission decision differs, and `E` bound the number of complete exhausted tapes on which the two stopped votes differ. The same bounds must hold on every supported participant coin sequence for that setup. Their units differ because each successful roster row has `k` complete-tape copies. With roster mass `M`, participant-coin mass `A` and primitive denominator `d`, the setup contributes at most

`A × (k × M × W × B + d × (k × F + E))`.

The outer theorem multiplies this charge by the original setup multiplicity. It charges each stopped setup at most `d` before multiplying. All setup weights and censored stops remain in the experiment. Together with the preceding application theorem, this bounds the absolute probability difference after dividing by `d` times the total weighted tape mass, provided that mass is positive. [Fee theorem and fallback](envelope.rs) · [Application theorem](outer.rs)

The unconditional choice is `F=M` and `E=V-kM`, where `V` is the complete retry volume. These quantities use the roster, context weights, participant coin masses, and finite draw widths and retry limits. They can be calculated without evaluating an individual tape, callback or rich vote. With both full counts the residual alone reaches the probability ceiling of one. A nontrivial advantage bound needs savings on the residual as well as adequate primitive bounds. Smaller supplied counts need independent evidence for the actual public policy and stopped votes. Replacing the sum of worker caps with `WB` charges unused headroom. Using full counts can charge agreeing histories, and the stopped-setup ceiling can charge an agreeing uncensored stop. The original conditional tape denominator is `AV` for a live setup and one for a stopped setup. [Retry multiplicities](../padded-rank-joint-law/law.rs) · [Participant integration](../padded-dynamic-retry/complete.rs)

```sh
python3 -B proof/padded-interleaved-primitive-work/check_envelope.py > /tmp/outer-fee-envelope.json
```

The checker rebuilds the predecessor graph and tests omission of first decisions, failed-tape disagreements, and stopped-setup charges. [Checker](check_envelope.py) · [Strict receipt](envelope-evidence.json)

### Saving the successful-row charge before enrollment

A setup can certify its entire successful-row mass with one bounded execution using empty epoch and participant-coin sequences. On this run the two hosts must choose the same action at each reached environment signal. The check permits arbitrary public steps and a public pre-session designation. It succeeds if the environment, permit tape, launch quota or fuel stops the run before an opening, or if the opening itself is the last fuelled action. An opening with later actions leaves the full residual in place. Private inputs and observations from earlier public steps are processed by the original environment and application. [Certificate and proof](early.rs)

For a certified live setup, every successful roster row has zero first-decision charge for every participant coin sequence. Setting `F=0` removes `A × d × k × M` from the full fallback fee before outer scaling. This saving is positive when those factors and the setup weight are positive. Uncertified setups retain `F=M`; all setups retain the full exhausted-tape bound. The deployed failure continuation can expose a different vote even when successful runs stop early. A deployment must supply the mass of qualifying setups from its actual law. [Envelope](envelope.rs) · [Verification receipt](early-evidence.json)

```sh
python3 -B proof/padded-interleaved-primitive-work/check_early.py > /tmp/early-dispatch-saving.json
```
