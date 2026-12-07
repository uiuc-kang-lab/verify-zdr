# First V2 profile and admitted dialogues

V2 can qualify one compiled provider, prove one workspace invariant and schedule one response attempt across all admitted outcomes. This reduces the number of cases in the application proof. It gives no estimate of elapsed proof time.

## Profile selection

Run the trusted launcher on native Linux x86_64. Supply the operator's independently trusted public key and the approved policy with its adjacent detached OpenSSL SHA-256 signature. Keep the trusted launcher, verifier, runtime and key on the client host. Approval of this policy for this profile authorizes the measured service and its compiled provider. The launcher selects the exact static client, checks the existing policy byte for byte by digest, seals snapshots of both, and executes that client with that policy. A mismatch ends the attempt before opening a relay connection. The session protocol authenticates the server before reading stdin. [Launcher](../../tee/release/run_padded_v2.py) · [Policy and PCRs](../padded-x86-nitro/native-client-session/policy.json)

| Selected artifact | SHA-256 |
| --- | --- |
| Padded native x86 client | `108970bd587d6717ce0c644cac67d2ee27af09578134f9c184596e8b69e0cca5` |
| Measured x86 Nitro service | `4bd12f5712c4e2857bd7dfc411b02ede9f4590b30155b9d11734f1a70f550d5f` |
| Client policy | `65b02e2fa311490b41abb3e931f6b88a3454d1811166a981450e6c617fc27012` |
| Development EIF | `c3eeb6cad175989c9f6a1907ba2f9792aaebd1fa4d8900c6fb4e9cd877588a52` |

The compiled Noise suite uses X25519, ChaChaPoly and SHA-256. The default Snow resolver supplies these implementations. The server obtains randomness through NSM. Neither peer negotiates a provider with the private request. CPU dispatch within the linked provider remains platform dependent. Native proofs that use the AVX2 path require evidence for that path on the relevant machine. The archived development policy and native sessions establish the candidate identity. Production approval requires the operator's signature and trusted key. [Provider handoff](../padded-x86-nitro/provider-handoff-evidence.json) · [CPU dispatch evidence](../padded-x86-nitro/noise-cpu-features-evidence.json) · [Native sessions](../padded-x86-nitro/native-client-session-evidence.json)

```sh
python3 tee/release/run_padded_v2.py CLIENT POLICY.json OPERATOR_PUBLIC_KEY RELAY:PORT 2 < prompt
python3 -B tee/release/test_run_padded_v2.py
```

The loopback regression uses a temporary test signer. It executes the retained binary through its public challenge, closes the connection and checks that the input descriptor stayed at offset zero. It also checks refusal for a bad signature, a correctly signed different policy and a substituted client.

## Fixed storage and one response attempt

The worker allocates the inference workspace after accepting the socket and before the handshake. After the handshake it allocates record buffers from the authenticated caps and before reading the request. Admission precedes the private inference parser. [Worker](../../tee/nitro/src/bin/service.rs) · [Record allocations](../padded-arm64/service.in) · [Admission](../padded-handler/handler.rs)

| Stage | Public storage per dialogue |
| --- | --- |
| Request opening and parsing | At request cap 16,392, incoming, opening scratch and record have respectively cap + 33, +13 and +9 bytes. The parser borrows the authenticated request. |
| Formatting and tokenization | 32,768 template bytes, 131,072 normalized bytes, 131,072 scratch words and 2,048 prompt token slots |
| Model steps | 117,440,512 four-byte cache words, 151,936 logits, 256 generated token slots and fixed decoder working arrays |
| Rendering and sealing | Render into the body of the 61,450-byte response buffer. The padded sealing operand is 61,454 bytes. The complete framed ciphertext is 61,474 bytes. |
| Cleanup | The producer returns with the same shape, clean text buffers and decoder position zero. A malformed inference request leaves the initially clean scratch untouched. The padded service clears request and response storage at the protocol cuts in its contract. |

The allocation fixture compiles the Nitro allocator body with its actual configuration constants, linked planners and locked zeroize library. It checks all seven allocations and every initial element. The specialized Verus contracts check the production producer bodies, from the early parser exits through bounded generation, rendering and cleanup. These bounds leave token counts, memory accesses, exception paths and elapsed time to their respective proofs. [Allocator](../../tee/nitro/src/inference.rs) · [Producer verifier](workspace.py) · [Allocator fixture](allocation.rs) · [Decoder reset](../../src/decoder.rs)

An ordinary return produces one encrypted status byte. Values 0, 1, 2 and 3 denote success, private rejection, cancellation and failure. The outer address, phase and padded width are common. On the real service path every admitted handler return reaches the same call to respond. On the ideal path an enrolled one-shot endpoint consumes its ticket at the addressed phase, including when publication fails. The real protected record still enters the existing receipt and delivery rules. A stopped or partial write retains its observable prefix. Stalling before an ordinary return still requires the original scheduling and timing analysis. [Real service path](../padded-server-read/service.rs) · [Checked specialization](response.rs)

To replay with the qualified dependencies, source `scripts/env.sh` in the proof environment. Use the boundary and roster export directories from the online publication proof, and the producer dependency exports and native zeroize rlib from the selected build.

```sh
python3 -B proof/padded-admitted-dialogue/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
python3 -B proof/padded-admitted-dialogue/workspace.py PRODUCER_DEPENDENCY_EXPORTS ZEROIZE_RLIB
python3 -B proof/padded-x86-nitro/native_chacha.py MEASURED_SERVICE NATIVE_CLIENT
```

## Response timing on the native profile

An observer on the trusted client host samples its monotonic clock after forwarding the last request byte to the upstream relay and again after its first positive read of the response header. The checked observer accepts when both returns have occurred on the selected socket and the difference between those samples is at most the public deadline. Stopping before the positive read yields a negative vote. Interleaving a return from another socket or observing EOF cannot create a positive vote. This elapsed time includes network, scheduling and sampling delays as well as service computation. [Observer and deadline theorem](deadline.rs)

The two qualified native sessions returned at **1,849,044,255 ns** and **1,863,017,699 ns** respectively. The replay checks the archived byte and clock commitments, derives the phase from the forwarding sequence, and executes the compiled observer at each of the 46 returned-call prefixes. At the shorter of the two times the observer accepts one of the two sessions. If these two rows are given equal weight, any model assigning one deterministic observed duration to both has an absolute acceptance gap of one half at that deadline. A common send phase can still have a distribution of observed durations. Both samples used the same public test prompt and token budget. The deployment distribution and the corresponding ideal timing law remain open. [Native replay](replay_deadline.py) · [Recorded samples](deadline-evidence.json)

The two times also give fixed deadlines for checking a proposed ideal timing
law. If both real tails carry qualified mass and the ideal concentrates in
a band of width at most 13,973,443 ns, one of the two deadlines can witness
a gap. The lower bound retains the entire ideal mass outside that band.
[Timing concentration and the x86 thresholds](../padded-v2-timing-concentration/README.md)

For a host that chooses a deadline from its permitted history, partition the weighted real and ideal populations by that complete public view at the decision cut. Assume both populations are fixed for the threshold tests being compared. For example, the deadline can score a trace without changing when the trace would produce a positive read. Each view requires only the candidates at zero and at the returned times in its two arms. The exact largest signed acceptance gap is achieved by maximizing in each view independently and adding the contributions with the global population denominators. The same check maximizes the opposite signed gap. This avoids enumerating combinations of deadlines across views. Views specific to one arm and runs censored before their first positive read keep their weights. Deployment use requires the complete permitted views, the law for the reached traces, and a separate analysis if deadline choices alter those traces. [Weighted deadline theorem](deadline.rs)

After sourcing `scripts/env.sh`, run `python3 -B proof/padded-admitted-dialogue/replay_deadline.py`. The replay checks the timing theorem, both native traces and a mutation that would normalize each view by its local masses. When `ZDR_VERUS` points to a wrapper, use `ZDR_VERUS_TOOLS` for the actual Verus library directory. [Replay receipt](deadline-evidence.json)

### First-positive deadline tests with interval observations

The exact-time theorem gives a conservative bound even when a row only
locates its first positive read in a closed integer interval. Use the same
fixed weighted traces and public decision views as above. A finite interval
means that a positive read is certain to occur somewhere in the interval.
A row certainly stopped before any positive read votes zero for every deadline.
A row that might never return may instead use an earliest possible time and
an infinite latest time. Keep every row in its arm's original denominator.

For arm `a`, view `v` and deadline `t`, define `P_a(v,t)` as the weight of
rows in that view whose earliest possible positive read is at or before `t`,
divided by the total weight of the entire arm. Define `D_a(v,t)` the same
way using the latest guaranteed time. A certainly stopped row contributes
to neither numerator. For any assignment of actual read times consistent
with the observations, its acceptance contribution lies between `D_a`
and `P_a`. This follows row by row from the inclusive threshold test.

For each view take the candidate set `C_v` consisting of zero and all
finite interval endpoints in that view across both arms. For any host
choosing a deadline from its permitted view, the absolute acceptance gap is
bounded by the larger of

```text
sum_v max_{t in C_v} (P_real(v,t)  - D_ideal(v,t))
sum_v max_{t in C_v} (P_ideal(v,t) - D_real(v,t))
```

To prove the first inequality, upper-bound the real contribution by its
possible weight and lower-bound the ideal contribution by its definite
weight at the host's chosen deadline. Sum over views. Between consecutive
endpoints both weights are constant, so a candidate attains the maximum.
Exchanging the arms gives the opposite inequality. If the host can stop
instead of choosing a deadline at that view, include a zero contribution
among its choices. The bound is sharp when deadlines may be chosen freely
per view and endpoint assignments are independently attainable. In the
maximizing direction choose every positive read as early as possible in
one arm and as late as possible (or absent when allowed) in the other.
Additional cross-row constraints can only reduce the feasible maximum.

This is a mathematical corollary for a threshold test on fixed traces.
If issuing the read at another time changes the trace, the application
comparison uses the original action-conditioned reply laws.
[Checked exact-time theorem](deadline.rs) · [Action-conditioned deadline proof](../padded-v2-deadline-interval-support/README.md)

The [interval calculator](interval_bounds.py) also supplies a guaranteed
lower bound on the best deadline test. In each signed direction, use
definite weight for the accepting arm and possible weight for the other
arm. Maximize these lower bounds over deadlines independently per view,
sum across views, and take the maximum of the two signs and zero. The
selected rule then witnesses that gap for every compatible assignment
of read times. On exact observations the lower and upper bounds coincide.

Run `python3 interval_bounds.py population.json` from this directory.
Supply `real` and `ideal` arrays of rows with a common public-view label
`view`, original integer `weight`, and inclusive integer times
`earliest` and `latest` on the same elapsed clock. Use two null times
for a certain stop and a null latest time for an unbounded or absent
return. Add `--allow-stop` when immediate stopping is lawful at every
view. The output concerns this deadline-test family on the supplied
populations. For a positive guaranteed lower bound, the calculator also
returns the signed orientation and a single witnessing deadline per view.
A null decision means stop. A positive lower bound can rule out a proposed deployment
target when the two populations and their intervals are qualified.
[Machine-checked lower and upper bounds](../padded-v2-first-positive-interval-bound/README.md) ·
[Signed stopped-route elapsed observations](../padded-native-first-positive-elapsed/README.md)
