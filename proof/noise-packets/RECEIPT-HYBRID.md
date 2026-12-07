# Adaptive receipt tests on public Noise channels

A Boolean test of the monitored client’s application writes reduces to a specific test of two public Noise outputs. It reads the ciphertext from `c_N_init_send` and the already framed receipt from `c_client_receipt`. The test also uses the authorized auxiliary input, the scheduler and a common policy for attempted phases and write cuts. Neither its type nor its implementation takes a plaintext, secret bit, transport key, signed report, or unauthenticated receive buffer. [Wire test and finite hybrid](../../tee/boundary/src/receipt_channel_hybrid.rs) · [Released fields in the Noise game](prepare_packets.py)

The public driver labels each completed invocation with its lane. From the finite labeled trace, the test selects the first request and first receipt on that lane. Each poll uses the announcement at the lane's first poll, its own history, the bytes previously consumed, and the requested limit. The byte reconstruction produces the fixed four-byte receipt header directly. It reads a digest slice from the released receipt only when the poll reaches payload bytes. The common cut policy can inspect the authorized input, the announcement history, the lane and all of that lane's released fields in both worlds. This test postprocesses a completed trace. Running it as a computational distinguisher requires an efficient public driver, policy, scheduler and observer, with their running time included in the game bound.

## Application bound

For each monitored source draw, the proof runs the actual adaptive source scheduler. On the first poll of each reached lane it records the attempted request ciphertext and, when applicable, the full attempted receipt frame as interpreted by the packet game. The latter is the checked client report's frame of the public digest. The source report still accounts for an I/O write stopping at any prefix. A later poll retrieves the same monitored attempt even when other lanes were polled between them. The proof derives both wire fields and shows the only remaining first discrepancy on this constructed trace is a difference in the policy's phase or byte cut. At most two full field records are needed per poll. [Reached trace and application theorem](../../tee/boundary/src/receipt_channel_trace.rs)

Take two source populations, and independently take the two distributions of a public packet driver's recorded outputs in the left and right Noise games. In the finite statement each population has the same total integer weight `W`. Individual rows, support, row order and probabilities can differ. For positive `W`, the theorem divides through to give

```text
|Pr[test on source 0] - Pr[test on source 1]|
  ≤ public channel distinguishing bound
    + Pr[first cut mismatch in source 0] + Pr[first cut mismatch in source 1]
    + TV(source 0 public trace, channel 0 public trace)
    + TV(source 1 public trace, channel 1 public trace)
```

The marginal distances compare the **joint auxiliary input and complete finite sequence of labeled public fields** on each side. They are calculated from the two independently weighted populations, charging the positive excess of each distinct atom once after adding the weights of duplicate rows. The theorem neither pairs individual draws across secret-bit worlds nor assumes their packet distributions coincide. Zero-weight rows carry no report-validity obligation. The more general `three_hybrids` theorem permits the two source totals to differ and measures request or receipt discrepancies on an arbitrary supplied trace, in addition to cuts. [Weighted marginal calculation](../../tee/boundary/src/receipt_public_law.rs)

The channel term uses the same `public_test` on both channel laws. If its true counts are `p` and `q`, the test and its complement give fair-bit guessing counts `W-p+q` and `W-q+p` on total weight `2W`. Bounds of `W+epsilon` on both give `|p-q|/W ≤ epsilon/W`. Equivalently, if a bit-secrecy result is stated as guessing success at most `1/2 + delta`, its distinguishing contribution is at most `2*delta`. The checker retains CryptoVerif's actual symbolic bit-secrecy expression and every time alias alongside its three injective correspondence queries. Its original session bounds, eligible contexts, equal-length message restriction and primitive hypotheses continue to apply. [Noise game and assumptions](README.md)

The source trace records full attempted fields, including a frame that a partial write may expose only in part. The source proof does not establish the distribution of an external packet driver’s trace, the public scheduling metadata, the handler’s completion or the approved policy's cuts. The displayed cut probabilities and marginal distances quantify these open obligations. Attestation ownership, physical leakage and deployment refinement have their own premises. [Monitored source and signing events](../attested-receipt/README.md)

## Bound for one computational observer

`application_test_bound` uses the actual test chosen by the application observer. For each secret bit `b`, let `S_b` be its acceptance probability on the original monitored source and `P_b` its acceptance probability on the labeled packet trace constructed from exactly those reached reports. Let `G_b` be its acceptance probability on the game driver's public outputs conditional on bit `b`. All four finite populations (two sources and two driver arms) have common weight `W > 0`. The proof permits different atoms and multiplicities in each. [Source theorem, driver and examples](../../tee/boundary/src/receipt_channel_trace.rs)

```text
|S_0 - S_1| ≤ cut0 + cut1 + |P_0 - G_0| + B_CV + |P_1 - G_1|
```

Here `cutb` is the probability of the first policy mismatch on the reached source path in arm `b`. Independently bounding the two cuts quantifies how often the actual phase and accepted write prefix differ from the public prediction. Each sampling gap compares only one acceptance probability. A computational implementation-to-game reduction for this particular public test suffices to bound that gap. In the checked example, two equally weighted ciphertext values occur on the polled lane in both populations, and the second lane uses different bytes in each population. The one-poll observer accepts one of two draws in each population. The full-trace total variation is one. An observer that polls the second lane can distinguish them.

The test reads the raw ciphertext from the second field of the initiator-send triple, applies the source's framing, and directly consumes the already-framed receipt output. The recording driver supplies a lane label for each selected output and supplies the authorized public auxiliary input. To specialize the finite theorem to the game, the two input tables must describe the complete views of a single admissible driver conditional on each fair bit. The driver must produce a guess on each draw, including terminated or partial sessions, without selecting only successful runs. Its auxiliary inputs and randomness must be obtainable in the game. The driver, polled byte limits, cut policy, scheduler and observer must have an efficient implementation within the declared resource envelope. Both orientations use identical code up to the final Boolean complement. The public projection takes one pass through the recorded outputs. Each replay poll can scan those outputs and the bounded history. Verus permits arbitrary specification functions and does not establish these execution costs or the deployed sampler.

CryptoVerif defines bit secrecy as the probability of a correct guess minus that of a wrong guess. For the total driver with arm pass counts `p,q`, these event counts are `W-p+q` and `W-q+p` out of `2W`. Their signed probability difference is `(q-p)/W`. Complementing the guess reverses the sign. Evaluating the reported bound under a common envelope for both drivers therefore charges the exact packet query's `B_CV` once. The integer theorem admits `epsilon = floor(W * B_CV)`. The checker inserts the freshly proved `bit_secrecy` expression verbatim in the normalized application bound and retains every referenced time alias. The two source populations must also represent the deployed executions, including failures. If an external refinement instead bounds each deployed observer's acceptance difference from its supplied source population by `eta_b`, probability's triangle inequality adds `eta_0 + eta_1` to the displayed bound. Concrete primitive estimates, deployed sampling gaps, cut mismatch probabilities and the driver's resource assignment remain inputs. [CryptoVerif semantics, §2.7.2, Definition 8](https://arxiv.org/pdf/2310.14658#page=63) · [Packet query and resource assumptions](README.md)

A strictly verified executable specialization implements two adaptive receipt-byte probes. Its application theorem bounds the sampling gaps by the frequencies of concrete queried-field discrepancies, and the receipt-header subclass has zero game advantage under paired public lengths and cuts. [Executable observer](EXECUTABLE-OBSERVER.md)

## Replay

From a checkout with the pinned CryptoVerif and Verus tools, run

```sh
python3 proof/noise-packets/check_receipt_hybrid.py
```

The two phases can also run separately with `--phase packet` and `--phase boundary`. Their receipts are written to `target/receipt-channel-hybrid/packet.json` and `boundary.json`. The packet phase reruns the four computational queries and validates the public wire expressions, fair bit and secret selection. The boundary phase checks the complete crate with `--no-cheating` and requires targeted semantic failures for an incorrect digest offset, a suppressed first discrepancy, an invalid bit guess, cross-lane delivery a receipt emitted for an ordinary request, omission of a sampling gap, an equality claim for the disjoint fixture and confusion between raw and framed ciphertext.
