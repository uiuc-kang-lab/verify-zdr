# What a simulator needs to produce a fresh Nitro offer

The security experiment fixes the trusted client policy and root certificates.
Anyone running the public client can check the offer for their own fresh
challenge and observe one bit, whether the client approved it. This happens
before submitting private model input. A simulator that supplies the offer
bytes has to reproduce the distribution of that bit. A matching model, a
signed release manifest and the public AWS certificate chain identify a
deployment. Producing a fresh accepted attestation also requires an issuance
path for the exact challenge and responder key. [Experiment v1](../../assurance/security-experiment.md)

## Checked lower bound

[The executable test](setup.rs) calls the production `client::approve` with the
public policy, 32-byte challenge, offered bytes and the Nitro verifier/Noise
initiator adapter. A successful call retains, in proof state, the leaf,
original COSE signing input, signature, challenge binding and issuance
archive for that same offer. The tester sees only the approval bit. Checks of
the configured root, wall clock and initiator use the same contracts as the
client. A bounded environment can run this test with its own client and must
budget the verification, hashing and initiator operations.

Let `p_R` be the probability that this test succeeds on a chosen real schedule.
Let `p_I` be its probability in the ideal world. Fix an archive of `m` issuer
epochs before the challenge is drawn, and let `p_max` bound the largest point
probability of the challenge, conditional on that archive. Let `delta` be the
ideal probability of the union of these concrete exceptional events:

- The verified leaf is outside the monitored family.
- A matching recorded signature lacks the required measured epoch provisioning.
- The existing binding monitor returns a winning signature-origin or unequal-input
  hash-collision query from the actual accepted bytes.

The proof establishes

```text
p_I ≤ m × p_max + delta
|p_R − p_I| ≥ p_R − m × p_max − delta
```

For an independently uniform 32-byte challenge, `p_max = 2^-256`. The argument
permits duplicate archive entries and arbitrary dependence among the other
sampled fields. The two experiments can have different finite integer
weights and different denominators. Conditional laws must correspond to the
actual challenge source and to epochs available before the draw. If the ideal
setup has no matching issuance or exceptional events, the ideal test always
rejects and the advantage is exactly `p_R`. No numerical assumption about the
real deployment’s acceptance probability enters the proof. The monitor’s
CryptoVerif bound applies to its game branch under its existing event and
primitive correspondence hypotheses. [Signing and binding game](../binding-monitor/README.md)

This is a necessary condition for the v1 target under a specified setup
interpretation. The public real schedule can stop, and a real request can
fail. The result does not posit a live successful attestation or establish
the full real/ideal application theorem.

### When the simulator selects an archive from earlier observations

The simulator may start this test with a different archive after each public
history. Let `m_h` be the size it has selected before the test challenge is
drawn, and let `p_max(h)` bound the conditional point probability of that
challenge. The [history theorem](histories.rs) proves

```text
p_I ≤ E_h[m_h × p_max(h)] + delta
|p_R − p_I| ≥ p_R − E_h[m_h] / 2^256 − delta    (conditionally uniform challenge)
```

The finite law assigns joint weights to complete outcomes and groups them by
prior history. Concatenating the groups reconstructs the entire experiment.
Each archive size contributes according to the mass of its group. The
exception probability uses the same accepted signature and provisioning
events as the fixed-archive proof. The real and ideal totals may differ.

Freshness must hold conditional on the history used to pick the archive.
For example, a random public bit and a later challenge equal to that bit both
have uniform marginals. An archive containing the earlier bit predicts the
later one with probability one. Instantiating the theorem for Nitro requires
evidence about the actual challenge source and the time of archive selection.
The bound covers one offer test after an arbitrary prior history.
[`check_histories.py`](check_histories.py) replays the fixed-history source
proof and the additional history checks. [Verification record](histories-evidence.json)

## Deployment and theorem choices

1. **Model a shared measured-issuance service.** Specify a public request to a
   genuinely approved epoch on its current challenge, selected responder public
   key and deployment binding. Only the prescribed measured code can obtain
   the corresponding document. Include the issue budget, failures, timestamps,
   certificate chain and public schedule. The protocol simulation must also
   account for access to the matching responder handshake behavior while its
   private key remains confined. This is the natural production candidate if
   those operations exist on the measured system. A checked candidate runs the
   service's public handshake prefix on a one-use protected capability.
   [Measured handshake interface and its remaining assumptions](MEASURED-PRELUDE.md)
2. **Condition the channel theorem on an already authenticated session.**
   Supply a matching authorized offer and its session context as explicit
   premises. This gives a narrower application-channel theorem with a separate
   attestation realization obligation.
3. **Use a separately pinned laboratory root.** This permits controlled
   issuance in both worlds and tests composition on that trust domain. Moving
   that theorem to the production root requires its own issuance evidence.

The existing v1 interface remains as written. Selecting a production setup
requires an explicit decision about what the platform provides to the ideal
world. A historical signed document, published PCR values, or a test signing
key does not settle it.

## Replay

```sh
python3 proof/ideal-attestation/check.py --verus "$VERUS" --cryptoverif "$CRYPTOVERIF"
```

The checker rebuilds the strict boundary crate and this article, exercises
the semantic controls and replays the existing joint signing game and its
three negative controls. With `--nitro-lib-tests "$NITRO_TEST_BINARY"` it
also runs the repository's historical AWS chain/signature check and two
local signed-fixture controls. The historical fixture uses its capture time.
These offline tests do not measure a current enclave. [Qualification receipt](evidence.json)

A scoped corrupt-client interface now binds a statically enrolled owner and one-use attempt to a genuine client send, the measured responder, a concrete permitted response and the network bytes delivered. [Statically owned submissions](OWNED-SUBMISSION.md)

The [protected continuation bound](CONTINUATION.md) joins the candidate measured prelude to a randomized suffix and the shared-bit Noise packet game under explicit global marginal premises.
