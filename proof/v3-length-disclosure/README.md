# One response-length disclosure from the protected handler

The V3 prepare operation consumes an authenticated request and calls the existing private coordinator on the original request ID, input, checkpoint and cancellation callback. If evaluation produces a record, prepare returns a public count and a single-use capability holding both that private result and the original peer's response gate. The count includes the ten record-overhead bytes. A failed evaluation returns neither. Prepare takes no output stream.

A later submit consumes the capability. A mismatched count or recipient writes zero bytes. Success uses the original peer to seal and send the dummy record and preserves the exact held result together with its send witness. Releasing the true record still requires the original client's addressed receipt-flush witness. Dropping the capability models a stop after disclosure without any response submission.

The original private coordinator uses a pair in the order (attempt, context). Its private factory brand scopes the channel. The application scheduler must additionally bind this recipient to the active socket, preserve outstanding requests across other activations and model the cost of preparing, sending and stopping. The [archived length target](../../assurance/security-experiment-v3-length-archived.md) specifies the full address and privacy concession.

The checker reconstructs the [original coordinator](../causal-ideal-submission/README.md) from its Git revision, checks its staged source hashes and imports the hash-qualified model and verifies the extended producer, boundary and joint experiment with the repository's pinned toolchain. Three mutations change the disclosed length to the request length, substitute a fixed recipient, or submit a mismatched count.

```sh
source scripts/env.sh
python3 -B proof/v3-length-disclosure/check.py /qualified/applications/exports > /tmp/v3-disclosure.json
cmp /tmp/v3-disclosure.json proof/v3-length-disclosure/evidence.json
```
