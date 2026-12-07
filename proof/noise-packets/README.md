# Public Noise packets and authenticated receipts

The computational game exposes the framed outputs consumed by the application's
[public transcript reconstruction](../../tee/boundary/src/transcript.rs).
CryptoVerif 2.13 proves left/right message secrecy, both directions of
injective transport authentication, and injective receipt origin. The Verus
boundary proof interprets the public functions as concrete byte encoders and
connects them to the request, service and handshake code.

The [adaptive receipt hybrid](RECEIPT-HYBRID.md) uses the two released client packet fields to bound a source observer by a public channel distinguisher, first write-cut discrepancies and the measured deviations from each channel distribution.

The [public query driver](QUERY-BUDGETS.md) bounds the ten game inputs under explicit context, attempt and command budgets and specializes the shared-bit probability expression.

## Replay

From the repository root, run `python3 proof/noise-packets/check.py` after the
pinned CryptoVerif and Verus toolchains are installed. Setup uses
`python3 proof/noise/bootstrap.py` and `scripts/bootstrap.sh`.
The check writes the generated game, proof transformations and verifier log
under `target/noise-packets/positive/`. Its final `check-receipt.json` preserves
the four probability expressions, all running-time aliases, tool versions,
artifact and input hashes and semantic-control results.

## Computational result

The generator rebuilds the independent-key, public-prologue game from the
[pinned NK profile](../noise/README.md) and checks it against the tracked
source before adding the observations. The experiment retains its original
channels and tuple fields. An active adversary chooses candidate messages,
network inputs and public prologues for up to `n_C` independent static-key
contexts with bounded sessions and oracle calls. The model excludes compromise.
Application sends use counter zero and select between equal-length candidate
plaintexts according to a common secret bit.

| Observation | Public wire value |
| --- | --- |
| Initiator and responder handshake sends | `packet_frame(packet_join(G_to_bitstring(ephemeral), encrypted_empty_payload))` |
| Initiator and responder application sends | `packet_frame(ciphertext_data_send)` |
| Initiator authenticated application receive | `packet_frame(receipt_digest(ciphertext_data_rcvd))` |

The last output makes successful decryption observable. For each receipt event
the rewritten game proves both a distinct matching responder send under the
original full context and equality of the observed bytes to the specified
function of its received ciphertext. That context includes the responder
static key, prologue, both ephemeral keys, handshake payloads and ciphertexts,
transport keys, counter, application ciphertext and plaintext. The game calls
the three added public functions as deterministic algorithms. No collision or
injectivity axiom is added for them. Receipt origin concerns the ciphertext of
that event. Identifying the source ciphertext from a digest alone would
additionally require a collision assumption.

The exact bounds are symbolic in the pinned NK assumptions, oracle counts,
lengths and running times. With the receipt output changed to plaintext,
CryptoVerif still proves the three correspondences and leaves bit secrecy
unproved. With the receipt computed from the empty string, the same proof
strategy still proves both transport correspondences and leaves receipt
origin and bit secrecy unproved. The latter outcome gives no independent
claim of a confidentiality attack.

## Verified byte interpretation

The [Verus proofs](../../tee/boundary/src/packet_game.rs) establish these
results for arbitrary contents, packet sequences and valid write cuts.

| Application path | Byte result |
| --- | --- |
| Either successful NK handshake write | Big-endian 4-byte length followed by the 32-byte encoded public key and 16-byte AEAD tag derived from nonce zero, empty plaintext and the mixed transcript. Total 52 bytes. |
| Actual client request construction and seal | Plaintext is `01 \| id[8] \| body`. The frame is exactly the one-shot ciphertext under the channel's sending key, nonce zero and empty AD, with its length prefix. Total `29 + body.len()` bytes. |
| Actual service open, handler invocation and seal | Plaintext is `02 \| accepted_id[8] \| status \| selected_body`. The proof identifies the authenticated request, the handler call, and the code and bytes selected by its completion. The wire frame is `30 + selected_body.len()` bytes. Error bodies are empty. |
| Receipt for an accepted response | The concrete channel open relation uses the receiving key, nonce zero and empty AD. A framed digest of the received ciphertext is 36 bytes. The [client effects contract](../../tee/boundary/src/effects.rs) ties each attempted receipt to this authenticated ciphertext and a validated response. |

For canonical requests and valid responses, equality of CryptoVerif's
length-preserving all-zero strings holds exactly when the two bodies have
the same length. Either candidate response under a common expected ID passes
the record check, including error statuses with empty bodies. The concatenated
interpreted frame bytes, truncated at any admitted byte cut, equal the public
report's observed bytes, including cuts within the four-byte prefix. Challenge
and attestation-offer frames enter this last statement as supplied public
bytes. The four Verus controls reverse the handshake components, change the
receipt input, serialize an extra counter, and erase left/right input lengths.

## Remaining application obligations

The byte proof takes CryptoVerif's serialized group elements, model AEAD bytes
and public digest under the stated interpretations. A distributional refinement
of actual X25519 encodings, raw key sampling, malicious input acceptance and
fixed SHA-256/HKDF still has to establish those interpretations. The computational
game exposes a receipt after authenticated decryption. A source attempt further
depends on current request ID, status, lengths, buffers and I/O, which may
suppress a receipt or expose a partial write. The byte proofs cover valid
candidate envelopes and arbitrary supplied cuts. A joint proof must derive the
distribution of these choices, attestation/approval bytes, handler completion,
and other observable effects across sessions from authorized leakage. The
application advantage, native primitive refinement, platform and release
obligations remain tracked in the [application proof ledger](../../assurance/APPLICATION-PROOF.md).

The replicated game also admits an executable length-only sender for selected honest request and response traffic. The game publishes the supplied context frames, both handshake directions, encrypted traffic and the authenticated ciphertext receipt under one shared left/right bit. [Length-only traffic generation](LENGTH-DUMMY-GAME.md)
