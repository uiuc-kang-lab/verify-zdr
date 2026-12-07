# Origin of an accepted Noise NK handshake under active delivery

CryptoVerif proves an injective correspondence in the replicated length-dummy packet game. When the initiator accepts the second handshake flight, an earlier responder preparation in the same game context agrees on the static public key, prologue, both ephemeral public keys, both handshake payloads and their encrypted representations, and both directional traffic keys. Distinct initiator acceptance events have distinct matching responder preparation occurrences. The conclusion applies before any application send, receive, or receipt. The adversary supplies the first and second flights on the ordinary input ports. [Game generation and checker](check.py) · [Computed probability bound and time definitions](evidence.json)

The checker regenerates the parent game, checks its SHA-256 and inserts two internal events and the correspondence query. The initiator event follows successful second-flight processing, before the public ready signal. The responder event follows successful preparation, on the branch that retains the keys, immediately before publishing its second flight. The other branch can leak its keys as in the parent game. The four original queries and the new query are all proved. Swapping the two keys in the responder event makes the verifier leave the new query and the secrecy query unproved in that control. This reports the behavior of the proof script on the changed model. [Parent game and interface](../noise-packets/LENGTH-DUMMY-GAME.md)

The computational allowance is for the correspondence over the replicated run under the game's primitive assumptions and budgets. The receipt retains its symbolic expression and all referenced time definitions. A numerical deployment allowance requires actual operation budgets and primitive bounds as well as a reduction reproducing the release's experiment. The query includes the context replication index. That context generated one static key pair and received one public prologue, challenge and offer. Associating its index with a physical enclave epoch requires evidence for provisioning and execution. The event carries no TCP socket identifier. A matching preparation may still be pending at the socket write.

## Stateful V2 issuer

CryptoVerif also proves injective agreement in the stateful V2 issued-key game. Every modeled initiator acceptance has both a distinct matching responder preparation and a distinct successful issuance. The issuance agrees on the predecessor and successor cursors, challenge, complete generated offer, static public key and binding. The preparation agrees on the epoch, handshake fields and traffic keys. Removing the added declarations, event calls and event-only parameters recovers the pinned parent game byte for byte. The four original queries also pass. The receipt records the correspondence bound and its 49 referenced time definitions. [Stateful checker](issued.py) · [Stateful proof receipt](issued-evidence.json)

The modeled initiator inherits the challenge and offer from the context constructor as event arguments. The corresponding native claim requires proving which bytes the client observed under adversarial delivery and how the native execution maps to this constructor. The matching full offer in the model alone cannot establish that a deployed client read that offer from its socket.

## Padded endpoint interpretation

The Verus bridge represents the empty-payload profile with a 32-byte ephemeral encoding followed by a 16-byte encrypted payload in each flight. It projects the established client's keys in send/receive order and the prepared responder's keys in receive/send order. The extracted worker snapshots the actual ready capability in erased state before attempting its second write. The snapshot survives a later write failure in the proof. It grants no permission to export a traffic key. [Source projections and agreement](bridge.rs) · [Worker snapshot](../padded-socket-attribution/issuance.rs)

Given a faithful association of these source occurrences with the good correspondence, the two channels agree on the session, flights and keys even when the relay supplies its own bytes. The service's offer contains evidence issued for the client's binding. Under common SHA-256 semantics, either the client's nonce and approved deployment equal the service inputs, or the source values exhibit two distinct binding preimages or two distinct deployment preimages with equal digests. These are concrete pairs for the reached calls to the hash. With the deployment matched, the approved and issued offer headers agree through byte 171, including the request and response limits. The full offers agree exactly when their evidence suffixes agree. Two different evidence documents for the same binding do not determine that the relay copied the whole service offer to the client.

Applying the result to V2 requires an occurrence-preserving interpretation of native point encodings, honest-session classification, key generation, private and public inputs, and the relevant primitive operations. It also requires a reduction with the deployed budgets and the distribution of stops, failures and observations. The game event is an internal proof observation. The simulator still needs to implement its application behavior using its allowed interface.

Run in the pinned CryptoVerif and Verus environment. The first command needs Python 3.11 or later. The second uses the qualified boundary exports for the padded endpoints.

```sh
source scripts/env.sh
python3 -B proof/padded-handshake-origin/check.py > /tmp/handshake-origin.json
cmp /tmp/handshake-origin.json proof/padded-handshake-origin/evidence.json
python3 -B proof/padded-handshake-origin/issued.py > /tmp/issued-origin.json
cmp /tmp/issued-origin.json proof/padded-handshake-origin/issued-evidence.json
python3 -B proof/padded-socket-attribution/check.py "$exports" > /tmp/socket-attribution.json
cmp /tmp/socket-attribution.json proof/padded-socket-attribution/evidence.json
```
