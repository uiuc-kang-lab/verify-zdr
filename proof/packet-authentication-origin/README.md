# What an authenticated packet identifies

On a faithful projection of the selected CryptoVerif game onto the addressed application scheduler, `whole_source` identifies a real send row with the same directional key pair, both handshake flights, counter zero, full ciphertext and selected plaintext as the accepted receive. It allows the send to occur later in the recorded run. `public_source` proves an earlier send from the stronger condition that the corresponding counts hold at every prefix. `authenticated_lookup` returns the scheduler’s original public origin verdict. `receipt_source` obtains the event occurrence from an actual `Out::Receipt`, with its digest and wire framing checked. [Scheduler bridge](scheduler.rs) · [Shared event theorem](events.rs)

## The event data and its scope

The checker regenerates the frozen shared-bit length-dummy game and runs CryptoVerif 2.13. Both receive queries and the receipt query are injective. All repeat the same 13 fields: static public key, prologue, initiator ephemeral key, first plaintext and encrypted handshake payload, responder ephemeral key, second plaintext and encrypted handshake payload, responder receive and send keys, counter, ciphertext and selected plaintext. The receipt query also requires the observed bytes to equal the framed digest of that ciphertext. The script checks the actual event statements, their guarded decryption or encryption calls, and the adjacent public outputs. [Event and query replay](game.py)

In both arms every successful send uses nonce zero and empty application associated data. When the hidden bit selects original traffic, or the call specifies `use_original`, the sent plaintext is the caller’s record. Otherwise it is the request or response dummy for that record’s length. The bridge imports the existing concrete dummy encoders and four-byte frame format. A match in the dummy arm identifies the selected record. Additional application evidence identifies an original private request or handler result. [Length-dummy game](../noise-packets/LENGTH-DUMMY-GAME.md)

The game's responder enters the application suffix only after successful first-flight processing and an honest-session test on the cofactor-cleared initiator ephemeral key in the same replication context. The alternative public leak branch has no application receive event. A responder-side `Out::Silent` can represent a successful or failed backend receive. Its successful game occurrence is a separate premise. A successful initiator receive and its subsequent receipt are different game events in one scheduler activation.

The full event tuple omits the numeric context, initiator attempt, responder-party indices, challenge and encoded offer. Relating a prologue to the application’s approved offer remains a separate setup obligation. When a source and receive are attributed to different scheduler contexts, the bridge exposes their common static public key and prologue. Excluding such a route requires an injective registration or independent collision accounting on the represented contexts. When they share a context and the source is earlier, a client response has precisely that `Unique` responder-send row. A service request can have multiple public candidates from distinct attempts. The matching CV event still identifies an actual candidate and the selector may return `Ambiguous`.

## Counting and chronology

`packet_events::counts` is the whole-run multiplicity condition for one query. For receipts it checks the extra wire argument at every antecedent. `whole` constructs a send by its rank among sends of the same full tuple. Its ordinal equals the antecedent’s receive rank. For a single activation, `at_completed_row` needs the query counts only at its complete public return, including the paired client receive and receipt when present. Using a cost for this cutoff requires its corresponding stopped challenger law. `causal` proves that when every prefix satisfies the query, that same rank construction gives an earlier injective assignment. Injectivity applies separately to each query. A client receive and its receipt can both be matched to one responder send. [Checked counting examples](examples.rs)

The two directional whole-run expression hashes are compared to the frozen authentication-cost receipt. A cost for one complete execution applies to that query in its justified game law. Bounds for a collection of explicitly stopped prefix games require coverage and costs for those stopped adversaries, or another simultaneous-prefix argument. The ordered theorem here is pathwise. [Directional cost calculation](../packet-authentication-cost/README.md)

## The interface to an execution

`PacketTrace` retains the actual ordered occurrences of the five application event sites and their corresponding addressed calls. Within this interface, a send uses the actual `In` and `Out` values, each public send and each returned receipt has its required event(s), and the public context fields agree with the indicated registry entry. The model values for each CryptoVerif type require a representation that preserves and reflects equality. The row map preserves chronological order, assigns distinct sending activations to distinct rows and allows the adjacent receive/receipt sites on one row. The predictor receives only the original scheduler public inputs; all event values and the matching witness are ghost data.

Proving that a particular native or deployed run realizes this same CV execution, including its selected private opening, group/key encodings, context registration, public output and probability law, remains an external condition. The shared `packet_events` module is strictly checked byte-for-byte in the scheduler build and the owned endpoint build. The ordinary fixture uses the repository’s deterministic public recorder. It interleaves two contexts, then checks that an equal publication in the other context and a later equal local publication leave the earlier `Missing` answer unchanged. The other context’s local return is `Unique`. [Public fixture](fixture.rs)

## Replay

With the pinned Verus release, Rust toolchain and local CryptoVerif 2.13 installation, run from the repository root. The two builds use one Verus worker at a time.

```sh
. scripts/env.sh
python proof/packet-authentication-origin/check.py --check
```
