# A returned Snow decrypt and its later native verdict

The two-client monitor observes the Snow decrypt return at marker 8. The native caller reports whether opening succeeded at marker 11 or 12, after the intervening adapter instructions. This adapter makes those two cuts independently observable. One addressed packet worker can finish the actual decrypt, buffer its result for the correct slot, then deliver an unclassified return. Only the subsequently observed matching branch consumes that slot's result and reports its verdict. [Checked adapter](verdict.rs) · [Native monitor](../client-access-monitor/README.md)

| Client 0 continuation | Native prefix | Client 0 decrypt returns | Client 0 verdict | Client 1 verdict |
| --- | ---: | ---: | --- | --- |
| Waiting for one byte | 36 | 0 | Pending input | Accepted |
| Complete authenticated frame | 42 | 1 | Awaiting caller branch | Accepted |
| Complete frame with the recorded rejected tag | 42 | 1 | Awaiting caller branch | Accepted |
| Authenticated caller branch | 43 | 1 | Accepted | Accepted |
| Rejected caller branch | 43 | 1 | Rejected | Accepted |
| EOF during the response body | 37 | 0 | No opening verdict | Accepted |

Three separate processes use the original stateful Snow game, the ordinary seven-port worker and the frozen checker's two post-handshake client lanes. All three flush the same 36-message report before any process receives a last byte or EOF. The two complete-frame processes both flush the same 42-message report before receiving a branch instruction. The checker withholds the final branch independently of the service decision. It first attempts the other branch and checks the held frontier before supplying the observed branch. It compares the exact addressed opening operands, genuine Snow results and receipt digests to the earlier full two-peer packet replay. The independently acquired ARM64 public words and continuations match on both emulated CPUs. [Live witness](live.py) · [Original ARM64 measurements](../blocked-client-continuations/README.md) · [Earlier peer-to-peer Snow replay](../blocked-client-packet-replay/README.md)

## What qualifies a rejected opening

The per-slot reference is fixed on enrollment. The read-only operand accessor succeeds for a complete ordinary client response frame and returns exactly the retained bytes following its four-byte frame header. The adapter compares those bytes against the reference before issuing the selected worker operation. It requires the same length and encrypted body. On this domain the final 16 bytes determine equality of the two packets. [Frame accessor](read_frame.rs) · [Original framed lane](read_lane.rs)

The numerical theorem assumes that the reference is a first response genuinely sealed under the enrolled response key with empty associated data and nonce zero. It reuses the pinned RFC 8439 definitions to prove that the incoming ciphertext opens to the reference plaintext when the tags agree, and that opening returns no plaintext when the tags differ. This proof quantifies over keys, plaintexts and both operands. A changed encrypted body needs a separately justified authenticator for that body. The fixed experiment derives the two public test sessions' keys from the archived Noise NK inputs, calculates the authentic responses, checks the published frame hashes and independently decrypts the recorded success and rejection operands. [RFC 8439 model](../duplex-traffic-keys/traffic.rs) · [Fixture reconstruction](live.py)

After the real dispatch, the adapter checks that the selected receive port acquired a charge and that the original addressed invocation returned. A positive result requires the actual receipt and the receipt-decision lane. A negative result requires the actual silent return and the closed lane. Both require the same ready operand recorded by that invocation. The retained proof carries the original handle, client session, complete worker row, input, output and reference. Its classification must agree with the numerical comparison. A stopped worker, unfinished frame or absent charge cannot supply a verdict through this route. [Worker contract extensions](stage_verdict.py) · [Positive queued predecessor](../queued-native-access/README.md)

Interpreting a silent return as an authentication failure in another execution also requires the same active transport, first receive, valid buffer bounds and an authoritative reference under its receiving key. A missing session or previously spent receive can produce silence in the ordinary Snow wrapper. In the fixture the two original handshakes complete, each session receives its first response at counter zero, and the checker compares the exact plaintext or failed open reported by Snow with a separate numerical tag check. An ordinary decrypt that completes with a silent return has still consumed its game charge. Pre-open EOF consumes neither a receive charge nor a retained result.

## Causality and remaining premises

The service method accepts the enrolled slot, worker and an issued handle. Its inputs omit the future native branch. Between service and the observed branch the executable public phase exposes only whether a result is buffered or awaiting classification. Public steps belonging to the other slot preserve this slot's evidence. A valid special event with no matching result holds the frontier, and an incompatible branch leaves both observer and queue unchanged. For the split board interface, a retained worker row must stay on the same board. The prefix preservation lemma carries this requirement across subsequent appends. [Proof and public dispatch](verdict.rs)

The fixture initializes both packet-game handshakes before its native-word replay. It checks all cipher and branch prefixes while using the supplied instruction and input order. The native handshake timing and the timing of other internal worker calls remain separate. A deployed use requires ordered, correctly attributed native observations, provenance of operand releases and reference keys, a causal timing and resource law, and a coupling to the cryptographic experiment. The argument assigns no probability to these three continuations. [Verification receipt](evidence.json)

The full checker needs the repository's pinned Verus, Rust and offline Cargo registry, plus the preceding public fixture's Python dependencies. Cargo can build in an executable RAM-backed `TMPDIR`. A sparse checkout can pass `--source-root` for the complete parent sources.

```sh
source scripts/env.sh
python3 -B proof/queued-authentication-verdict/check.py --check
```
