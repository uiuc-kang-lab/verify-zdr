# Attributing a completed handshake to a responder

V2 gives the relay to the adversary. The client may receive bytes from another connection, from a prior run, or directly from the adversary. The completed handshake records give a way to check which retained responders are consistent with what the client actually accepted. This criterion uses the client's policy-checked offer, challenge, two Noise flights, responder key and attestation binding. The client and service constructors tie these fields to their local socket histories. [V2 experiment](../../assurance/security-experiment-v2.md) · [Socket constructors](../padded-socket-enrollment/socket.rs)

The verified procedure scans the available completed service peers at a given cut. It returns missing if none agrees on every field, the ordinal if exactly one agrees, or two distinct matching ordinals as soon as it finds a second. It compares the full records and borrows the peers without modifying them. It examines at most the number of retained peers, and the captured offer is bounded by 16,560 bytes. This procedure is available for comparing the experiments. Access to protected peer objects would require a separate justification in simulator code. [Implementation and proof](attribution.rs)

If the actual issuing epoch is represented and its full record agrees, a unique result picks that epoch. Any distinct matching ordinal carries the same responder public key, offer and flights. Conversely, two distinct clients matching a single service record must have the same challenge and flights. These statements hold for an adaptively selected roster and compare only records completed by the observation cut. A missing result leaves the source unresolved. A unique result establishes origin only with the stated provenance premise.

Given the actual provisioning map from completed service entries to their successful key draws, ambiguity requires either two entries using one draw or distinct draws returning the same public key. Thus on runs with an injective provisioning map, the probability of this ambiguity is at most the probability of a key repeat in the original run, retaining failures and stops in the denominator. In the special case of at most q fresh draws taken from an independent uniform clamped tape, this is at most choose(q,2) × (N+c+1)/N², with N=2²⁵¹ and c=27742317777372353535851937790883648493. This estimate concerns ambiguity among completed records. Missing origins, forged approvals, the native draw law, and other sources of real/ideal differences retain their own obligations. [Fixed-base counting theorem](../public-key-sampling/README.md) · [Conditional repeat accounting](../entropy-key-hazards/README.md)

## Origin when the service's final write reports failure

For an established padded client and a returning measured-source startup, the proof takes two byte-order premises. The client's handshake reads must be a prefix of what that service wrote, and the service's handshake reads must be a prefix of what that client wrote, measured from the starts of the respective handshakes. Under those premises the service must have issued the offer for the client's nonce and generated both matching flight records. The entire second frame must have reached the service's outgoing ledger. The service may still report failure when its flush returns. When the client and service interpret SHA-256 identically, the checked client approval and the service issuance also select the same responder key, attestation binding, and deployment fields. [Returned startup and origin theorem](issuance.rs)

The checker records an erased observation immediately before the offer write and another before the second-flight write in the extracted service code. A refusal before the first write leaves the outgoing ledger unchanged. An offer without a generated reply can account for at most a prefix of its own frame. The four-byte length headers force the client's first complete frame to agree with the offer boundary. The extra 52 bytes the client read therefore require a generated reply, even when the service returns no ready handle. This argument infers the matching peer record from the two stream prefixes without requiring a successfully completed service entry. The returned-startup theorem covers ordinary returns.

The adversary can route the two directions differently or supply other bytes. The prefix premises must be established for the selected streams or the run must be handled by the authentication and routing comparison. The erased observations give the proof no authority to query an issuer or reveal its private state to the simulator.

## Client establishment during an outstanding operation

The checker extracts the source frame reader and writer from the boundary crate. Before each header or body read it verifies that the current output still satisfies the issuance condition for any incoming prefix. Before each header write, body write and flush it checks that the condition holds for every prefix of that call's actual operand. These obligations apply at a suspended call when that call only extends its own ordered ledger by such a prefix. They do not assume the suspended operation eventually returns. [Checked call sites and pending-cut proof](pending.rs)

With the same two stream-prefix premises, a client that has established during the service's second write determines the full 48-byte payload. The service can be waiting for that full payload write to return, or can have advanced to the frame flush. During the header write or with even one payload byte missing, the two completed client reads cannot fit. Applying the ordered kernel count theorem also determines the remaining count of an outstanding syscall. If the client has read the complete handshake by that cut, kernel acceptance equals bytes already reported by the service plus the entire outstanding demand. Any subsequent ordinary sender return in this count model must report that demand. This argument requires the returned client bytes, the selected descriptor, the worker's current operand and the count history to refer to the same ordered stream. [Kernel model](../padded-transfer-frontier/frontier.rs)

For the retained ARM64 service, the second-flight call passes 48 as both the payload length and limit. Its linked writer loops over four header bytes and 48 payload bytes. After the final successful send and status conversion, the code returns success directly. There is no separate blocking flush in this binary. A source-level flush wait therefore applies to adapters that can block there. [ARM64 replay](arm64-writer.json) · [Instruction checker](arm64_writer.py)

The loopback fixture ran three locally signed Noise handshakes with a gate inside the service adapter. With 47 reply payload bytes followed by closure the client refused the handshake. With 48 bytes the client established before the gate let the service write return failure. The same ordering occurred at the fixture's flush gate. The gate uses a channel acknowledgment from the client thread to order the observations. These runs exercise the source adapter and do not estimate a scheduling probability. [Fixture](blocked_peer.rs) · [Results](blocked-peer.json)

Across six retained ARM64 development relay journals, all four public handshake frames had complete send and receive counts at the relay. Each journal's four frames and responder public key uniquely identified it within those six, including the three runs later interrupted during response delivery. The journal contains the relay's view of both legs. Independent endpoint histories would be needed to establish the provenance premise from deployed endpoints. [Journal results](journals.json)

Run the formal checker with the same qualified exports as the socket constructor and replay the development journals locally.

```sh
source scripts/env.sh
python3 -B proof/padded-socket-attribution/check.py "$exports" > /tmp/attribution.json
cmp /tmp/attribution.json proof/padded-socket-attribution/evidence.json
python3 -B proof/padded-socket-attribution/replay.py > /tmp/attribution-journals.json
cmp /tmp/attribution-journals.json proof/padded-socket-attribution/journals.json
python3 -B proof/padded-socket-attribution/blocked_peer.py > /tmp/blocked-peer.json
cmp /tmp/blocked-peer.json proof/padded-socket-attribution/blocked-peer.json
python3 -B proof/padded-socket-attribution/arm64_writer.py "$service" "$(dirname "$ZDR_VERUS")/z3" > /tmp/arm64-writer.json
cmp /tmp/arm64-writer.json proof/padded-socket-attribution/arm64-writer.json
```
