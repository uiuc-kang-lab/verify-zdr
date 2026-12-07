# Where a rejected offer stops the padded client

The candidate’s Nitro entry point constructs the nonce and verifier, then calls the checked client connection routine on the selected stream. The client first attempts to write the 36-byte framed nonce. It reads the offer and passes precisely the returned payload, expected policy and same nonce to approval. Only a returned approval capability can supply the 48-byte first Noise message to the next framed write. The checker verifies the source with erased branch labels and the candidate’s padded configuration encoder. [Candidate build](../padded-arm64/README.md) · [Nitro adapter](../../tee/nitro/src/protocol.rs) · [Connection source](../../tee/boundary/src/effects.rs) · [Approval source](../../tee/boundary/src/client.rs)

| Reached point | Bytes read from the offer | Client writes since entry |
| --- | --- | --- |
| Challenge write or flush fails | None | A prefix of the framed nonce, possibly all 36 bytes |
| Offer frame read fails | Fewer than four header bytes, a rejected four-byte header, or a valid header and incomplete payload | Exactly the framed nonce |
| Complete offer refused | Exactly the framed payload passed to approval | Exactly the framed nonce |
| First Noise write attempted | The complete framed offer supplying the approval capability | The framed nonce and a prefix of the 52-byte first flight, possibly zero or all 52 bytes |

The first-write case identifies the authenticated claims, nonce binding, expected deployment, offered key and cap-dependent configuration digest for the exact bytes read. A malformed encoding, invalid cap, wrong configuration digest or deployment mismatch excludes this case. Evidence verification, local policy, initiator construction or Noise initiation can also return failure. A public prefix ending at the challenge can result from an authorized first write that exposed zero bytes. A caller observing only bytes cannot in general tell these outcomes apart. [Checked postconditions](ensures.in) · [Public eligibility conditions](contract.in)

To apply the single-session stopped game, its framed-offer approval decision must agree with this concrete invocation in the relevant initial state, including verifier and handshake primitive outcomes. A complete frame on its own supplies no such probability law. The source I/O contracts describe a returning call. A live socket awaiting further bytes and elapsed time require a scheduling model. [Stopped game](../padded-stopped-handshake-game/README.md)

Run `python3 -B proof/padded-offer-stop/check.py EXPORTS` with the pinned verifier environment. The semantic controls change the challenge used for approval, mark a refusal as a first write, and approve a different slice of the offer. [Checker](check.py) · [Verification receipt](evidence.json)
