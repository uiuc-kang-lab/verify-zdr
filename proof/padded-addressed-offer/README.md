# A reached issue reply and the padded client's offer read

The proof starts at a specified row of the V2 relay log. It checks the context call, prior cursor argument and 32-byte challenge. For a Ready answer the raw reply carries the matching context cursor, a framed echo of that challenge and the canonical frame of a valid offer. A silent or refused issue has no offer frame. The issuer’s context cursor identifies the game replica. The caller must bind that replica to the client socket being scheduled. [Reached relay history](../shared-responder-v2/issued_public.rs) · [Addressed source theorem](addressed.rs)

After the client has sent its challenge, the source adapter calls the original bounded frame reader on its next socket read. On a Ready row it compares that socket’s actual read-history extension with the bytes selected by the stopped game’s public rule. If the bytes agree, a strict prefix yields an I/O error before approval. A complete frame yields exactly the offer passed to the padded client’s original approval routine, under the same nonce, expected policy and sampled public key identified in that offer. The condition on the socket includes the contents and order of bytes as well as their count. A partial read leaves the consumed payload prefix in the caller’s buffer. [Original client checks](../padded-offer-stop/README.md) · [Stopped policy](../padded-stopped-handshake-game/stopped.rs)

| Selected reply and returning read | Offer observation | First Noise write |
| --- | --- | --- |
| Silent or refused issue | Absent | The game's offer gate is closed |
| Ready, with zero bytes consumed | Present empty prefix | The client read fails before approval |
| Ready, with a nonempty strict prefix consumed | Present prefix | The client read fails before approval |
| Ready, with complete frame consumed | Present complete frame | The client can attempt the write only if local approval succeeds |

For a complete offer, the game's decision agrees with the source when its approval predicate reproduces this invocation's outcome. Readiness alone does not certify the padded profile, attestation, local policy or success of Noise initialization. An absent reply concerns the selected issue operation. The source-side conclusion for any returning read requires the stated socket supply. A pending socket, unrelated queued bytes, routing across sessions and the distribution of verifier outcomes need separate evidence. [First-write boundary](../padded-offer-stop/README.md)

The checker authenticates the V2 compiler exports and imports the verified relay history. It stages the original padded client, the public stopping rule and the offer projection from the stopped game, making only the unused application-result type generic. Run `python3 -B proof/padded-addressed-offer/check.py EXPORTS` in the pinned verifier environment. [Checker](check.py) · [Verification receipt](evidence.json)
