# Padded records as Noise packet-game submissions

The experimental sender constructs two actual encoded plaintexts for the initiator or responder traffic send. The left operand encodes the supplied admitted request or response. The right operand encodes a direction-specific empty record with a fixed zero ID and, on the response side, a success status. The sender constructs the right operand from the public direction and negotiated body limit before inspecting the private record. Both operands satisfy the padded codec's canonical-format predicate.

The proof imports the packet game's original `packet_game::zero` and `zero_lengths` from its qualified compiler export. It proves that the encoded operands have identical zero strings. The two total dummy functions are defined even outside the padded profile and satisfy the game's equations for **all** input strings. Within the padded profile, each returns precisely the actual encoded dummy when given only the zero string of the encoded original. On the game's private-send branch this realizes the alternate operand. On its public passthrough branch both candidates are the original.

The checker regenerates the previously proved CryptoVerif packet experiment, authenticates its hash against the original receipt, and checks both direction-specific submissions, the counter and length guard, the one-use test, the arm selection, and both dummy equations. It imports a pinned boundary export and verifies the actual experimental codec together with the new adapter. Two mutations substitute the private operand for its alternate and construct a request dummy in the response direction.

The caller must still reach an eligible authenticated channel with a fresh direction-specific counter zero, and must map traffic operations, private opens, receipts, stops and resource bounds to the same experiment. The empty dummy is a valid application record envelope. An inference parser can reject its empty request body, and a client retaining a different request ID can reject its response. Any endpoint behavior following a dummy open therefore needs its own simulation or private-delivery argument. The traffic theorem retains its existing primitive assumptions and computational bounds. The old Snow fixture's unpadded dummy is a different concrete interpretation. Deployment additionally requires version negotiation and the larger padded ciphertext ceilings.

Replay inside the pinned verifier environment with the qualified lower application exports.

```sh
python3 -B proof/padded-packet-submission/check.py /graph/applications/exports
```
