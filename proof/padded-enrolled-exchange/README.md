# Enrollment through publication and receipt

`Exchange::enroll` takes a matched approved client and issued responder, the private body, context and attempt. The internal return registry appends a seat and assigns its socket. The exchange passes that exact address to the private submission constructor and stores the resulting submission together with the issued responder. A failed submission leaves an empty, reserved seat. A successful one permits a read-only borrow of the fixed public request frame using its complete address. [Exchange](exchange.rs) · [Private submission](../padded-private-submission/README.md)

`publish` looks up the pending order by socket and compares its context and attempt before taking anything. It consumes the stored pair, invokes the handler on the protected original body, and installs the result in its own return registry. The resulting private record is the encoded result of that handler call. A caller can select a live address but cannot supply another server, original, request wire, waiting client, registry or install address at this step. A stale or mismatched selector leaves the order, handler and supplied wire unchanged. A genuine publication attempt consumes its request even when the receiver or response seal refuses. The logical private-return queue changes only when publication succeeds. [Issued receiver](../padded-private-request/README.md) · [Return registry](../padded-return-registry/README.md)

The polling method executes the original addressed private poll. A successful poll emits the exact private reply in the protected experiment. A missing entry leaves the registry and caller I/O untouched. A failed receipt on a live entry consumes the physical one-shot capability, causes no private release and leaves the logical queue unchanged. A later poll cannot retry that spent capability. Enrollment, publication and polling preserve pending receipts at other sockets. Publication preserves every other outstanding request. The caller obtains a fresh enrollment when the next session begins. [Addressed receipt semantics](../v3-receipt-completion/README.md)

The constructor takes as premises an existing matching Noise session and transcript, the stock request and response caps, and the approved client capability. The proof begins at this boundary. A copied address identifies a seat within the particular exchange instance chosen by the caller. Authenticating the external owner’s right to issue a poll, linking these addresses to operating-system socket identities, and modeling network delay or corrupted traffic are separate obligations. This API reads back its captured request frame for in-process publication.

## Replay

The proof checker stages the existing private-submission and return-registry modules, forwards their table-length facts through three ghost postconditions, and strictly recompiles the result. Controls try to accept the wrong attempt, substitute socket zero at submission and poll socket zero regardless of the supplied selector. [Formal replay](check.py) · [Formal evidence](evidence.json)

The native replay uses four separate locally signed handshakes. It submits three distinct valid prompts plus one invalid envelope, checks a mixed selector, publishes in socket order 1, 2, 0 and polls in order 2, 0, 1. It checks the 35-byte failed receipt, the two complete receipts and their distinct genuine private replies, plus each replay refusal. [Native fixture](peer.rs) · [Native evidence](native-evidence.json)

```sh
python3 -B proof/padded-enrolled-exchange/check.py "$EXPORTS"
python3 -B proof/padded-enrolled-exchange/native.py
```
