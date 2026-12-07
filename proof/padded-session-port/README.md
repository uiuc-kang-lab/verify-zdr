# Serving application fragments from one retained Noise session

After the second Noise flight, the responder can serve tagged request and response reads from the same enrolled lane. The lane starts by calling the original session handoff. Its request, pending client, responder, socket ordinal and negotiated capacities all come from that handoff. Each read uses the existing public port’s buffer operation and returns its tagged reply. The executable dispatcher receives a socket, phase, offset and budget. [Lane](lane.rs) · [Original session handoff](../padded-simulator-session/README.md)

An exact fill still leaves a buffer open. A later positive-budget read can return an empty fragment and mark its end. Once the request has ended, the first correctly addressed response read at offset zero may consume the retained request, authenticate it, prepare the response and return the first response fragment in the same activation. A wrong socket, wrong phase, stale offset or zero budget leaves a live lane intact when the command is ineligible. If a correctly triggered provider operation fails, the request has been consumed and the returned disposition is pending. A completed response allows one receipt attempt with the pending client. The receipt proof retains the distinction between a complete write and a prefix.

For a supported request slot, the selected initiator key, stock request selection and seal correspondence suffice to identify each returned request fragment. This first-direction result requires no future response. The response correspondence also uses the selected responder key and the roster policy’s decision on the exact request ciphertext. For an aligned lane, the checked read loop preserves that association through an arbitrary list of commands. Every reply decoded as a fragment agrees with the roster slot at the requested phase, offset and budget. A pending reply certifies no returned fragment. [Numerical slot and repeated-read correspondence](row.rs)

The check compiles the existing port and session in one crate. It adds a postcondition to the unchanged body of `port::app` and verifies that body again to expose its cursor and socket guarantees to the lane. It also checks the rejected changes to response activation offset, phase routing and initiator key binding. Run `python3 -B proof/padded-session-port/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS` in the qualified environment. [Checker](check.py) · [Verification receipt](evidence.json)

The result concerns the endpoint-owned lane and its actual buffers. Deployment still has to route a registered socket to that lane, relate the selected handshake and primitive laws to its worker row, and account for pending operations and timing. The private delivery queue and separately scheduled service confirmation retain their own correspondence obligations.

The roster exports contain build paths. To reproduce the recorded export identities on the pinned x86-64 Linux toolchain, run the following with an empty or absent roster directory. The boundary directory must contain the qualified V2 issued-port exports. The roster checker verifies the primitive base, roster, V2 joint game and their composition before emitting the export hashes. [Roster qualification](roster-qualification.json)

```sh
source scripts/env.sh
boundary="$PWD/target/v2-owned-application/late-private-checker/qualification/exports"
python3 -B proof/padded-roster-v2/check.py "$boundary" --work /tmp/v2-replay/roster > /tmp/v2-roster.json
cmp /tmp/v2-roster.json proof/padded-session-port/roster-qualification.json
python3 -B proof/padded-session-port/check.py "$boundary" /tmp/v2-replay/roster
```

The local native replay exercised policy refusal, both truncated flights and two completed sessions. Each completed session produced its own ciphertext receipt. [Native replay](NATIVE.md) · [Replay result](native-evidence.json)
