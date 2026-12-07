# Socket-owned handshake enrollment

The client and service each take ownership of an I/O object before the first handshake frame. The client checks the service offer under its policy, finishes the initiator handshake and retains the resulting approved capability with that socket. The service runs the startup body extracted from the padded service overlay, retains its issued responder and keeps the socket that received its challenge and first flight. Each side records the challenge, complete offer, both Noise flights, public responder key and attestation binding. The proof relates these records to the actual framed reads and writes on each owned socket. [Socket constructors](socket.rs) · [Service startup](../padded-service-handshake/README.md)

Admission compares the two records before calling the existing enrolled exchange. A mismatch consumes the two peer arguments and leaves every registry seat unchanged. On a match, the exchange assigns its next socket and receives the matching approved client and issued responder. The returned route owns both original I/O objects, the assigned address and a copy of that order's captured request frame. On its first transfer the route writes and flushes the frame on its own client connection, reads from its own service connection, and checks every received byte against the captured frame. A successful transfer proves the exact write and read extensions on these two handles. A subsequent transfer is refused without I/O. [Enrolled exchange](../padded-enrolled-exchange/README.md)

The check exposes the already public responder key and attestation binding from the defining modules of the approved and issued handshake states. No traffic or signing key is exposed. The criterion for matching is equality of the complete captured records. The cryptographic interpretation of record collisions, key freshness and native provider behavior belongs to the underlying protocol analysis. A selected context and attempt are local application labels. This route establishes socket continuity through request transfer. Integration of partial request transfers and the service response/receipt exchange into the public scheduler remains separate.

## Replay

The formal replay strictly compiles the checked handshake constructors, captured route, existing paired registry and upstream application modules. Its controls omit the second-flight check, bypass admission checks entirely or accept altered bytes on transfer. [Formal checker](check.py) · [Formal evidence](evidence.json)

The native replay uses three actual loopback TCP connections with independently created Noise handshakes, the same local fixture signing policy and the same challenge. It confirms the OS peer/local endpoint addresses on both ends. Crossing the first two sessions in either direction is refused. The third pair receives socket zero, transfers the exact 16,425-byte request on the two retained TCP sockets, and refuses a repeated transfer. This is an ordinary local fixture run. [Native fixture](peer.rs) · [Native evidence](native-evidence.json)

```sh
python3 -B proof/padded-socket-enrollment/check.py "$EXPORTS"
python3 -B proof/padded-socket-enrollment/native.py
```
