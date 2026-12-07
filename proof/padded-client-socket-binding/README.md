# Socket identity in the measured ARM64 client

The IPv4 and IPv6 branches of the linked TCP connector save the descriptor returned by libc socket. They use it for connect, including retries, and return it in the success result. The CLI checks the result tag, copies the descriptor into its TCP object, and passes the address of that object to both connect_nitro and the application request. The handshake call dominates the request call. [Instruction and control-flow checker](check.py)

The checked handshake sites cover the challenge write, offer read, first-flight write and second-flight read. The application sites cover both request writes, the framed response read and the header and body of the receipt. Each wrapped read or write loads the TCP object through the original wrapper. At the underlying Rust TCP method the 32-bit descriptor comes from the first word of that object. The linked libc proof carries this operand through the cancellation point to the Linux ARM64 recvfrom or sendto boundary. A stopped call need never return. [Reaching definitions and stack footprints](evidence.json) · [Syscall argument moves and cancellation](../padded-cancellation-successor/socket_syscall.py)

The checker considers both local branch successors and loop backedges. Calls preserve AAPCS64 callee-saved registers. Process exit, allocation-error and panic routines are nonreturning. For the three socket slots, it checks the ranges of intervening stores whose addresses it resolves relative to the frame. The receipt lists remaining indirect stores and call sites. The identity claim assumes those writes and callees respect the live socket storage, that ordinary frames and returns are valid, and that the descriptor continues to designate the same open file description. The result identifies the client's syscall operand. The operating system must supply the connection lifetime and its association with the peer and enclave epoch.

A separate QEMU replay runs two copies of the measured ELF on distinct simultaneous loopback connections. It matches each established endpoint pair and socket inode to the actual process descriptor. Both crossed process checks fail. On each socket the guest trace records successful sends of four and 32 bytes, then a receive returning zero and a close. The client exits with status one and empty stdout. The replay stops before approval. [Replay](replay.py) · [Runtime receipt](runtime.json)

Run with Python 3.13, Capstone 5.0.7, GNU nm, qemu-aarch64 and the restored padded successor client in the repository's Linux verification environment.

```sh
python3 -B proof/padded-client-socket-binding/check.py "$PADDED_CLIENT" > /tmp/socket-binding.json
cmp /tmp/socket-binding.json proof/padded-client-socket-binding/evidence.json
python3 -B proof/padded-client-socket-binding/replay.py "$PADDED_CLIENT" > /tmp/socket-binding-runtime.json
cmp /tmp/socket-binding-runtime.json proof/padded-client-socket-binding/runtime.json
```

## From the socket to the attestation parser

The measured client reads a four-byte big-endian length on its connected descriptor. The length guard admits 1 through 16,560 bytes inclusive, the allocation size. The header and body loops request the unfilled suffix, retry an interrupted call, and stop on EOF or a terminal error. Under the Linux read contract, each positive return extends the filled prefix by the returned count. The checked unsigned arithmetic rules out offset wraparound and makes the success threshold exact for every admitted length. A pending or repeatedly interrupted read can remain there indefinitely.

On a reached envelope parse, the offer decoder received the same pointer and length used by the successful body read. Its returned evidence slice begins at byte 176 and extends through the end of the payload. The handshake loads that pointer and length from the decoder result, passes them to the evidence verifier, and the verifier forwards both across its clock call into the attestation parser. The check follows reaching definitions, the success gates and stores to the decoded slice. It assumes ordinary ABI calls, disjoint live storage, and preservation of the read buffer through the parse. This identifies the received bytes even on a relay-controlled connection. A claim that a particular issuer emitted them still requires signing and session provenance. [Linked instruction checker](offer.py) · [Replay and mutation results](offer-evidence.json)

```sh
python3 -B proof/padded-client-socket-binding/offer.py "$PADDED_CLIENT" > /tmp/client-offer.json
cmp /tmp/client-offer.json proof/padded-client-socket-binding/offer-evidence.json
```
