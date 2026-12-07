# Causal responder flights on native TCP connections

Starting from the selected client's public Ready entry, the source participant generates the second Noise flight after receiving the actual first flight on that connection. Both addressed client receive queues start empty. Both clients enter their original four-byte receive before the first response send. The server side of the reference comparison invokes the selected service's responder on its connection's newly received frame. The source side runs the same selected client on a separate loopback pair and calls the checked responder generator with its own connection's newly received frame. Source inputs are the addressed responder setup, the observed first flight and public fragment demands. [Native entry fixtures](../committed-tcp-reader/README.md) · [Generated flight](../generated-responder-commit/README.md) · [Feedback reader](../feedback-responder-reader/README.md)

The public driver interleaves two owners. A pending receive's frame demand and the last observed stream byte determine the next positive fragment size. The last byte can also change which owner proceeds first. Before choosing another fragment the driver checks that the native guest returned from the outstanding syscall. For a partial flight the next receive must have entered with the correct remaining demand on an empty queue. A peer write-half-close at the selected cutoff must produce the original partial-input error. For a complete flight the checker reads the returned guest channel and checks its peer, binding, directional keys and two saved handshake packets against independent Noise arithmetic. Each positive slice is established by what the peer sent and the addressed syscall's returned length. The harness does not sample partial guest buffers. [TCP exercise](loopback.py) · [Trace auditor](check.py)

For each service and QEMU CPU model, 53 pair comparisons cover every cutoff from zero through the full 52-byte frame on each owner. The receipt retains the deterministic trace hashes and three paired examples. One additional pair per service and CPU uses fresh initiator coins drawn after the source subprocess enrolled both responders. Only the trusted client and independent checker receive those coins. Both arms share the fixture coins and the responder setup. The fresh test compares actual traces within a run and reports its outcome and coverage without freezing fresh key material in the receipt.

The participant checks the first-flight wire header, generates the authenticated second flight, retains its unread suffix and honors a permanent stop. The compact strict Verus crate imports the pinned generator and protocol definitions. The ordinary executable uses the software Noise adapter. The line protocol and the TCP harness are exercised as ordinary code. These runs select public test keys, a Ready client, an authenticated first flight and controlled short-read opportunities. Deployment still needs the real approval and responder setup, correspondence to its native transport and scheduling/entropy laws, and behavior outside the exercised paths. [Checked participant](participant.rs) · [Executable adapter](participant_main.rs) · [Scope and checked inputs](evidence.json)

## Replay

Use the three selected ARM64 ELFs, the pinned native fixture tools, Python's cryptography and native fixture dependencies, and the pinned Verus/Rust/Cargo environment. The generated participant communicates through pipes. The native client communicates on IPv4 loopback. The checker rebuilds the pinned native entry fixtures and recompiles the strict and ordinary Rust code.

```sh
source scripts/env.sh
python3 -B proof/causal-tcp-flight/check.py --source "$PWD" --work "$SCRATCH" \
    --client "$TRUSTED_CLIENT" --original "$ORIGINAL_SERVICE" --framed "$FRAMED_SERVICE" \
    --clang "$AARCH64_CLANG" --lld "$RUST_LLD" --qemu "$QEMU_AARCH64" \
    --verus "$ZDR_VERUS" --jobs 2 --check
```
