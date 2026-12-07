# Receiving the responder’s second flight

The client starts waiting for the response after its first 48-byte packet has been submitted. It reads the four-byte big-endian length into `SP+0xb80`. Zero or any length above 48 returns framing error `(4,2)` without reading a body. Lengths 1 through 47 are first read in full and then return `(4,2)`. Only length 48 reaches the selected Noise reader at `0x384398`. It receives the 48 bytes at `SP+0x7e0`, together with the original Started provider, chaining key, transcript and ephemeral secret. The first hash reads the old transcript and reply bytes `[0,32)`. The native reader’s keyed decision uses reply bytes `[32,48)`. [Frame and byte-loop proof](second_flight_ingress.py) · [Reader handoff and error returns](second_flight_ingress_handoff.py) · [Keyed decision](CLIENT-OPEN.md)

At each header or body cursor, the code reaches Linux `recvfrom(fd, base+cursor, extent−cursor, 0, NULL, NULL)` on the same borrowed TCP stream. The checker runs both musl syscall paths on the selected client. For an arbitrary positive return bounded by the requested suffix, it checks every stored stream byte, exact cursor advancement and the untouched suffix. `EINTR` preserves the prefix and retries at the same cursor. Zero and all other errno values from 1 through 4095 return I/O error `(3,2)`. Both error classes use the original result discriminant at byte 291 and restore SP and the original saved bank through `RET`. Ordinary state destruction and each applicable allocation release are explicit call contracts. [Machine and selector evidence](second_flight_ingress_evidence.json)

The receive operation assumes the ordinary Linux ABI, noncancelled execution, valid buffers and a normal live Started on the aligned caller stack. A successful syscall supplies the next bytes of the observed stream. Zero and errno returns leave the buffer untouched. The two independently selected responder binaries reach their bound frame writer with length and limit 48. Identifying that submitted message with the client’s observed reply requires faithful delivery on the corresponding connection. Remote identity and eventual progress remain external. [Selected responder verdict](first_flight_verdict.md) · [Previous client continuation](client-second-evidence.json)

## Replay

The checker reruns the selected writer-to-reader state interface, the symbolic cuts with Z3 and Bitwuzla, eleven instruction or table mutations, and 44 QEMU socket observations. The socket fixture supplies a Ready client, deterministic entropy and an inherited local socketpair. It calls the selected musl initializer and allocates the native provider boxes on the heap so that failure paths exercise the original Rust destructors. The two service fixtures each generate an actual responder reply. Cases include a matching or changed tag, EOF in either read, and seven declared lengths through `0xffffffff`. Both `max` and `cortex-a53` runs compare the returned channel or error bytes, the actual received extent and the reference X25519/HKDF/AEAD response. [Socket fixture](second_flight_ingress_vectors.py) · [Checker](check_second_flight_ingress.py)

Run from the repository root with the Python dependencies of the client proof, socketpair permission and a writable build directory. Use the three binaries and tools with the full digests in the receipt for byte-identical output.

```sh
python proof/model-decoder/check_second_flight_ingress.py "$CLIENT_ELF" "$ORIGINAL_ELF" "$FRAMED_ELF" \
  --clang "$CLANG" --lld "$LLD" --qemu "$QEMU_AARCH64" > /tmp/second-flight-ingress.json
cmp /tmp/second-flight-ingress.json proof/model-decoder/second_flight_ingress_evidence.json
```
