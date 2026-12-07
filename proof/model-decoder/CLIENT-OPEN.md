# Authentication of the selected client's second flight

The selected AArch64 client's original second-flight reader calls `Primitives::open` at `0x3845e0`. It reaches the accepted continuation at `0x3845f0` exactly when the 16 bytes supplied at the tag pointer equal the RFC 8439 ChaCha20-Poly1305 tag for the supplied 32-byte key, nonce zero, 32 bytes of associated data, and empty ciphertext. Every other tag reaches `0x384780`. Both paths store 32 zero bytes over the installed cipher key. The accepted path also returns a plaintext length of zero. [Reader proof](../../experiments/static-sha256/client_open_reader.ml) · [Replay receipt](client-open-evidence.json)

`CANDIDATE_CLIENT_SECOND_READ_TAG_BRANCH` starts at the original reader's BL with the concrete receiving ABI and the transcript and received tag in memory. `CANDIDATE_CLIENT_OPEN_SECOND_FLIGHT` follows the public adapter from entry at `0x5137d0` through its original RET. It loads the cipher object and its vtable from the supplied receiver, installs the key at `0x514518`, calls `CipherChaChaPoly::decrypt` at `0x514534` through the ELF's RELRO slot at `0x5f0d80`, and calls the setter again with the linked zero buffer. The wrapper checks the Rust result and the returned length before control returns to the reader. [Adapter proof](../../experiments/static-sha256/client_open_adapter.ml) · [Entry-to-return composition](../../experiments/static-sha256/client_open_complete.ml)

The Snow proof replays the existing service tactics against the selected client's complete instruction images and its own addresses. This includes the empty musl copy, ChaCha20 block zero, the Poly1305 key initializer, both associated-data blocks, the encoded lengths, finalization, all sixteen byte comparisons, the detached return, and Snow's success and error representations. The preserved-register version establishes the caller's saved X19 through X29. The HOL checker binds the actual ELF symbols, linked sigma and zero constants, vtable target and caller layouts. A separate theorem supplies simultaneous concrete witnesses for the final memory separation and alignment requirements. [Relinking source](../../experiments/static-sha256/client_open_relink.py) · [Kernel transcript](client-open-kernel.log.gz)

The retained transcript follows one HOL Light lineage through the selected cryptographic modules, the two complete adapter paths and the original caller branch. Nine machine results and one geometry result have empty hypothesis lists. The recorded replay used the already initialized six-class ARM kernel and checked all 88 new proof and definition declarations against the repository articles. The standalone command below recreates the full 42-article driver.

The preceding caller analysis checks that the selected reader supplies the ephemeral-DH-derived handshake key, the locally mixed transcript hash, and the last sixteen bytes of the same received second flight. It also follows acceptance through Split and the returned channel. The present kernel theorem begins with those physical call arguments. An authenticated deployment identity and matching peer session still require the upstream attestation and peer-origin arguments. [Second-flight caller and Split](CLIENT-SECOND-FLIGHT.md) · [Responder key installation](RESPONDER-OWNER.md)

The differential runner executes the selected ELF's original public adapter and vtable on QEMU `max` and `cortex-a53`. Each profile checks four independently computed valid tags at sequence numbers zero, one, 2^63 and 2^64−1. For each valid case it changes each tag bit, one bit in each key and associated-data byte, and each nonce bit. All 1,024 changed packets per profile reject. Every call checks adjacent destination canaries and the retired key. Every acceptance also checks the returned plaintext length. [Vector generator](client_open_vectors.py) · [Native caller fixture](client_open_vectors.S)

Verify the retained statements, ELF bindings, source hashes, and 2,056 differential cases with

```sh
python3 proof/model-decoder/check_client_open.py SELECTED_CLIENT_ELF \
    --clang clang --lld ld.lld --qemu qemu-aarch64
```

Rebuild the machine proofs from the pinned tool directory with

```sh
python3 experiments/static-sha256/check_client_open_crypto.py SELECTED_CLIENT_ELF \
    --tools /path/to/pinned-tools --output /tmp/client-open-hol
```
