# Native trusted-client request encryption

For a fresh established client channel, let `M` be the serialized request and let `T1` be its 32-byte initiator send key. The selected ARM64 client places the RFC 8439 ChaCha20-Poly1305 encryption of `M` in the outgoing buffer, with empty associated data and a 96-bit zero nonce. It returns `len(M) + 16` and clears the installed cipher key. The contract covers arbitrary keys and data at every plaintext length from 9 through 61,449 inclusive. The nine-byte record prefix consists of the request type and identifier. The deployed inference encoding adds eight bytes before up to 16,384 bytes of prompt, yielding plaintext lengths from 17 through 16,401.

The proof assumes separate live input and output buffers, an output capacity of exactly `len(M) + 16`, the selected original cipher vtable and an aligned stack disjoint from those regions. The client transport handoff proves the established channel, serialized bytes and allocation arguments at the call. Delivery to the responder requires its frame and socket premises.

## Computation

1. The public adapter at `0x5138c8` installs the same T1 in the Snow object. The checker starts at the actual request caller, checks the nonempty Snow ABI at `0x5149b8`, follows key retirement and returns to `0x3840b4`. A mismatched provider count takes its assertion branch.
2. The Snow code first copies exactly the original record into the output. Its block-zero state uses that key and nonce with a zero cursor. The machine trace executes the zero-block bulk branch, reaches the scalar ChaCha block theorem at counter zero, then extracts exactly its first 32 bytes. The Poly1305 key theorem binds those bytes to the clamped multiplier, pad and zero accumulator.
3. The detached method at `0x51711c` calls the in-place stream with counter one. A position-independent HOL Light theorem covers the full 64-byte blocks. The numerical scalar theorem and 64 exhaustive symbolic remainder paths cover the final bytes. The maximum record fits in 961 stream blocks.
4. After encryption, the authenticator consumes the transformed buffer in increasing 16-byte steps. A positive remainder is copied and zero-padded once. Every record ends with the little-endian 64-bit lengths zero and `len(M)`. The linked Poly1305 block and finalizer theorems, together with the arbitrary-full-block MAC identity, identify the resulting tag. Snow appends exactly those 16 bytes at offset `len(M)`.
5. The native caller, vtable dispatch and setter preserve the original input and place the numerical result in the public adapter's returned buffer. Both the detached stream-cache drop and the public object's key retirement are checked.

The proof reuses the service checker's cutpoint assertions with the physical client addresses and client length limits. Capstone decodes both encryption routines directly from the selected client ELF. The checker compares the SHA-256 and bytes of each numerical leaf with the prior selected artifacts and verifies the stored HOL theorem texts against the accepted kernel transcript. The complete result composes these HOL leaves with native symbolic execution and SMT checks. The receipt records the formal checks and the independent emulator runs separately.

## Replay

Use the pinned AArch64 client, original and framed service ELFs, Z3, Capstone, Triton, Python cryptography, Clang, LLD and QEMU from the release proof environment. From the repository root run

```sh
python proof/model-decoder/check_client_request_seal.py \
  "$CLIENT_ELF" "$ORIGINAL_SERVICE_ELF" "$FRAMED_SERVICE_ELF" \
  --solver "$Z3" --clang "$CLANG" --lld "$LLD" --qemu "$QEMU" \
  > /tmp/client-request-seal.json
cmp /tmp/client-request-seal.json proof/model-decoder/client_request_seal_evidence.json
```

The native runner embeds the candidate's unchanged load segments. It compares the original plaintext, the complete encrypted output, the returned count, both destination canaries and all 32 retired key bytes with independent expected values on both QEMU CPU profiles. Cases include every ChaCha and Poly1305 length remainder, both ends of the admitted range, the deployed inference maximum and varying data, keys and alignments.
