# Opening an encrypted response on the selected ARM64 client

For an admitted frame, the client at `0x3842d8` takes its 32-byte receive key from offset 40 of the established Awaiting record. It calls the public open method at `0x5137d0` and returns to `0x3857a0`. The wire body contains 10 through 61,450 ciphertext bytes and the following 16-byte tag. The caller also enforces the response maximum recorded in its own Awaiting state. The nonce is all zero and the associated data is empty.

The original memcpy copies just the ciphertext into private output. The selected Snow cipher computes the authenticator key from ChaCha20 block zero. With ciphertext length `n`, the native MAC processes each complete 16-byte block, one zero-padded block for a nonempty remainder, and the 16-byte little-endian encoding of lengths `(0,n)`. The client compares all 16 bytes of the resulting tag. Equality authorizes counter-one ChaCha20 on the private copy and returns `n` authenticated plaintext bytes. Inequality skips the plaintext transformation and returns failure. Both routes clear the installed 32-byte receive key in the same cipher object.

## Verification

The checker binds the entire selected client and both reference service ELFs. For relocated arithmetic it compares the actual client instruction bytes with both service copies, and checks the original program-counter-parametric HOL Light theorems. The five archived Poly1305 and ChaCha20 statements match the previously accepted numerical transcript. The copy theorem and two client-specific key and routing statements match their archived kernel transcripts. The client’s enclosing instructions differ from the service and have their own symbolic execution. The 87 paths cover both full-tag outcomes, the Poly1305 block induction and its 16 residues, a zero-block bulk call and every ChaCha20 remainder. Native block counts, buffer pointers and the accepted length are symbolic. Z3 and Bitwuzla check the cutpoints. The result composes these checks with the eight prior statements. A single HOL Light derivation of the whole client method would require formalizing the cutpoint composition inside that kernel.

The execution harness invokes the original client method under QEMU on two CPU profiles. For each profile, it checks 77 lengths in each of six cases. The cases include valid RFC 8439 data, changed tag, ciphertext, key, nonce and associated data. Eight instruction mutations test the calling convention, copied range, counter, authenticator schedule, XOR, return and retirement of the receive key.

To reproduce, install the Triton and Capstone versions recorded in the receipt, Python cryptography, an ARM64-capable Clang and linker, and qemu-aarch64. From the repository root run

```sh
python3 proof/model-decoder/check_client_response_open.py \
    "$CLIENT_ELF" "$ORIGINAL_SERVICE_ELF" "$FRAMED_SERVICE_ELF" \
    --clang "$CLANG" --lld "$LLD" --qemu "$QEMU" > response-open.json
cmp response-open.json proof/model-decoder/client_response_open_evidence.json
```

The model assumes the same linked cipher object and vtable, a valid aligned stack and disjoint input/output allocations. The result identifies bytes under the client's own receive key. Connecting them to a specific service requires the matching protected session and faithful transfer of its response. [Replay evidence](client_response_open_evidence.json) · [Application verdict and receipt](client_application_verdict.md)
