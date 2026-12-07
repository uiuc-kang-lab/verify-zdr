# From the original COSE message to the ARM64 ECDSA call

The selected Linux ARM64 client builds the COSE `Sig_structure` from the four original protected bytes and the unmodified payload. On its successful path, it passes the resulting pointer and exact length to the Rust OpenSSL hash routine with the linked SHA-384 descriptor. Its P-384 adapter then receives the 48 bytes returned by that hash, the original signature, and the leaf point supplied by certificate verification. The ELF SHA-256 is `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`.

## Checked byte correspondence

* The symbolic header proof starts at the native serializer entry with four arbitrary protected octets. It covers all admitted payload lengths from 0 through 16,384, including both CBOR length-width boundaries. It follows the actual native stores for the array header, `Signature1`, protected field, empty external AAD, and payload length. Every header reallocation may keep its address or move the initialized prefix into a separate live allocation. A separate native rule checks that `RawVec::grow_one` requests the larger of eight and double its old capacity and installs the pointer returned on success.
* Two SMT solvers check the native payload loop for arbitrary contents and an arbitrary index before the end. The next read comes from that source index. The only body writes are that octet at the initialized output length and the incremented length in the descriptor. The source cursor advances exactly once. The proof covers spare capacity, successful in-place growth, and successful relocation. The Verus induction in `message.rs` composes this transfer for any number of octets and identifies the result with the production `attestation_document::signing_bytes`. The original offer-qualification witness gives that very message, signature and certified key for an accepted original offer.
* The composed ARM64 transfer starts at the serializer’s descriptor return. It executes the original caller, SHA-384 adapter, both method accessors, and the return continuation from the underlying Rust hash. At the P-384 call, it checks all 48 digest octets individually, including overlaps between the caller’s vector loads and stores. The original leaf point, point length, signature pointer and signature length are checked at the same call. The only digest introduced in this proof is the arbitrary 48-byte value returned by the successful **underlying Rust OpenSSL hash**. It enters the adapter’s own stack result and is never supplied as the P-384 argument.

This is a composition of native instruction transfer rules and a Verus sequence induction at named states. Assumptions include ordinary ABI preservation, readable separated live objects, successful allocation preserving the initialized prefix, and the successful scalar-validation path. Addresses are symbolic within these regions. The Triton model used by the existing client proofs miscomputes Z for the serializer’s `CCMP X1,#4,#0,LO`. The checker decodes only its pinned word `0xfa443820` and applies the Arm conditional-compare rule. The accepted path uses Z from `X1−4` when incoming carry is clear, and zero otherwise. Other instructions use Triton’s AArch64 semantics. Both Z3 and Bitwuzla discharge universal symbolic queries.

The existing SHA-384 results cover named init, update, final and provider operations under their stated contracts. The generic transfer here requires the success and semantic correctness of the underlying Rust hash. The existing P-384 results cover dispatch, scalar bounds and the equation under arithmetic-helper contracts. This work preserves those boundaries. It does not establish complete OpenSSL allocation, dynamic provider selection or elliptic-curve arithmetic for every program execution.

## Historical native replay

The fixture uses the unchanged 4,396-byte AWS document from commit `e8ced53571c307d6c1530e04eba2bb0ef4bffeb9`. The linked runner verifies all original load-segment bytes, then calls the selected client’s ordinary COSE decoder, restricted path verifier, serializer, hash adapter and signature verifier in one process. The original path verifies four bundle certificates and the separate leaf at Unix second 1680004560 using the embedded trust root. Its returned leaf point is passed directly to verification. The positions of the five DER certificates are fixed for this hash-pinned document. The original envelope decoder supplies the protected, payload and signature slices.

Both QEMU CPU profiles, `cortex-a53` and `max`, accepted the original signature. The fixture compares the entire native public point, all 4,309 serialized message bytes, all 48 digest bytes and the original 96-byte signature with independent references. Neither the preimage, digest nor public key is given to the native hash-to-signature pipeline by the host. The AWS sample fails the service-specific claims gate in the separate offer-qualification replay. These positive results exercise the signature and certificate primitives at their ordinary public interfaces.

Run the checker with CPython 3.12, the Triton wheel pinned by `proof/nsm-issuer/request-requirements.txt`, and the repository’s Verus toolchain. Supply the selected client ELF and paths to Clang, LLD and QEMU. From the repository root, the command is

```sh
source scripts/env.sh
python proof/client-cose-signature/check.py /path/to/nitro-client \
  --clang /path/to/clang --lld /path/to/lld --qemu /path/to/qemu-aarch64
```

The semantic controls change proof claims while the software fixture and original AWS input remain fixed.
