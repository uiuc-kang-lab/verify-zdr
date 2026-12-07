# From the ES384 signature bytes to the client's offer decision

The pinned ARM64 client advances from the signature test at `0x3831ac` to its next policy check at `0x3831b0` exactly when the signed C return from `ECDSA_do_verify` equals one, given successful construction of the verification objects. This is one decision inside the client. The [offer caller](../client-approval/README.md) subsequently checks the deployment measurement and report binding before entering Noise.

The checker starts at the original caller's branch-and-link instruction at `0x3831a8` with the leaf's 49-byte compressed or 97-byte uncompressed point, a digest pointer and the received signature slice. It executes the linked component splitter, Rust OpenSSL wrappers, signature construction, result conversions, cleanup and the caller's conditional branch. It checks the native call arguments for the P-384 group, point decoding, infinity and on-curve tests, key check, and both calls to `BN_bin2bn`. The linked `ECDSA_SIG_set0` stores the pointers returned for bytes 0–47 and 48–95 in that order. The verifier receives that signature object, the checked key, the original digest pointer and the length 48. [Checked instructions and contracts](check.py) · [Integer import](../client-p384-import/README.md)

| Condition | Reached native boundary |
| --- | --- |
| Status equals 1 | Next policy check |
| Any other nonnegative signed 32-bit status | Offer rejection at `0x383440` |
| Any negative status, successful error allocation | Error cleanup, then offer rejection |
| Any negative status, failed error allocation | Rust allocation-error handler entry at `0x570c04` |
| Signature length differs from 96 | Offer rejection before group construction |
| Point is at infinity or off the curve | Offer rejection before signature construction |
| Key check returns zero | Error cleanup and offer rejection |

On returning paths, the verifier restores SP, X19–X29 and the low 64 bits of V8–V15. The error paths that allocate a box copy the 24-byte error representation, call its drop routine using the linked read-only vtable and release the allocation. Object destructors receive their original pointers. Two SMT solvers check the instruction addresses, branches, memory accesses, helper arguments and return values against the input conditions. The checker runs each case at both point widths. The [offer caller handoff](../client-p384-caller-width/README.md) establishes the incoming arguments at both widths. The archived AWS replay uses a 97-byte point. The OpenSSL status cases cover the full signed 32-bit range. [Per-case evidence](evidence.json)

The proof assumes stable readable inputs, disjoint live storage, an ABI-conforming stack, and successful ordinary OpenSSL object construction except at the specified failure cuts. The model gives the C helpers their stated effects, permits volatile registers and flags to change across calls, gives callees arbitrary scratch contents below their incoming SP, and assumes that they preserve unrelated live memory. It treats a returned OpenSSL error stack as a valid owned representation and stops at the allocation-error handler on failure. The [callback proof](../client-p384/SCALARS.md) gives the meaning of the C status under its arithmetic contracts. The certificate path, correctness of EC point operations, arithmetic still delegated to helpers, and deployment authority each require their own evidence.

With the pinned [Triton wheel](../nsm-issuer/request-requirements.txt) installed, replay from the repository root:

```sh
python3 proof/client-p384-verdict/check.py /path/to/nitro-client > /tmp/p384-verdict.json
cmp /tmp/p384-verdict.json proof/client-p384-verdict/evidence.json
```
