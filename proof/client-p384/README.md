# P-384 signature dispatch in the Nitro client

The selected Linux ARM64 client passes OpenSSL the secp384r1 identifier, 715. Its linked curve lookup selects the P-384 domain parameters. For the default key and Montgomery group layouts, the two indirect branches in `ECDSA_do_verify` and `ossl_ecdsa_verify_sig` preserve the caller’s arguments and link register and enter `ossl_ecdsa_simple_verify_sig`. The historical AWS fixture exercises this route in the production signature adapter. The candidate was built from `984584d05b04b3012ecb52ed03c71751a395fee9`, with ELF SHA-256 `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`. [Client profile](../../experiments/arm64-client/README.md)

## What the linked bytes establish

| Evidence | Result |
| --- | --- |
| Curve identifier and lookup | At `0x38f43c` the Nitro adapter sets W0 to 715. The Rust curve wrapper preserves it across OpenSSL initialization and passes it to `EC_GROUP_new_by_curve_name`. The linked 82-entry search starts at `0x58fae8` and advances by 32 bytes. Its first matching row has index 11, the parameter pointer `0x23b3dc`, and a null custom-method pointer. |
| Curve parameters | The read-only record has prime-field identifier 406, a 20-byte seed, a 48-byte field width and cofactor 1. The entire prime, curve coefficients, generator coordinates and order match secp384r1. [SEC 2 v2 §2.8.1](https://www.secg.org/sec2-v2.pdf) |
| Key and group creation | The constructor reads the process’s default key-method pointer from `0x607870` and stores it in the key’s first word. The file initializes that writable slot to `0x5906e8`. The prime-field constructor calls `EC_GFp_mont_method`, which returns `0x590760`. The linked key setter stores its duplicated group at key offset 24. The duplicate constructor passes through the source group’s method. |
| Key dispatch | `ECDSA_do_verify` at `0x3cbefc` loads the key method at offset 0, reads callback offset 112, and branches to it when nonzero. The linked GNU RELRO entry is `0x3cac14`, the address of `ossl_ecdsa_verify_sig`. |
| Group dispatch | The second routine loads the group from key offset 24, its method at offset 0, then callback offset 392. The linked GNU RELRO entry is `0x3cb934`, the address of `ossl_ecdsa_simple_verify_sig`. |

Two bit-vector queries decode the actual loads, zero tests and indirect branches for arbitrary 64-bit pointers, register values and readable object fields. For any null callback the corresponding dispatcher takes its native error branch. On the nonzero path it branches to the loaded callback. A third query executes the second dispatcher with the first dispatcher’s output registers and the linked table entries. All three preserve X0–X3, X30 and the other registers outside X4 and X8. The instructions leave SP, flags and memory unchanged. The Rust signature wrapper places 48 in the digest-length register for this call. [Checker](dispatch.py)

The joined theorem assumes a valid key object and group with the selected methods and initialized, readable method slots. It checks the linked constructor sites and initial slot values. A separate proof establishes the scalar bounds inside the final callback and the ECDSA equation computed by its call sequence under the arithmetic helper contracts. Native helper arithmetic, allocator and constructor contracts, and runtime changes to the writable default remain open. [Native scalar and equation proof](SCALARS.md) · [Source signature and point checks](../../tee/boundary/src/p384_signature.rs)

## Historical signed fixture

QEMU runs the candidate’s complete `NativeVerifier::verify_signature` with its original Rust, musl and OpenSSL bytes. The test launcher maps all original PT_LOAD bytes at their linked addresses, initializes libc with the candidate’s program headers and TLS template, and calls the production method with a 97-byte public point, a 48-byte digest and a 96-byte signature. The test computes the digest outside the client. [Runner](vectors.py) · [Launcher](fixture.S)

The method accepted the trust anchor’s self-signature, four child certificate signatures, and the original AWS COSE signature. All six execution traces traversed the named-curve constructor, Montgomery constructor, key creation and group attachment, then both verify callbacks and the arithmetic entry in that order. All six changed digests were rejected. Five further checks rejected an altered signature, zero `r`, zero `s`, a different valid public key and an invalid point. This exercises the historical signatures at the primitive boundary. Certificate policy, signing time and deployment approval have separate checks. [Public AWS fixture and provenance](../../tee/nitro/tests/fixtures/aws-attestation/provenance.json)

## Replay

```sh
source scripts/env.sh
python3 proof/client-p384/dispatch.py /path/to/nitro-client --controls
python3 proof/client-p384/vectors.py /path/to/nitro-client --clang clang --lld ld.lld --qemu qemu-aarch64
```

The default-object premises were satisfiable, and the genuine image returned three `unsat` results. Each of five altered instruction sequences gives a solver counterexample, including a branch that reaches the correct target while destroying X30. Seven further controls alter the client’s NID instruction, curve identifier, custom curve method, prime, initial default key method and either GNU RELRO callback. [Replay evidence](evidence.json)
