# P-384 scalar acceptance and the ECDSA verification equation

The selected Linux ARM64 verifier reaches modular inversion exactly when both signature scalars satisfy `0 < r < n` and `0 < s < n`, after key and scratch setup succeeds. Here `n` is the secp384r1 group order. An out-of-range scalar takes the error-reporting and cleanup path and returns 0. The checker reads the linked callback at `0x3cb934`, checks the file-backed curve parameters, and compares the order against the source specification. [Dispatch and artifact identity](README.md) · [Source specification](../../tee/boundary/src/p384_signature.rs)

| Linked code | Result |
| --- | --- |
| `BN_ucmp` at `0x3a6fec` | For normalized unsigned magnitudes of up to six 64-bit limbs, the signed return has the sign of their numerical comparison. This covers different limb counts, the high-to-low early exit, and the low-to-high branchless loop selected by flag 4 when the limb counts match. |
| Scalar gate at `0x3cb9f0` | The callback reads both scalars from the signature, tests zero and sign, and compares each magnitude with the order loaded from the group. The accepted successor is `0x3cbba4`. The rejected successor is `0x3cba40`. |
| Callback through return | With successful helper calls and a 48-byte digest, the callback sets `w = s⁻¹ mod n`, `u1 = BE(digest)·w mod n` and `u2 = r·w mod n`. Its final native comparison returns 1 exactly when `x(u1·G + u2·Q) mod n = r`, and 0 for inequality. |
| Operational errors | Nineteen setup and helper failure paths return −1 after reporting an error. They cover missing inputs, group, public point, signing capability or order, context and scratch allocation, inversion, digest conversion, either modular product, point allocation or multiplication, affine conversion, and final reduction. The checked returns restore SP and X19–X30. |

Nine bit-vector queries establish the comparator result. They check the decoded branchless arithmetic, ordinary unequal-limb exit, both traversal orders at every equal width from one to six limbs, and normalized counts for unequal widths. A tenth query applies that result to both signed scalars and the actual branch instructions for arbitrary 384-bit magnitudes and sign fields. A separate symbolic interpreter follows the linked callback, checks operands at each call, clobbers volatile registers and flags across calls, and checks the return on 33 paths. Six altered instructions produce solver counterexamples. Ten further alterations fail their expected semantic checks, including loss of the group order on entry to the scalar gate and comparison against the wrong signature scalar. [Bit-vector checks](scalars.py) · [Callback and helper contracts](equation.py) · [Mutation checks](check_scalars.py)

The proof assumes readable, stable OpenSSL objects and normalized BIGNUMs with nonoverlapping scratch storage and a valid call stack. The group must contain the selected order, generator and public point. The callback proof uses the named contracts for allocation and error propagation, the reported 384-bit order width, big-endian digest import, modular inverse, products and reduction, point multiplication and affine-coordinate extraction. Native arithmetic inside those helpers, the provenance of the digest, key construction and deployment approval remain separate obligations. [Client proof scope](../../assurance/APPLICATION-PROOF.md)

## Native fixture and replay

The fixture constructs real OpenSSL objects, then calls the arithmetic callback directly so the negative and out-of-range cases reach the native checks. The 76 QEMU runs check the callback's status and visited guest PCs. They exercise the original AWS COSE signature and a changed digest with all four combinations of scalar flag 4, both negative signs, zero, the group order, larger magnitudes, and valid boundary values. Four setup cases return −1. The existing production-adapter fixture also exercises the upstream Rust validation and dispatch. [Direct callback harness](scalar_fixture.c) · [Native cases](scalar_vectors.py) · [AWS fixture provenance](../../tee/nitro/tests/fixtures/aws-attestation/provenance.json)

```sh
source scripts/env.sh
python3 proof/client-p384/check_scalars.py /path/to/nitro-client \
  --controls --vectors --clang clang --lld ld.lld --qemu qemu-aarch64
```

The receipt records the candidate, solver, proof-input hashes and outcomes from one complete run. [Replay evidence](scalar-evidence.json)
