# Identifying the reference Nitro bootstrap in a signed application image

`validate_application_release.py --verify-eif-bootstrap` compares the selected EIF's kernel, command line, bootstrap `/init` and NSM module against the ARM64 blobs published at Nitro CLI revision `536dca352e130e23bb39b6227753c91ad702048d`. It also checks the customer service, command, model, deployment manifest and license and independently recomputes PCR0–2. The check applies to the original and framed service profiles. [Published boot files](https://github.com/aws/aws-nitro-enclaves-cli/tree/536dca352e130e23bb39b6227753c91ad702048d/blobs/aarch64) · [Release verifier](../../tee/RELEASE.md)

The CLI trims its text command line before constructing the EIF. The published file is 85 bytes, including a trailing newline. The accepted measured command line is its 84-byte ASCII contents after trimming. The release checks the exact kernel section, this command-line section and the contents of the two named bootstrap members. The parser requires the named files to occur exactly once in the first ramdisk as single-link regular files and checks the owner execute bit on `init`. It rejects another entry at either protected path, or below one, in the customer archive. The SHA and CRC stream theorem covers all bytes read during these additional checks. [Nitro CLI command-line loading](https://github.com/aws/aws-nitro-enclaves-cli/blob/536dca352e130e23bb39b6227753c91ad702048d/src/lib.rs) · [Ramdisk layout](https://github.com/aws/aws-nitro-enclaves-cli/blob/536dca352e130e23bb39b6227753c91ad702048d/enclave_build/src/ramfs_config.rs) · [Measurement theorem](../eif-measurement-stream/README.md)

Verus proves uniqueness, origin, regular-file status, the init execute check and equality of accepted size/digest records over any finite sequence of normalized members. The checker inspects the corresponding admission and storage operations in the Python reader. It verifies each published Git blob identifier, rebuilds a test EIF containing the four real boot inputs and small customer fixtures, and compares its measurements with an independent section projection. Eight changed images and four changes to the formal transition must be rejected. This uses the stated hashing and ordinary file/CPIO parsing semantics. [Formal transition](identity.rs) · [Checker](check.py) · [Receipt](evidence.json)

The selected profile records a public reference. Only a successful byte check on the signed image emits `eif_byte_measurements.bootstrap_components`. An operator can link that result to a trusted client session using the signed release digest. Boot identity alone establishes neither execution of these bytes nor Linux extraction, a hardware-enforced epoch boundary, restart behavior or disposal of memory. Other operator images may have different boot components.

For an offline replay, point the checker at the four files from the pinned upstream revision. No enclave or credentials are required.

```sh
source scripts/env.sh
python3 -B proof/eif-bootstrap-identity/check.py /path/to/aws-nitro-enclaves-cli/blobs/aarch64 --check
```
