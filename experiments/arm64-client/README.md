# Linux ARM64 Nitro client

The newer software candidate is the 5,138,936-byte Linux musl client built from
`984584d05b04b3012ecb52ed03c71751a395fee9`. Its SHA-256 is
`4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`.
It contains the checked certificate scalar and public-coordinate checks,
prompt reader, and response writer. The profile also records the earlier
prompt-reader build. [ELF profiles](profiles.json)

A rebuild from an empty Cargo target and a new compiler working directory
reproduced every byte of the newer client. One of the intermediate OpenSSL
archive’s 993 object files differed. Its version-information object records the
compiler wrapper pathname, which changed in the rebuild. The section payloads
that changed were its compiler-flags string and symbol table. The profile
records both archive digests and the common final executable digest.

For each client the checker authenticates the whole file, executable segments,
18 named Rust and OpenSSL functions, and seven direct ARM64 branch sites. Two
sites connect the production signature verifier through the Rust OpenSSL wrapper
to `ECDSA_do_verify`. The vendored OpenSSL SHA-384 provider selects
`SHA384_Update`, which calls `sha512_block_data_order` at two sites. The
separate `SHA512_Update` routine also calls that dispatcher at two sites.
`SHA384_Final` branches directly to `SHA512_Final`. Both images are
fixed-address executables without an interpreter or a required shared object.

The signed certificate and COSE tests from the newer source also ran under
QEMU against the target build of OpenSSL. All 22 selected tests passed,
including verification of the historical AWS attestation document and rejection
of invalid points and signature scalars. The profile records the test executable
digest and case names. The production executable and test executable have
separate digests.

On the newer candidate, the linked P-384 curve choice and ECDSA key/group method
dispatch now have a separate check. The production method accepted all six
historical AWS certificate and COSE signature inputs along the expected native
route. Provider configuration, group arithmetic and the complete hash still
have separate obligations. [P-384 dispatch and signed fixtures](../../proof/client-p384/README.md) The
compiled OpenSSL provider-module directory includes the Cargo target path.
Release approval and trusted distribution of the client are deployment inputs.

## Inspect or rebuild

On Linux, the checker uses GNU `readelf`. The optional QEMU check runs the
client's ordinary command-line failure path and compares its exit status,
stdout and stderr.

```sh
python3 experiments/arm64-client/check.py /path/to/nitro-client --qemu qemu-aarch64
python3 experiments/arm64-client/check_regressions.py /path/to/nitro-client
```

For a rebuild, prepare the recorded source checkout with its pinned Rust
toolchain, ARM64 musl target, and offline Cargo dependencies. Use the
documented Debian Clang, Linux UAPI headers and ARM64 musl development
package in the profile. Extract the musl package with `dpkg-deb -x` into a
separate sysroot. The build uses Rust's bundled musl runtime and the locked
vendored OpenSSL. The following command selects the recorded Cargo target
path in a clean Linux build environment. Supply a new work directory.

```sh
CARGO_TARGET_DIR=/tmp/zdr-client-arm64/target \
  experiments/arm64-client/build.sh /path/to/recorded-checkout /path/to/musl-sysroot /tmp/client-build
python3 experiments/arm64-client/check.py \
  /tmp/zdr-client-arm64/target/aarch64-unknown-linux-musl/release/nitro-client
```
