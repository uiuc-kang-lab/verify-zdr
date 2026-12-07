# Local NSM response-buffer patch

This directory contains the source required to build crates.io
`aws-nitro-enclaves-nsm-api` **0.4.0**, with its upstream Apache-2.0 `LICENSE`,
`NOTICE`, package metadata, README and changelog preserved. `UPSTREAM.json`
records the exact downloaded `.crate` SHA-256 and every copied upstream file's
original hash. Documentation images, development Dockerfiles and upstream test
scripts are omitted; they are not build inputs. `Cargo.toml.orig` is the unchanged
upstream source manifest, retained for provenance, not used for this build.

Only the following production changes are applied:

1. `Cargo.toml` adds the already locked `zeroize = 1.8.2` allocation support.
2. `src/driver/mod.rs` imports `Zeroizing` and replaces the 12 KiB stack
   `cbor_response` array with a fixed `Zeroizing<Vec<u8>>` allocation. The ioctl
   receives its mutable slice. The allocation never grows and is wiped when the
   function exits normally, whether ioctl/CBOR decoding succeeds or fails.

The API types, ioctl layout/request, error handling and descriptor management
remain upstream code. A unit test demonstrates that wiping the raw CBOR response
leaves the returned, separately owned decoded entropy valid; the Nitro adapter
then wipes that decoded entropy after copying it to the requesting RNG buffer.
No test needs an NSM device or performs a reboot.

The original raw buffer could retain `GetRandom` entropy in the worker's stack
after decoding. Wiping only the decoded `Response::GetRandom` vector did not
clear it. This patch closes that specific residue path. It does not establish
erasure on process abort, of kernel/device memory, or of compiler-created
temporaries. The one-request enclave lifecycle remains mandatory, and this
small local fork must be reviewed alongside dependency updates.
