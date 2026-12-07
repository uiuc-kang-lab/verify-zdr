# Historical native Linux validation and current reproduction

The recorded native AArch64 Linux validation passed on Ubuntu 24.04, kernel
6.8.0-147-generic, glibc 2.39, with 4,096-byte pages. The run used an ARM64
Linux guest on Apple Virtualization.framework and exact committed source
`5873bd8f228532234f03d6670b79dfc4a45c6c9c`. Compact reports and the
source/build/run identities are in [`validation/linux-aarch64`](../validation/linux-aarch64/).
This is native Linux execution evidence, not a TEE run. Native x86-64 execution,
ARM64 kernels with 64 KiB pages, and enclave loading/attestation remain untested.

The counts and numerical results below describe that historical commit, before
the later decoder, tokenizer and service-proof integrations. They are not current
release totals or execution evidence for the latest code. The current host
runner can reproduce its own source-scoped evidence; the full service gate and
Nitro acceptance have separate [release requirements](../tee/RELEASE.md).

The run passed 70 Rust tests, 80 Verus proof obligations, all
22 proof mutations, 21 borrow-checker rejection cases, and
9 real-model request histories. Standard reference logits passed at all
240 tested positions (maximum absolute error
`0.00019264221`). A full 2,048-token run compared every vocabulary
entry at 10 selected positions, with maximum absolute error
`0.00047588348`; all selected top tokens matched. Autonomous
generation, tokenizer parity, and 4 standalone embedded text cases passed.
The Linux ELF gate confirmed the exact embedded weight bytes lie only in
readable, non-writable, non-executable LOAD mappings. See the JSON reports for
tolerances, inputs, memory/timing measurements, and the exact executable hash.

The original embedded report's child RSS is a launch-inclusive high-water mark:
a forked child can inherit the Python reference process's prior memory peak.
The supplemental [clean-launch report](../validation/linux-aarch64/clean-launch.json)
and its [captured measurement script](../validation/linux-aarch64/measure-clean-launch.py)
run the same hashed executable from a lightweight Python parent, rechecks all four text outputs, and measures each
child with Linux `wait4`. Its maximum peak RSS is 1,667,104,768 bytes (1.553 GiB).
This is an observed process peak for these public fixtures, not a bound on every
request or an enclave service's complete memory requirement.

Run `scripts/check-linux.sh` on each intended native Linux architecture: x86-64
and AArch64. The script refuses to run on macOS, does not rent machines, and uses
only public test messages. Allow at least 8 GiB RAM and 20 GiB free disk as a
conservative validation-host budget; these are provisioning estimates, not
measured minimum requirements. The reference Python model and linker require
more resources than the final inference process.

From a fresh checkout, install a C compiler/linker, curl, unzip, tar, and Python
3.12 with venv support, then prepare the pinned dependencies:

```sh
./scripts/bootstrap.sh
python3.12 -m venv .tools/reference
.tools/reference/bin/python -m pip install -r scripts/reference-requirements.txt
.tools/reference/bin/python scripts/prepare-qwen.py
./scripts/check-linux.sh
```

The checked-in tokenizer tables are already the inputs to the build; regeneration
is optional. Package installation and checkpoint preparation require network
access. The validation run uses the prepared assets and builds Cargo offline.
Run from a stable source tree: the manifest gate rejects source changes between
the beginning and end of compilation. Do not copy macOS `.tools` or `target`
directories to Linux; bootstrap native tools and rebuild instead.

The Linux runner performs Rust tests, cache-view borrow-checker rejection tests,
Verus checks and proof-regression checks,
tokenizer parity, full-logit comparisons, autonomous generation, the full
2,048-token context test, and the standalone embedded text comparison. It then
writes a success receipt and report hashes under
`target/linux-validation/<architecture>/`. A previous success receipt is removed
before work begins, and a new receipt appears only after every command succeeds.
Keep those files alongside the exact tested executable. The checked-in Linux
reports identify the exact tested source; later changes need a corresponding
validation run. macOS reports do not substitute for Linux evidence.

## Build manifest

`scripts/build-embedded.sh` now records:

- hashes of runtime, build, test, and model sources, actual local dependency
  sources (including the path-based `vstd`), plus Cargo configuration;
- the pinned model revision, checkpoint file hashes from its lock, checked
  tokenizer table hashes, and packed-weight/object hashes;
- Rust/Cargo/C compiler versions, explicit build command argument vectors,
  relevant compiler environment overrides, and host information;
- the final executable size and SHA-256 digest.

The result is `target/embedded/deployment-manifest.json`. Sources, tables,
configuration and weight objects are rechecked after compilation. The packed
weight conversion already checks lossless BF16-to-FP32 roundtripping against the
validated model. A Linux finalization additionally parses the actual ELF and
requires the `.qwen_weights` bytes to have the expected length and digest, an
allocated read-only non-executable section, and matching read-only non-executable
`PT_LOAD` segments. Any writable/executable segment overlapping the pages of
those file bytes or virtual addresses is rejected, using the validation host's
page size. Linux builds place the weight section after `.rodata` and request
`-z separate-code`; a section's read-only flags alone do not determine its LOAD
segment permissions. The checker has synthetic malformed/unsafe ELF
regression fixtures in `scripts/test-build-manifest.py`.

You can repeat the ELF check independently after a build:

```sh
.tools/reference/bin/python scripts/build_manifest.py check-elf
```

This manifest is an unsigned local build record. It identifies what was built;
it does not prove that a compiler is correct, that two builds are byte-identical,
or that the program runs inside a TEE. Its ELF inspection is static loader
evidence, not an observation of live process mappings. The OS, loader and
compiler remain explicit assumptions. The separate TEE service binds executable,
model and service configuration to an attested deployment identity and implements
encrypted transport with a checked output policy. Actual measurement/runtime
correspondence remains a deployment obligation. The encrypted session does not
provide an external client identity or tenant authorization policy.
The stdin/stdout demo deliberately remains a host validation adapter.

## Local Apple Silicon reproduction

`scripts/check-local-linux.sh` runs the Linux check in a native AArch64 guest
using [Lima's VZ driver](https://lima-vm.io/docs/config/vmtype/vz/) and Apple's
Virtualization.framework. It does not use cross-architecture emulation. Prepare
the host Python environment and public Qwen assets as above, then run:

```sh
./scripts/check-local-linux.sh prepare
./scripts/check-local-linux.sh stage "$(git rev-parse HEAD)"
./scripts/check-local-linux.sh start
./scripts/check-local-linux.sh test
./scripts/check-local-linux.sh status
```

`prepare` downloads the official relocatable binaries and image into `.tools`,
verifies their SHA-256 digests, and writes the VM configuration. It does not boot
the guest. `stage` requires a full commit hash and a stopped guest, then archives
exactly that commit. The source archive and every extracted source file are
hashed before use; uncommitted host edits are excluded. `test` installs native
Linux dependencies inside the guest, runs the complete Linux suite, exports
results, and stops the guest on success or failure. `stop` also stops it manually.
No runtime or package is installed system-wide on the Mac.

The pinned artifacts are:

| Artifact | SHA-256 |
| --- | --- |
| [Lima 2.3.0 Darwin ARM64](https://github.com/lima-vm/lima/releases/download/v2.3.0/lima-2.3.0-Darwin-arm64.tar.gz) | `b7af444bd8f91d3c307477e562f2cf3bd7595d62b9429185e4fa841563578cfc` |
| [Ubuntu 24.04 ARM64, 20261017](https://cloud-images.ubuntu.com/releases/noble/release-20261017/ubuntu-24.04-server-cloudimg-arm64.img) | `50e24e1fb79e89116e939d90aa7738f7af48c442fa1bc2510131e0b39c50348e` |

The VM has two CPUs, 6 GiB RAM, a 16 GiB sparse disk, and 2 GiB swap used only
for public test fixtures. Initial preparation requires 20 GiB host free space;
starting an existing guest or running tests requires 8 GiB. A background disk
guard stops this VM if host free space drops below 4 GiB. These are practical
validation limits, not enclave memory requirements. Existing public checkpoint
and FP32 weight files are shared read-only to avoid duplicating them. The source
snapshot is also read-only; the guest builds in its own filesystem. Only the
dedicated `target/linux-vm-export` directory is writable from the guest. Host
home directories, SSH agents, and existing SSH public keys are not shared.

Exports include the complete suite log, proof-regression logs, individual JSON
reports, the exact source archive, the Linux executable, and `vm-receipt.json`.
The receipt identifies the source commit/archive, helper, requested and actual
VM configuration, Lima archive, Ubuntu image, guest kernel/page size, executable,
and validation reports by hash. An old success receipt is cleared before each
run. The copied sources are rechecked after validation; the sole allowed change
is `validation/embedded-reference.json`, an output intentionally regenerated by
the embedded checker and separately hashed in the receipt. Generated VM disks,
keys, toolchains, and the large executable remain ignored local artifacts.

A native Linux guest on this Mac is not a TEE. It supplies Linux execution and
static ELF evidence under this kernel, compiler, and page size. Other native
architectures, ARM64 kernels with different page sizes, actual enclave loading,
and attestation require separate runs.
