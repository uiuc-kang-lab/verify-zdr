# ARM64 X25519 upstream proof replay

`check.py` verifies pinned upstream sources, rebuilds HOL Light's module, compiles
the complete upstream ARM64 byte-oriented X25519 proof, runs it, and requires
both the correctness and memory/event-safety theorems in the completed output.
The upstream footer also checks HOL Light's axioms. A failed run writes a receipt
with `passed: false`; it never supplies production assurance credit. Clang is
explicitly targeted at `aarch64-unknown-linux-gnu`, so the replay uses a Linux
ELF object even on a macOS proof-checking host.

The HOL Light revision in `lock.json` is the revision selected by the pinned
s2n-bignum CI action. The requested toolchain uses OCaml 4.14.2, within HOL Light's
supported versions, rather than the OCaml 5 switch selected by that CI job.
HOL Light's compiled-module mode additionally trusts its source-inlining tool.

## Recorded replay snapshot: 2026-11-27

A fresh full checker run passed, followed by independent validation of its
receipt, source inventories, tools, object, executable and logs. It checked
`CURVE25519_X25519_BYTE_SUBROUTINE_CORRECT` and
`CURVE25519_X25519_BYTE_SUBROUTINE_SAFE`, including the upstream axiom footer.
The completed native theorem replay took 1,094.186 seconds; the full checker
took 3,930.154 seconds, including its coordinated scheduling pause.

The [durable historical summary](../../../assurance/evidence/crypto-reuse-2026-11-27.json)
records the receipt and artifact hashes. Full local evidence was archived under
`target/crypto-reuse-curves/full-native-stack-64MiB/`; that generated directory
is not shipped in a fresh clone. The summary is not a new acceptance receipt
and does not validate later source/tool versions. The production X25519 backend
is still Dalek; no s2n object is linked into the service by this replay.

## Run

Activate an OCaml environment containing `ocamlfind`, `camlp5`, `zarith`,
`camlp-streams`, and `ledit`, then run with Python 3.12 or later:

```sh
python3 proof/crypto-reuse/curves/check.py --fetch
```

The OCaml 4.14 native proof executable uses the operating system's stack;
`OCAMLRUNPARAM=l=...` changes the bytecode stack and does not raise this native
limit. An earlier local attempt reached algebraic proof work but failed with
`Fatal error: exception Stack overflow` under an 8,372,224-byte soft stack limit.
Its receipt correctly records `passed: false`.
[OCaml 4.14 runtime parameters](https://ocaml.org/manual/4.14/runtime.html)

A bounded retry can raise only the calling process's soft stack limit and let
its children inherit it. On the local macOS host, the existing hard limit is
67,092,480 bytes (65,520 KiB, approximately 64 MiB), so the command is:

```sh
(
  ulimit -S -s 65520
  python3 proof/crypto-reuse/curves/check.py --fetch \
    --tools /private/tmp/zdr-curves-sources --output /private/tmp/zdr-curves-results \
    --timeout-seconds 7200
)
```

This changes no global or hard limit. On another host, inspect `ulimit -H -s`
and choose a bounded soft limit it permits. The completed full run used this
67,092,480-byte soft limit and a 7,200-second per-step timeout. That is an
observed successful configuration, not a universal resource requirement.
A diagnostic run of an already built executable cannot replace the complete
checker run. Preserve the invocation and measured stack/resource limits beside
the final receipt; the receipt and logs determine whether that run succeeded.

Use a directory outside any cloud-synchronized workspace for source builds and
the OPAM root. A fresh switch avoids absolute paths into the workspace's
compiler installation. First provide GMP and pkgconf using the prerequisites
below (or already installed system packages):

```sh
export OPAMROOT=/private/tmp/zdr-curves-opam
opam init --bare --no-setup --yes
opam switch create zdr-curves ocaml-base-compiler.4.14.2 --no-depexts --jobs=2 --yes
opam install ocamlfind.1.9.8 camlp5.8.02.01 zarith.1.12 ledit.2.07 \
  --no-depexts --jobs=1 --yes
eval "$(opam env --switch=zdr-curves --set-switch)"
python3 proof/crypto-reuse/curves/check.py --fetch \
  --tools /private/tmp/zdr-curves-sources --output /private/tmp/zdr-curves-results
```

For the exact successfully installed package set, replace the two switch/package
commands with the committed export (which includes package source metadata):

```sh
opam switch import proof/crypto-reuse/curves/opam-switch.export \
  --switch=zdr-curves --no-depexts --jobs=1 --yes
```

`--prepare-only` downloads/checks source archives without running any theorem
and deliberately produces no proof receipt. `--tools` and `--output` choose
isolated cache/output directories. Archives are SHA-256 checked, and all
original files are compared against those archives before and after proof
replay. Only the exact named HOL build products and the selected X25519/inversion
target products are allowed alongside them. Extra source files, compiled modules,
directories and symlink redirects are rejected so they cannot shadow pinned
dependencies. Receipts record the complete original-file hash inventory and
the permitted generated artifacts found before and after the build. Generated
hashes alone are not proof provenance: HOL's kernel/parser and the selected
proof executable are rebuilt. Changes to the checker or lock during a run
prevent a passing receipt.

Each build/replay step has a one-hour timeout. Use `--timeout-seconds 7200` to
allow two hours per step on a slower proof host. A timeout or interruption
terminates that step's process group, including descendants, and leaves a
failed receipt. HOL's cached compiled modules are cleaned before rebuilding.
The timeout and failed-receipt checks can be exercised without a proof toolchain
with `python3 proof/crypto-reuse/curves/test_check.py`.

## Workspace-local prerequisites

The local setup uses these source builds, with no global package installation:

| Component | Source | SHA-256 |
| --- | --- | --- |
| OPAM 2.6.1 (macOS ARM64) | `https://github.com/ocaml/opam/releases/download/2.6.1/opam-2.6.1-arm64-macos` | `3e7f67bda3ba0bf72f597917b17dc337ed5a1bd48224df8b747bb35ce05c569e` |
| GMP 6.3.0 | `https://ftp.gnu.org/gnu/gmp/gmp-6.3.0.tar.xz` | `a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898` |
| pkgconf 2.5.1 | `https://distfiles.ariadne.space/pkgconf/pkgconf-2.5.1.tar.xz` | `cd05c9589b9f86ecf044c10a2269822bc9eb001eced2582cfffd658b0a50c243` |

Both use `./configure --prefix=<tools>/native --disable-shared --enable-static`,
then `make -j4` and `make install`. Set `C_INCLUDE_PATH` to `native/include`,
`LIBRARY_PATH` to `native/lib` and `PKG_CONFIG_PATH` to `native/lib/pkgconfig`.
The initial workspace attempt used `ocaml-system.4.14.2` and requested
`ocamlfind.1.9.8 camlp5.8.02.01 zarith.1.12 ledit.2.07`; the fresh-switch recipe
above builds its own compiler. Serial package builds avoid an observed Camlp5
parallel-build dependency race involving `odyl.cmxa`.
`--no-depexts` avoids system-package probing/installation; actual OPAM configure
checks still run against the local libraries. This flag does not disable a
sandbox or an OS security control.

## Earlier local attempts

Earlier setup attempts encountered a macOS code-signature termination, a Camlp5
parallel-build race, cloud-evicted (`dataless`) workspace files and insufficient
disk space. Fresh OCaml 4.14.2 and native dependencies were then built outside
the synchronized workspace, without changing global security settings. The
package set is preserved in `opam-switch.export`.

The first HOL build was interrupted before theorem execution while source
shadowing checks were hardened. A subsequent full run reached the native stack
overflow described above. A diagnostic execution with the larger existing
stack limit succeeded, then a **new complete checker run** cleaned and rebuilt
HOL and the proof executable and passed both theorems. Its full-run receipt is
the accepted snapshot described above. Earlier failed receipts and diagnostic
logs remain separate; none receives acceptance credit from the later success.

## Meaning of success

A successful receipt establishes that the pinned upstream theorem was checked
locally for the object built by that replay. The receipt records that object's
hash, the two theorem names, source revisions, tool hashes and log hashes.
It does **not** establish that the object is linked into the service, that a
Rust/FFI caller satisfies its preconditions, that its temporary stack/registers
are erased, or that the service's computational security theorem is complete.
See [the curve evidence inventory](../CURVES.md) for those integration tasks.
