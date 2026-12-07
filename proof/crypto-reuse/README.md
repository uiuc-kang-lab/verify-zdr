# Reusing upstream cryptographic implementation proofs

This package pins and replays Intrinsic's published RustCrypto machine-code
proofs. The initial scope is the twelve `Sha2` theorems and four
`ChaCha20Poly1305` theorems at upstream commit
`8aa4609b671d14e960a83ad790b0373b8cac14a4`.
[`upstream.lock.json`](upstream.lock.json) pins the proof repository, machine
model, proof library, comparator, exporter, crate build settings, and exact
theorem lists. No production crypto dependency is changed by this checker.

The upstream theorems establish functional correctness and memory/calling
conditions of particular compiled wrappers on the modeled x86-64 machine.
They refer to the upstream fixed-address, `x86_64-unknown-none`, x86-64-v1
images, using Rust 1.98.1 and portable software backends. They do not by
themselves establish the same claim for our Linux process, ARM64 image,
different dependency versions, modified cleanup code, or higher-level service.
Those connections belong to the [adapter work](adapter/) and subsequent
service/executable refinement. [CURVES.md](CURVES.md) tracks the distinct
X25519 and P-384 coverage gaps.

## Recorded replay snapshot: 2026-11-27

| Replay | Recorded result | Scope |
| --- | --- | --- |
| ChaCha20-Poly1305 | Proof library and all four exact theorem/kernel comparisons passed; same-environment receipt verification passed | Pinned upstream x86-64 wrappers |
| ARM64 X25519 | Fresh HOL/native build and both correctness and memory/event-safety theorems passed | Pinned s2n-bignum ARM64 object; see [curves/](curves/) |
| SHA-2 | Incomplete: the library build was stopped at its 20 GiB process-tree footprint cap in SHA-512 refinement `Part52`; none of its twelve comparisons ran | No local suite acceptance |

The [durable historical summary](../../assurance/evidence/crypto-reuse-2026-11-27.json)
records receipt, checker, lock, log and configuration hashes. The complete local
receipts and logs were generated under `target/` and are not included in a fresh
clone. The summary preserves the observed results; it is neither a replacement
receipt nor evidence that later source/tool versions have passed. Reproduce the
checks below to establish a new accepted snapshot.

A separate fresh specification build and import audit compared 5,796 artifacts
from both SHA-2 and ChaCha20-Poly1305 closures with the replay trees: all matched,
with none missing. This is supplemental local evidence. It does not complete
the SHA-2 solution proof, reproduce isolated upstream CI, or connect either
implementation to the deployed service. No local extraction reproduction was
claimed. Production crypto dependencies remain unchanged.

## Reproduce

The explicit bootstrap downloads pinned sources and a checksum-verified Lean
4.34.0 distribution into `.tools/crypto-reuse`, then builds comparator and
its exporter. Reusing a cached distribution compares every file and link with
the authenticated archive and rejects extra files. Fresh archives and source
checkouts are staged atomically, so failed downloads or extraction leave no
partial installation. It does not modify the production dependency graph or global
Git configuration. It requires Git, Python 3.12 or newer, `curl`, and `zstd`:

```sh
python3 proof/crypto-reuse/bootstrap.py
```

Use `--directory` to choose a non-synced local directory if the checkout is
cloud-managed. On macOS, dataless cloud placeholders are rejected before being
read; they are not usable local Lean modules even when their apparent file size
matches the release. The bootstrap does not change cloud or host security
settings.

Add the bootstrap's printed `lean_bin` directory to `PATH`. Then run one suite
at a time, with one theorem per comparator invocation to limit export/replay
memory:

```sh
python3 proof/crypto-reuse/check.py \
  --upstream .tools/crypto-reuse/upstream \
  --comparator .tools/crypto-reuse/comparator \
  --suite Sha2 --per-theorem --output target/crypto-reuse-sha2

python3 proof/crypto-reuse/check.py \
  --upstream .tools/crypto-reuse/upstream \
  --comparator .tools/crypto-reuse/comparator \
  --suite ChaCha20Poly1305 --per-theorem --output target/crypto-reuse-chacha
```

`check.py` does not bootstrap or download tools. It requests
`LEAN_NUM_THREADS=2` by default and records the requested value; this is not a
hard CPU or memory limit. It disables Lake's
artifact downloads and directs cache files to the output directory unless
`LAKE_CACHE_DIR` is explicitly set. Existing local build artifacts are allowed:
the subsequent comparator exports the actual solution and replays it through
Lean's kernel. A cached library build alone is never sufficient evidence.
Kernel replay checks the solution against the **actual exported challenge**.
Correspondence of that challenge to the pinned source assumes faithful local
elaboration and intact compiled artifacts and Lake cache/trace state. Source
fingerprints and kernel acceptance do not independently authenticate the
provenance of reused challenge artifacts. This assumption is an explicit,
mandatory receipt limitation. A fresh isolated rebuild of the challenge and
its specification dependencies is not established by this local replay.
The checker sets `LAKE_ARTIFACT_CACHE=false`, but explicit upstream package
settings can still enable local artifact-cache writes. An empty
`LAKE_CACHE_DIR` selects a package-local cache rather than disabling these
writes. Allow disk space for both restored build files and cache artifacts.
Replay requires a POSIX host. Each proof step runs in its own process group;
timeout or interruption terminates that group, including proof children.

The upstream local comparator intentionally uses `fake-landrun.sh`. It is a
development check without upstream CI's sandboxed, separately isolated
statement build. The receipt records `mode: local-development-unsandboxed`.
The checker does not claim to have reproduced that authoritative CI procedure.

Pass `--reproduce-build` only when the pinned Rust compiler, x86-64 bare-metal
target, binutils, Make, C compiler, and initialized extraction dependencies are
available. This adds upstream's `ci/check-extraction.sh` for each suite. It
must rebuild, extract, and compare all generated files, and report the exact
successful byte comparison. Without it, the receipt concerns the already
checked-in extracted bytes; it makes no claim that the local compiler rebuilt
them. Uninitialized x86 extractor submodules are recorded with their Gitlink
commits in proof-only mode and rejected in reproduction mode.

Add `--verify-receipt` to the original command to check its existing successful
receipt against the current source, dependencies, tools, generated configs,
and logs. Use the same suite, partitioning, reproduction, and output options.
Keep the same `LEAN_NUM_THREADS` value and tool/cache environment.
This verifies local evidence integrity, not a signature or remote attestation.

## Evidence checks

For every requested suite, the checker requires:

1. The exact clean upstream/dependency Git commits, hashes of every tracked
   source file, the pinned compiler/profile configuration, and the expected
   comparator theorem and axiom configuration. Each checkout must be its
   repository root, and raw file bytes must match the committed Git blobs;
   index flags such as `assume-unchanged` cannot hide changed inputs.
2. A completed `lake build <Suite>.Proofs`. Building `<Suite>.Statements`
   cannot replace this step: upstream's statements deliberately contain
   `sorry` proofs and suppress those warnings.
3. Comparator export of both statement and solution for every expected
   theorem, Lean kernel acceptance, comparator success, and exit status zero.
   The only permitted axioms are `propext`, `Quot.sound`, and
   `Classical.choice`. The comparator checks the exported theorem statement
   and dependencies, rejects other axioms, and replays the solution in the
   kernel. Success text without these completed steps is rejected.
4. Unchanged source/tool fingerprints at the end of the run. Lean and Lake
   executable versions/hashes, Lean shared-library hashes, native comparator
   and exporter hashes, commands, statuses, and log hashes are retained.

With `--per-theorem`, configs are derived by changing only the locked
`theorem_names` list to successive singleton lists. Every config is hashed;
the complete suite requires an exact partition of all original theorem names,
with unchanged challenge, solution, and axiom settings. Omitted or duplicated
theorems do not produce a full-suite receipt.

A fresh run removes any stale success receipt. A failure produces
`partial-report.json` with the incomplete status and attempted check evidence;
it never produces `check-receipt.json`. Successful individual stages in a
partial report must not be reported as a completed suite. Unit-test fixtures
are temporary, synthetic checker inputs, never proof evidence:

```sh
python3 -m unittest discover -s proof/crypto-reuse -p 'test_*.py' -v
```

## Receipt format

The successful schema is `zdr.crypto-reuse-replay.v1`. Top-level fields are
strict: `kind: unsigned-local-check`, `status: pass`,
`scope: upstream-wrapper-only`, `mode: local-development-unsandboxed`, and
`deployed_service_authorized: false`, plus explicit limitations, `inputs`,
`checks`, and elapsed `seconds`. Additional claim fields are rejected.

`inputs` records the lock/checker hashes, architecture/profile, selected suites,
whether build reproduction and theorem partitioning were requested, repository
commits and source hashes, dependency/submodule state, tool identities,
comparator configurations, and resource setting. Each check records the suite,
stage, working directory, exact argument vector, exit status, log path/hash,
and elapsed time. Comparator stages additionally record their theorem list,
partition index, and generated config path/hash. In reproduction mode the plan
also requires extraction stages. The checker reconstructs this exact plan
from current pinned inputs when validating an existing receipt.

The format is deliberately an unsigned local audit record. It binds what was
run to the recorded snapshot under the local host/tool assumptions; it does
not authenticate a third party's JSON, certify our deployed artifact, prove
cryptographic hardness, prove complete erasure, or establish the full
computational service theorem.

## Upstream references

- [Pinned RustCrypto proof repository](https://github.com/intrinsic-technologies/rustcrypto-fv/tree/8aa4609b671d14e960a83ad790b0373b8cac14a4)
- [SHA-2 theorem hypotheses and build profile](https://github.com/intrinsic-technologies/rustcrypto-fv/blob/8aa4609b671d14e960a83ad790b0373b8cac14a4/Sha2/README.md)
- [ChaCha20-Poly1305 theorem hypotheses and build profile](https://github.com/intrinsic-technologies/rustcrypto-fv/blob/8aa4609b671d14e960a83ad790b0373b8cac14a4/ChaCha20Poly1305/README.md)
- [Pinned comparator implementation](https://github.com/leanprover/comparator/tree/d03acab154d269c06e60e4de7e4cc85deebff94b)
