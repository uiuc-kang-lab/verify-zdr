# Production ARM64 initialized-slice cleanup proof

The [HMAC caller theorem](hmac_entry.ml) proves both 64-byte pads zero on
normal return from the compiled function entry. It also proves restoration
of X19, X20, FP, LR and SP. The two native hash invocations must satisfy the
valid-domain, return and memory-frame premises detailed in the
[handoff](HANDOFF.md). Run
`python3 proof/native-wipe/check.py --fetch --hmac-entry-contract` to replay
all 13 required theorems. Its default output is `target/native-hmac-entry-contract/`.
Production discharge of the hash premises and the no-later-read trace
remain open. Default mode also requires the trace theorem.
The narrower `--caller-lemmas-only` mode replays the four helper/adapter
theorems and eight local caller lemmas into `target/native-wipe-lemmas/`.

For the Linux SHA256 resolver, adapter dispatch segments, concrete reset method
and adapter return frame, use `--hash-dispatch`. This mode also runs the caller
lemmas. Its default output is `target/native-hash-dispatch/`. The
[hash proof inventory](HANDOFF.md#linked-resolver-and-hash-proofs) gives each
theorem's entry conditions and the remaining native calls.

This checker targets `memory::clear_bytes` and the `Primitives::wipe` Noise
adapter in a freshly built **default** Linux ARM64 service. The helper is the
production safe Rust wrapper around `zeroize`; explicit initialized-slice
clearing in Noise, `SecretBuffer::clear`, and NSM entropy filling calls it.
`inline(never)` retains this real operation in both default and assurance builds.
No alternate wipe implementation or assumed Verus contract is introduced.

The [2026-11-27 evidence summary](../../assurance/evidence/native-wipe-2026-11-27.json)
records a successful fresh replay of all four theorems, independently validated
against the actual ELF, tools, sources and logs. It covers 36 of 614,360 executable
bytes in that artifact, leaving 1,708 function symbols uncovered. A supplemental
development mutation changed the asserted and supplied store instruction from
`STRB WZR` to `STRB W1`; byte binding succeeded and HOL rejected the resulting
false zeroing obligation. That mutation run is separate from fresh acceptance
of the original instructions.

The selected code consists of a 24-byte counted byte-store loop and a 12-byte
register-shuffling tail adapter. The strict ELF extractor requires their actual
source symbols, file-backed executable mappings, exact instructions and branch
destination. Ambiguous aliases, changed instructions and unsupported layouts
fail closed. Direct call-site listings are diagnostics; they do not prove
reachability, correct arguments or complete call/effect coverage.

## Certificate and limits

[`clear_bytes.ml`](clear_bytes.ml) uses the ARM semantics and HOL Light revision
already pinned by the [X25519 replay](../crypto-reuse/curves/README.md). It consumes
the instruction bytes extracted from the linked service. Successful acceptance
requires four closed theorems and HOL Light's axiom check:

- `CLEAR_BYTES_SUBROUTINE_CORRECT`: the initialized slice is zero on return,
  with the stated pointer/count results and memory/register frame.
- `CLEAR_BYTES_SUBROUTINE_SAFE`: modeled architectural data accesses stay
  inside the output slice, with no data reads; the event trace depends on the
  public address, length, code location and return address.
- `NOISE_WIPE_SUBROUTINE_CORRECT`: the actual Noise ABI adapter satisfies
  the corresponding memory-clearing contract through the helper.
- `NOISE_WIPE_SUBROUTINE_SAFE`: the corresponding modeled event-safety contract
  includes that adapter and its tail branch.

These claims require valid ABI inputs, a nonwrapping private writable slice,
immutable code disjoint from it, and execution following the modeled ARM
semantics without asynchronous interference. They concern normal return and
architectural memory. They do not cover speculative execution, physical
remanence, caches, every secret copy, unrelated stack/register contents, compiler
spills, panic, abort, signals, cancellation or platform disposal. `Zeroizing`
destructors, NSM spare-capacity clearing and the candidate AEAD adapter's own
wipe operation are separate implementations and retain their existing premises.
Caller preconditions and complete cleanup-path coverage remain unproved.

The HOL kernel, parser, source inliner, OCaml and native dependency toolchain,
ARM model, symbol/source association, compiler/linker and loader are explicit
trust assumptions. A theorem about these selected instructions is not a proof
of the full application or a verified Rust compiler.

## Reproduce

Activate the pinned Rust environment and the isolated OCaml environment described
in the [curve replay setup](../crypto-reuse/curves/README.md#run). It uses OCaml
4.14.2, `ocamlfind`, Camlp5, Zarith and GMP. Python 3.12 or later is required for
safe pinned-source extraction. The installed Rust toolchain must include the
`aarch64-unknown-linux-musl` target and offline Cargo dependencies.

```sh
source scripts/env.sh
python3 -m unittest discover -s proof/native-wipe -p 'test_*.py'
python3 proof/native-wipe/check.py --fetch \
  --tools /private/tmp/zdr-native-wipe-sources --output target/native-wipe
```

`--fetch` permits downloading the two hash-pinned upstream archives; omit it
for offline replay once they are present. The default tools directory is
`.tools/crypto-reuse/curves`, overridable with `ZDR_NATIVE_WIPE_TOOLS` or
`--tools`. Use a separate source directory for concurrent upstream replays:
both rebuild HOL products. No X25519 theorem replay is required for this proof.
For the workspace-local static GMP setup, pass `--gmp-archive /path/to/native/lib/libgmp.a`
or set `ZDR_NATIVE_WIPE_GMP_ARCHIVE` to that archive. The checker hashes it,
rejects a neighboring dynamic GMP library that could shadow it, and copies only
that archive into a fresh linker directory for proof subprocesses. This also works through the release
gate, which continues to reject ambient `LIBRARY_PATH` overrides.

Each run freshly builds the real service in a new Cargo target directory,
checks upstream source trees against their archives, cleans and rebuilds HOL's
kernel/parser, then compiles and runs the proof in a fresh output directory.
It binds repository proof/build inputs, actual ELF bytes, tools, upstream inputs,
generated proof products and logs before and after verification. The receipt
lists the selected instructions and every other function symbol as uncovered.
Native toolchain dependencies and the build environment remain trusted; these
hash inventories are not a hermetic-build proof.

The default per-proof-step timeout is 1,800 seconds, configurable with
`--timeout-seconds`; the fresh Cargo build has its existing 900-second timeout.
Proof subprocess groups are terminated on timeout or interruption. Resource
failure never counts as a proved or disproved theorem.

`target/native-wipe/receipt.json` records `passed: true` only after the complete
replay and unchanged-input checks. Replay removes stale success before checking;
failure during verification writes `passed: false`. There is no existing-artifact acceptance mode.
`--require-whole-program` deliberately fails: this 36-byte certificate cannot
satisfy a whole-service request. ARM64 release-gate hosts require the fresh
replay, and all hosts require the checker regression tests.

Every receipt belongs to its exact source/tool/artifact snapshot. It neither
refreshes the older arithmetic or crypto receipts nor combines coverage across
different executables. Requiring this check in the release gate does not bind its
certificate to a separately built EIF or prove all release dependencies; the
final artifact composition remains an application-proof obligation.
See the [full application proof checklist](../../assurance/APPLICATION-PROOF.md)
for the remaining composition, native effects, cryptography and release work.
