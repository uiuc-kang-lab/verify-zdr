# Embedded-model integration

The safe inference library accepts native FP32 slices, little-endian FP32 bytes,
or original BF16 bytes. Byte-backed storage reads scalar values without alignment
casts or a second model-sized allocation. BF16 reads expand exactly to FP32;
all arithmetic, activations, and KV state remain FP32. Constructors validate
length, not authenticity or finiteness. Packaging authenticates the pinned
weight file and rejects any value whose low 16 FP32 bits are nonzero.

## Packaging and trust boundary

`./scripts/build-embedded.sh` creates `target/embedded/qwen-embedded` and a
manifest containing checkpoint, stored-weight, expanded-weight, and executable
hashes. It embeds 1,192,099,840 bytes of weights and the tokenizer tables. The
original checkpoint already uses BF16: every value is checked for a bit-exact
round trip during packing. No further numerical quantization is performed.

The linker adapter in `deployment/embedded.rs` sits outside the safe `no_std`
core. Its one unsafe operation borrows an immutable external symbol whose length
and initialization are guaranteed by the checked assembly/linking step. The
compiler/linker/loader and correct object provenance are explicit assumptions.
On macOS the model resides in `__DATA_CONST` with the loader's read-only flag;
on ELF it is a dedicated allocated read-only section placed after `.rodata`.
The artifact manifest is build evidence, not remote attestation. The TEE service
separately binds the actual executable, model and security-relevant configuration
through its attested deployment identity; that binding depends on the loader,
measured image and trusted client policy. See [service composition](service-composition.md).

The host executable accepts one UTF8 user message of at most 16 KiB on stdin,
an optional generated-token limit as its first argument, and writes text on
stdout. It uses the non-thinking single-turn template, allocates a 2,048-token
cache, and runs inference on a worker configured with a 512 KiB stack. It is a
development adapter, not an enclave transport or a physical-erasure demonstration.
Its immutable input string remains host-owned. Core request buffers are cleared
logically; the response is explicitly returned to the caller.

## Validation and platform scope

The historical `validation/embedded-reference.json` artifact was linked and
executed on macOS ARM64. Four complete text responses matched Transformers
exactly, including Japanese, emoji and EOS handling. The measured maximum child
RSS was 1,666,334,720 bytes (about 1.55 GiB). All cases ran
on the configured 512 KiB stack, which is a tested stack budget, not a measured
high-water mark. See `validation/embedded-reference.json`.

The first 2.38 GB FP32 image linked but failed at macOS loader startup. Lossless
BF16 storage brought that executable to 1,206,113,808 bytes. A later native Linux
AArch64 run at commit `5873bd8` linked and executed the embedded host application;
see [its source-scoped evidence](linux-validation.md). Current service ARM64 and
x86-64 Linux cross-build evidence is distinct from native execution and actual
Nitro validation. The ELF placement
script avoids moving ordinary dependency data beyond x86-64 relative addressing
ranges. Validate the actual linked artifact on every deployment target.

## Reproduction

After Rust bootstrap, reference Python dependencies, and checkpoint conversion:

```sh
./scripts/build-embedded.sh
printf 'Name two planets.' | target/embedded/qwen-embedded 8
.tools/reference/bin/python scripts/check-embedded.py
```

Weights, object files, and executables remain ignored under `.tools/` and
`target/`. Model-derived tokenizer tables retain the upstream license in
`models/LICENSE-QWEN`. Build scripts are portable recipes, not a claim that
binaries are identical across compiler/linker versions or operating systems.

`scripts/qwen_provenance.py` verifies actual snapshot hashes and the converted
FP32 digest, and records the tested executable and source fingerprints. Reusing
reference outputs also checks their input/settings, package versions and
reference-generator source. These checks assume local files are unchanged
between hashing and use. The current numerical, generation, full-context and
embedded tests use preflight checks.

The decoder stores K/V bit patterns through the verified `LayeredCache`;
the checked generation loop writes token output with its own prefix/zero-tail
invariant. The host partitions its cache/output allocation
using `qwen3::workspace_plan` and calls `text::chat_bounded` with fixed input,
prompt-token and response-byte limits. The storage contracts transfer to those
calls. The actual decoder and checked text orchestration now have conditional
source proofs; the linker/loader and host I/O adapter remain trusted integration
boundaries. See [service composition](service-composition.md) for the current
proof chain and [request contract](request-contract.md) for its release scope.

The build additionally emits `target/embedded/deployment-manifest.json`, checking
input stability across compilation and recording source/dependency bytes,
model/tokenizer identity, configuration, toolchain versions, actual command
arguments and executable digest. Native Linux builds must pass a static ELF
section/segment permission check. See [linux-validation.md](linux-validation.md).
