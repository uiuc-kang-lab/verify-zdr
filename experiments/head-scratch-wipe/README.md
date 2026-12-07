# Clearing the normalized attention-head scratch

The opt-in ARM64 ELF with SHA-256 `dc187634b254e1e3d3149f54e142002e55b02b5be9451c4b62937cf2cd4b8305` overwrites the 512-byte RMSNorm result after each normally completed query or key head. At the normal return of the linked head helper, all 512 bytes of its final head scratch are zero. The preceding direct K/V candidate, `46d3c77d…`, has separate evidence that 480 bytes of its final normalized key head remain in the decoder frame through ordinary return. [Native write checker](check_writes.py) · [Evidence](evidence.json) · [Earlier image and residual](../direct-kv/HEAD-SCRATCH.md)

The new source tree is `4e22df1331d193623c090ffdf7d45b6205e1f36e`. Its only additional source change writes a zero array through an opaque reference to the existing 128-float normalization buffer after the last use by the rotary transform. The existing Verus specification models `black_box` as returning its input. The strict crate run verified 422 obligations and reported zero errors. Moving the clear before the rotary transform failed the production function's proof. [Source patch](clear-head.patch) · [Strict source and mutation checks](check_source.py)

## What the machine writes

The rebuilt decoder uses a 224-byte local frame and calls a separate 620-byte `head_norm_rope` routine at `0xb3a7d8`. The BF16 query call at `0xb3dff4` passes 2,048 words. The key call at `0xb3e034` passes 1,024. For a valid position from 0 through 2,047, these lengths drive 16 and eight iterations, respectively. The helper allocates 656 bytes. Its 128-word normalization result occupies bytes 32 through 543 relative to its active SP. The linked normalization call uses that exact address as X3. Its candidate-specific replay follows 2,922 instructions, checks the BF16 result and write footprint, and verifies restoration of the nonvolatile registers and return address. [Machine bindings](layout.json) · [Normal path and frame](check_writes.py)

After the final rotary read, the machine spills and reloads the same pointer just above the scratch. Its 16 vector-pair stores at `0xb3a9bc` through `0xb3a9f8` write 32 zero bytes each. Their destinations partition the exact 512-byte result. The checker follows both loop back edges and proves that every normal path from RMSNorm return to the next head or the helper's return passes through the stores. The epilogue reads the saved registers and releases the frame. The checks require ordinary immutable mapped code, a valid aligned stack, nonwrapping separated model, table, output, descriptor and stack allocations, stable supported floating-point control and a successful call. This store proof ends at the helper's architectural return. The terminal stack analysis follows the same allocation through the last decoder return and public chat cleanup. [Later stack state](SESSION-LIFETIME.md)

Four native mutations exercise a duplicate pair-store, an all-ones store value, a shifted destination pointer and a branch bypassing the wipe. A separate range proof checks arbitrary aligned stack placement and all legal rotary-table indices. [Native controls and exact source/ELF hashes](evidence.json)

## Numerical and release scope

The complete native BF16 step and the per-head scratch overwrite are now qualified together on this exact ELF. A normally successful step returns 151,936 source-model logits, appends 57,344 raw K/V words in order, preserves the raw prior prefix, advances the position once and resets the pending layer. Each of its 672 completed heads overwrites its own 512-byte normalization scratch. The terminal stack proof identifies the later contents of this allocation at the normal public chat return. Erasure of other copies and operator deployment approval remain open. The prior direct candidate retains its separate evidence. [Complete step and assumptions](COMPLETE-STEP.md) · [Current result](step-value-evidence.json) · [Previous candidate](../direct-kv/COMPLETE-STEP.md)

Both QEMU CPU profiles executed consecutive public decoder calls for tokens 17 and 151,935 on the pinned 1,192,099,840-byte BF16 checkpoint. A weights-only calculation matched every raw cache and logit word. A third call at full capacity preserved the published words. The cache sizes after the successful calls were 57,344 and 114,688 words, with 151,936 logits each. [Checkpoint fixture](vectors.py) · [Results](evidence.json)

## Replay

Reconstruct into a fresh directory with the pinned repository toolchain and Python dependencies used by the preceding numerical proof. Rust panic locations include source paths. The recorded build used `/tmp/zdr-head-scrub/source` and a clean target directory.

```sh
source scripts/env.sh
experiments/head-scratch-wipe/prepare.sh /tmp/zdr-head-scrub/source
python3 experiments/head-scratch-wipe/check_source.py /tmp/zdr-head-scrub/source --controls
export CARGO_TARGET_DIR=/tmp/zdr-head-scrub/target
export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER="$(rustc --print sysroot)/lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld"
export CC_aarch64_unknown_linux_musl=clang
(cd /tmp/zdr-head-scrub/source && cargo build --manifest-path tee/Cargo.toml \
  --release --offline --locked --jobs 1 --target aarch64-unknown-linux-musl \
  -p confined-nitro --no-default-features --features service --bin nitro-service)
elf="$CARGO_TARGET_DIR/aarch64-unknown-linux-musl/release/nitro-service"
python3 experiments/head-scratch-wipe/check_writes.py "$elf" --controls
python3 experiments/head-scratch-wipe/compare_text.py "$earlier_direct_elf" "$elf"
OPENBLAS_NUM_THREADS=1 python3 experiments/head-scratch-wipe/vectors.py "$elf" "$weights" --clang clang --lld ld.lld --qemu qemu-aarch64
```
