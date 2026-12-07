# Numerical SHA-256 at the model loader's digest call

On both recorded AArch64 service images, the instruction at `0xb0bb88` calls the same 356-byte RustCrypto `Digest::digest` implementation at `0xb07e10`. It reads the slice at X1 with byte length X2 and writes the digest to the original X0 destination. The two local ELF symbol suffixes differ. The checker binds each name, whole ELF, function body, compression and libc callees, and the 32-byte initialization vector at `0x202d18`.

`OWNED_LOADER_PRODUCTION_RESULT` proves that the routine returns to the loader at `0xb0bb8c`, restores SP and writes the reference SHA-256 of **any** 1,192,099,840-byte input. It takes the actual loaded code and IV, input snapshot, argument registers and scratch separation as preconditions. Its frame permits writes to 528 bytes of stack and the 32-byte result. The proof executes the wrapper and uses the previously checked native compression and short memset theorems. The zero-byte memcpy follows its linked instructions. Both SIMD word reversals and the output stores are part of the proof. `OWNED_LOADER_PRODUCTION_LAYOUT` supplies a concrete layout with distinct source, stack, and destination.

`OWNED_DIGEST_BLOCK_MESSAGE` generalizes the result to every positive multiple of 64 below the Rust slice bound of 2⁶³ bytes. The repository reference encodes the low 64 bits of the bit length. FIPS 180-4 limits SHA-256 messages to fewer than 2⁶⁴ bits. The production shape uses 18,626,560 message blocks followed by one padding block. Other input lengths currently have execution evidence. The surrounding file read, length check, comparison with a trusted digest, and buffer ownership belong to the caller.

The supplemental HOL Light run checked 11 new closed conclusions and four imported conclusions. All four imports retain their previously accepted statement fingerprints. The kernel called `check_axioms` and checked every exported theorem for hypotheses and free variables. The full clean replay command below also rebuilds the prerequisite articles. The recorded supplemental run starts from the authenticated native SHA checkpoint.

```sh
python proof/owned-model-sha256/check.py CANDIDATE_ELF FRAMED_ELF \
  --tools PRIVATE_TOOL_CACHE --output REPLAY_DIRECTORY --fetch
python proof/owned-model-sha256/controls.py CANDIDATE_ELF FRAMED_ELF
python proof/owned-model-sha256/vectors.py CANDIDATE_ELF FRAMED_ELF PACKED_WEIGHTS
```

The QEMU check executes each original function on 196 slices against Python's SHA-256 and on the complete read-only production weights. It checks the eight bytes immediately before and after each output. Both production calls returned `a74093f6d736652f709bbfd39c436c32601125d56c674215a4b67153cf1805e9`. The binding controls rehash one-byte mutants before checking each linked range. An additional kernel test replaced the first digest `REV32` with `NOP` and the output theorem failed on the concrete first word `0x01020304`.

See [the recorded evidence](evidence.json) and [the linked image layout](layout.json).

## The loader's approval comparison

`OWNED_LOADER_SHA256_POLICY_DECISION` starts at the real loader instruction that fetches the private slice and returns the exact control destination for any supplied digest. The accepting PC is `0xb0bd90` and the mismatch PC is `0xb0bdd4`, the entry to the allocation-clear path. `OWNED_LOADER_SHA256_ACCEPT` follows agreement through the original `RET` and identifies all 56 bytes of the public result. At the native digest call the caller uses X23 for the expected bytes and X22 for publication. Their stack saves and restores are proved through both compressions. The input bytes, policy bytes, output, SHA scratch and caller stack have the mapped separation specified in `owned_loader_sha_layout`.

The offline release selector uses `OWNED_LOADER_RELEASE_CHECKPOINT`, which specializes the comparison to the little-endian memory word for the registered 32 digest bytes. This joins the native result to the private allocation established by the loader's finite read-history theorem. A successful release validation reports the selected proof fingerprints. Linux read semantics, valid mapped private memory and the operator's approval remain assumptions.

```sh
python proof/owned-model-sha256/check_applied.py CANDIDATE_ELF FRAMED_ELF \
  --tools PRIVATE_TOOL_CACHE --output REPLAY_DIRECTORY --fetch
```

[Loader decision and return evidence](loader-release-evidence.json) · [Owned read-history and decoder handoff](../model-decoder/OWNED-LOADER.md)
