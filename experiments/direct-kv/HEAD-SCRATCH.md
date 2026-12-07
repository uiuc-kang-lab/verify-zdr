# Remaining head-normalization scratch on the opt-in ELF

At a successful decoder return, 480 bytes from the last normalized key head still occupy the decoder's former stack allocation. For ELF SHA-256 `46d3c77da338790665bc581297d5679685667d941b7397a1d9dc36ee339595ea`, the bytes are lanes 8 through 127 of the last layer's eighth key head, before rotary transformation. A word can be zero if its input produces zero. The result establishes a live-data exception to a whole-stack erasure claim. [Static checker](check_head_scratch.py) · [Result](head-scratch-evidence.json)

Offsets are relative to the stack pointer after the decoder allocates its 912-byte frame. The final 128-lane RMSNorm call writes the normalized words at offsets 288 through 799. The checker snapshots those native words at the norm return, matches their numerical values to the independently indexed head normalization and records every subsequent stack store in the rotary caller. There are none before direct publication begins. The direct K/V descriptor then overwrites offsets 288 through 319. On the rest of the successful route, the other descriptors reuse bytes within those same 32 bytes. The normal return leaves offsets 320 through 799 unchanged from the snapshot, including their native bit representations. [Rotary path](ROTARY.md) · [Direct publication](NATIVE.md) · [Final output path](DECODER-TAIL.md)

The proof uses the previously checked publisher, attention, two residuals, RMSNorm, matrix, SiLU and logit frames, with separate mapped caller buffers and an intact executable under ordinary architectural execution. A changed native pair-store overlaps the first 16 bytes of the claimed surviving interval and the checker reports the changed footprint. Subsequent stack reuse, session teardown and later observation need separate lifetime evidence. The opt-in candidate eliminated the earlier 8,192-byte packed K/V copy. This smaller temporary comes from the head normalization in `transformer::head_norm_rope`. [Source](../../src/transformer.rs) · [Removed packed copy](NATIVE.md)

```sh
source scripts/env.sh
python3 experiments/direct-kv/check_head_scratch.py "$candidate_elf" --controls
```

A separate opt-in build writes all 512 normalization-scratch bytes after each normal head transform. Its source tree and executable have independent identities. [Scratch-clear candidate and exact machine scope](../head-scratch-wipe/README.md)
