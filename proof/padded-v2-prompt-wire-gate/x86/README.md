# Focused x86-64 wire gate and pipe replay

The checker reuses the [streaming x86 tool setup](../../padded-v2-streaming-prompt-controller/x86/README.md).
It stages the same focused streaming gate plus the original wire decoder,
attachment and address identity modules, and strictly compiles them with
the pinned x86 Verus. It links the original Linux pipe adapter and test
harness with the pinned x86 Rust compiler, checks the resulting ELF
machine, and runs that binary under QEMU in a private namespace. The
original eight pipe regressions and the 122 decimal boundary cases call
the same executable using local Linux pipes and the original publisher.

```sh
python3.11 -B proof/padded-v2-prompt-wire-gate/x86/check.py \
  --verus-dir "$VERUS_X86" --rust-sysroot "$RUST_X86" \
  --linux-sysroot "$LINUX_X86" --qemu "$QEMU_X86" --lld "$AARCH64_LLD" \
  > "$WORK/wire-x86-replay.json"
cmp "$WORK/wire-x86-replay.json" proof/padded-v2-prompt-wire-gate/x86/evidence.json
```

The receipt authenticates the wire modules, tests and publisher against
the full wire proof receipt. It also records the focused stage and x86 tool
identities. The tested x86
program is a separately rebuilt local harness. The selected x86 client,
the live collector's native tracing, and the Nitro deployment retain
their separate hardware and custody premises.

[Focused x86 wire replay receipt](evidence.json)
