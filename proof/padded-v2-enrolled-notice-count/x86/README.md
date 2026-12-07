# Focused x86-64 enrolled notice replay

The checker stages the original `WireGate` modules from the focused x86
wire proof and checks `notice.rs` against the full enrolled notice proof.
It strictly verifies and compiles the combined x86-64 library with the same
tool bytes as the previous x86 receipt. The Rust harness links that library,
checks the original typed notice and selection results, and runs as an
ELF64 x86-64 executable under QEMU user mode in a private namespace.
[Original x86 WireGate replay](../../padded-v2-prompt-wire-gate/x86/README.md)

The harness checks 4,800 two-chunk splits over 120 canonical records across
all 20 address widths. The first incomplete chunk and an empty re-poll
produce no notice. The final chunk delivers the one typed notice with
the original acceptance bit. An empty re-poll after completion neither
delivers another notice nor spends the stock request. The harness also
covers bytewise delivery, a repeated record, a foreign address, malformed
input, a trailing byte in the completing chunk, explicit stop, EOF with
empty or partial input, EOF after completion, and a fresh refusal at the
same address.

This is a separately compiled local harness. Connecting the typed notice
to the selected live application's journal requires the original
enrollment and descriptor custody, collector delivery order, and native
observation and timing evidence.

Use the cached x86 toolchain described in the earlier
[streaming replay](../../padded-v2-streaming-prompt-controller/x86/README.md).

```sh
python3.11 -B proof/padded-v2-enrolled-notice-count/x86/check.py \
  --verus-dir "$VERUS_X86" --rust-sysroot "$RUST_X86" \
  --linux-sysroot "$LINUX_X86" --qemu "$QEMU_X86" --lld "$AARCH64_LLD" \
  > "$WORK/enrolled-notice-x86-replay.json"
cmp "$WORK/enrolled-notice-x86-replay.json" proof/padded-v2-enrolled-notice-count/x86/evidence.json
```

[Focused x86 receipt](evidence.json)
