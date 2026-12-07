# Focused x86-64 enrolled reader and Linux pipe replay

The checker reuses the authenticated x86 WireGate and enrolled notice stages.
It strictly verifies and compiles the enrolled reader with the full proof's
exact proof-only notice postcondition. The Linux adapter uses the verified
64-byte limit and byte-identical descriptor checks from the original pipe
adapter. The test harness links the resulting ELF64 x86-64 library and runs
under QEMU user mode in a private namespace with real Linux anonymous pipes.
[Prior enrolled notice replay](../../padded-v2-enrolled-notice-count/x86/README.md)

The harness tests each nontrivial split of the accepted and refused records
at one enrolled address. A selected poll attempts at most one read. A foreign
poll consumes no bytes. Empty reads that would block preserve the partial
record. The adapter reports a fatal read with its original I/O error and
the checked failure status. Malformed input and partial EOF report
`InvalidData`. Clean EOF closes the pipe and preserves a previously
completed gate's pending stock decision. After an invalid input, fatal
error, or explicit stop, a later selected poll returns closed without
reading again. Stock selection performs no I/O. Only the completing poll
publishes the typed notice.

A passive test alias observes the remaining kernel pipe bytes after a
64-byte read retires the gate. At the maximum `u64` address, the harness feeds
the 50-byte refusal one byte per poll, then adds 64 malformed bytes. It
observes 114 returned bytes in 51 positive reads, one typed refusal notice,
and a final invalid disposition. The alias solely observes the test pipe.
The production caller must retain dedicated descriptor and writer custody.

This is a separately rebuilt local x86-64 harness. It supplies no live Nitro
collector execution, deployment custody, timing, or environment law.

```sh
python3.11 -B proof/padded-v2-enrolled-reader/x86/check.py \
  --verus-dir "$VERUS_X86" --rust-sysroot "$RUST_X86" \
  --linux-sysroot "$LINUX_X86" --qemu "$QEMU_X86" --lld "$AARCH64_LLD" \
  > "$WORK/enrolled-reader-x86-replay.json"
cmp "$WORK/enrolled-reader-x86-replay.json" proof/padded-v2-enrolled-reader/x86/evidence.json
```

[Focused x86 receipt](evidence.json)
