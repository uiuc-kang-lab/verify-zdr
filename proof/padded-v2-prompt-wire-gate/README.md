# Canonical collector prompt record at the singleton gate

The original collector publishes a prompt record as one compact ASCII JSON
line on its dedicated prompt pipe.

```text
{"address":<canonical u64 decimal>,"accepted":true|false}\n
```

The verified renderer constructs this exact grammar for every enrolled
address. Its decimal proof covers zero through `u64::MAX`, gives at most
20 digits, and excludes leading zeroes. A complete frame is at most
50 bytes. The streaming decoder compares each new byte against the
two fixed renderings of the enrolled address. It retains bounded pattern
storage and one offset. Sequence history exists only in the proof.

`wire::Decoder::feed` returns `Pending` for a proper prefix,
`Complete(false)` for a complete refusal, and `Complete(true)` for a
complete acceptance. Any nonmatching bytes give `Stopped`.
The exact completion theorem binds the canonical decimal address and
Boolean value. The foreign-line theorem rejects a complete record for a
different address. Leading zeroes, overflow, other fields, whitespace,
and additional bytes fail to match the enrolled renderings.

`wire_gate::WireGate` passes a completed notice to the previously checked
`streaming_ingress::Enrollment` once. It validates the entire supplied
chunk before doing so. A foreign record or malformed chunk latches stop,
including an extra byte after the newline in that chunk. Subsequent input
after a completed record also causes stop. A previously issued valid
selection remains part of the observed prefix. EOF retains an already
completed record and closes an incomplete one. `select` can return a request
only for the exact active address and a completed matching record. The
selection then spends the original gate. A refusal still takes its own
original false selection path.

The Linux adapter uses an owned nonblocking anonymous pipe reader and
makes at most one bounded read before each selected stock decision.
It checks the reader's local descriptor shape and aliases to standard
I/O. Original enrollment must establish the protected writer, epoch,
and reader custody and supply the actual collector's ordered bytes.
Parsing and address equality establish syntax and binding within that
qualified route. The trusted client keeps the prompt contents, exact
length, and any rejection reason.

## Replay

Set `ZDR_VERUS` and `ZDR_VERUS_TOOLS` to the qualified executable or launcher
and distribution. Supply the authenticated boundary and roster exports
from the original streaming controller receipt.

```bash
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-prompt-wire-gate/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS --compiled-library /path/to/libprompt_wire_gate.rlib
```

The strict replay verifies the parser, ingress attachment, and original
stock-request proof together. The executable Linux adapter has a separate
collector-to-gate regression suite.

```bash
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-prompt-wire-gate/test_live.py \
  --rlib /path/to/libprompt_wire_gate.rlib --dependency-dir "$ZDR_VERUS_TOOLS" \
  --dependency-dir BOUNDARY_EXPORTS --dependency-dir ROSTER_EXPORTS
```

To retain the test executable, build `test_live.rs` using the same
library and dependency directories.

```bash
RUSTUP_TOOLCHAIN=1.100.0 rustc --edition=2021 -C opt-level=2 \
  --extern prompt_wire_gate=/path/to/libprompt_wire_gate.rlib \
  -L "dependency=$ZDR_VERUS_TOOLS" -L dependency=BOUNDARY_EXPORTS -L dependency=ROSTER_EXPORTS \
  proof/padded-v2-prompt-wire-gate/test_live.rs -o /path/to/test_live
python3 -B proof/padded-v2-prompt-wire-gate/test_decimal_boundaries.py /path/to/test_live
```

The joined replay verified 1,067 obligations and rejected five deliberate
changes to the parser and gate. The Linux suite exercised eight pipe scenarios.
The decimal-boundary suite sent 122 notices through the original publisher
and linked reader, spanning all 20 possible address widths.
[Strict replay receipt](evidence.json)

A focused x86-64 build exercises the same wire gate and Linux adapter under
QEMU. The selected production client, original pipe custody, and host-visible
timing still require deployment evidence. [Focused x86-64 replay](x86/README.md)
