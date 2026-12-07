# Fixed streaming controller for the V2 prompt gate

Install one public gate for the selected session. Its persistent prompt
state contains exactly one entry. `Controller::start` initializes it before
any source event. `feed` consumes one trusted typed row with one checked gate
update, returns that row's gate decision, and preserves the entry count.
`observe` reads the entry and `preview` reads the addressed selection result.
The implementation retains the slot across cuts. Prior journals and all
snapshot sequences in the induction are proof inputs.

The original controller supplies its raw public history, public signal,
selected action, and own previous moves. `Installed` fixes one original
program, seed, and route for the whole stream. `selected_move` applies the
existing send and registration guards to the current slot, preserving the
original behavior of the other routes. The fixed decision interface has
no reference to the full typed journal. `every_prefix` proves equality to
the original causal stock-request decision for any prefix of any finite
ordered stream, when its supplied raw view agrees with the original
projection. The same fixed installation works independently of which
environment generates the stream.

A stock selection while the slot is processing or after it has been spent
gives the original public move. A registered refusal gives the original
false request move with no packet. Literal Halt gives the original public
move, and a stopped original machine with no selected action yields no
new controller decision. The trusted client retains the prompt text,
exact length, and rejection reason.

`original_request_cut` imports the original qualified causal request cut.
It matches the streamed emission to the original state successor and
own move and proves that the actual addressed selection spends the slot.
The typed selection keeps its original raw projection. The theorem
requires the ordered trusted source events, the matched raw predecessor,
the original stock operand and honest registration, and the existing
platform and channel premises.

The `streaming_ingress::Enrollment` adapter keeps a fixed enrolled wire
address. Its `consume` and `select` methods map only that active address
to the singleton stock ordinal. Foreign addresses leave the gate
unchanged. Its `stop` method latches the adapter, and subsequent calls
preserve the slot. The trusted ingress still supplies the consumed notice
under the original epoch and pipe custody.

## Strict replay

Use the qualified `ZDR_VERUS` executable or launcher, and set
`ZDR_VERUS_TOOLS` to its distribution directory. The receipt uses the
Rust 1.100.0 toolchain on Linux AArch64 and exact authenticated boundary
and roster exports from the original causal request proof.

```bash
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-streaming-prompt-controller/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

To retain the strict compiled library for a separate executable harness,
pass `--compiled-library /path/to/libstreaming_prompt.rlib`.

The runtime regression links that same verified library. It compares
the executable gate with an independent expectation computed from the
public prefix and exercises enrollment, refusal, foreign addresses and
retirement. Use the original export directories from the strict replay.

```bash
RUSTUP_TOOLCHAIN=1.100.0 rustc --edition=2021 -C opt-level=2 \
  -L "dependency=$ZDR_VERUS_TOOLS" -L "dependency=$BOUNDARY_EXPORTS" \
  -L "dependency=$ROSTER_EXPORTS" --extern "application=$COMPILED_LIBRARY" \
  proof/padded-v2-streaming-prompt-controller/test_runtime.rs -o "$WORK/test_streaming_prompt"
"$WORK/test_streaming_prompt"
```

A focused replay compiles the executable controller and enrollment for
x86-64 and runs the same stream harness under QEMU. Its receipt records
the source, toolchain and stream counts. [x86-64 replay](x86/README.md)

The Linux wire adapter connects the collector's encoded notice to this
controller and exercises selection through a dedicated nonblocking pipe.
[Verified wire gate and native selection](../padded-v2-prompt-wire-gate/README.md)

[Strict replay receipt](evidence.json)
