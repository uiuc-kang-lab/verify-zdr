# Native ARM Linux pipe runtime fixture

`LinuxSource` owns the original enrolled nonblocking anonymous pipe read end.
It supplies one actual kernel outcome to `Ingress::poll` or
`Ingress::stock`. The source keeps the original fatal I/O error, reports
would-block and interruption as waits, and does not interpret the bytes.
The caller retires the descriptor on a checked terminal read disposition.
The descriptor checks are identical to the original Linux enrolled reader.

The runtime harness links the AArch64 library emitted by the full strict
controller checker. It runs the actual integrated seat and lazy router over
local Linux pipes. The synthetic stock sequence marks and starts the honest
seat, then reaches either the accepted or the refused stock request. The
fixture verifies the exact emitted request bit, one-shot spending, a
completed notice followed by EOF, and no additional read or dispatch after
malformed input or truncated EOF. Foreign calls leave the original pipe
untouched. A would-block result leaves its partial record intact.

The harness supplies erased fixture witnesses and a fixed synthetic
router. Its cryptographic methods panic if reached. This runtime evidence
covers linking, pipe behavior and the resulting compiled controller moves.
The Verus theorem has its separately stated premises about original
histories, stock actions and router semantics. Production use requires the
actual enrolled descriptor's custody and native I/O law.

Generate the library with the strict controller checker and
`--compiled-library`. Select that library's exact digest and the same
authenticated boundary, roster and Verus tool inputs for the runtime replay.

```sh
python3.11 -B proof/padded-v2-enrolled-controller/linux/check.py \
  --library "$ARM_LIBRARY" --library-sha256 "$ARM_LIBRARY_SHA256" \
  --boundary "$BOUNDARY_EXPORTS" --roster "$ROSTER_EXPORTS" \
  --verus-tools "$ZDR_VERUS_TOOLS" --rustc "$RUST_1_100_ARM" \
  > "$WORK/enrolled-controller-linux-replay.json"
```

[Native runtime receipt](evidence.json)
