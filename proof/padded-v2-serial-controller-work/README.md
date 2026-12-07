# Work of the installed V2 serial controller on original traces

The executable wrapper calls the existing serial seat for each reached
cut and synchronizes the existing public-history cache from that same
original `common::step`. It borrows the entire reached public prefix.
It preserves the actual typed prompt journal, public projection, and
original own-move and send-attempt journals. An original raw row can
extend the typed journal without feeding the prompt gate again,
because that row leaves the prompt slot unchanged. A trusted prompt
notice still goes through the existing executable notice update.
[Executable wrapper and trace proof](work.rs)
· [Serial controller](../padded-v2-serial-public-controller/README.md)
· [Public history](../padded-v2-public-history-cost/README.md)

The wrapper returns a charge for each executed cut and updates its
counters in place. The counters have these meanings.

| Counter | Work represented |
| --- | --- |
| Cuts | One proposal selection, one dispatch selection, and one dispatch commit call. A commit may leave the slot unchanged. |
| Notices | One actual trusted prompt notice update supplied to the wrapper. |
| Requests | One routed prompt selection through the original executable gate. |
| Responses | One routed public response threshold invocation. |
| Appended | One actual append to the original reached raw public history and its executable descriptor cache. |
| Own | One move added to the original own-move journal. |
| Attempts | One enabled send entered in the original attempt journal. This includes an attempt with no returned frame. |

The original prefix theorem sums the counters across any finite trace
of these reached calls. Differences in the append, own-move, and
attempt counters equal the differences in the corresponding original
journal lengths. The typed journal length accounts for original public
rows, own prompt selections, and trusted prompt notices. Every cut or
notice adds exactly one to the corresponding operation count.
At each cut at most one request or response route executes. Each
original append, own move, or attempt contributes at most once. A
physical receive or finish can append a raw row with no own move.
The wrapper uses ordinary representable `usize` counters and requires
room for each increment. A protected snapshot copies the seven
counters, which occupy fixed storage throughout the trace.

For nonnegative prices in one common unit and an original cut budget
`f`, the priced workload is bounded by `f` times the sum of the
cut baseline, the larger request or response price, the append price,
the own-move price, and the attempt price, plus the actual notice
count times its price. Notice work has its own count. Deployment use
requires a bound on all authorized notice calls when converting this
trace formula to a worst-case resource allowance.

The units cover source-level operations at the checked boundaries.
Chosen prices must cover the corresponding implementation costs.
Initialization, host and environment callback execution, route
selection, backing vector growth and retained byte storage,
cryptography, sender, and native I/O require their own costs or
explicit prices. The caller
establishes the original selected cut, notice ordering, matching native
return, and actual fuel bound. The wrapper adds no public field to
the original transcript.

## Replay

Use the authenticated boundary and roster exports of the original
serial controller and public-history proofs with their qualified
Verus launcher and tools directory.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-serial-controller-work/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The checker compiles the joined executable graph under strict mode
with one verifier worker. Controls omit dispatch work, send-attempt
work, and an original public row. [Receipt](evidence.json)
