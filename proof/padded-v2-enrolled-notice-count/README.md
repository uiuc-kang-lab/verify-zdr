# One delivered prompt notice per enrolled V2 wire stream

An empty read buffer, repeated poll or successful query of an already
complete parser can return its current status. A controller that treats
each `Complete` status as a fresh notice would charge and append the same
event more than once. The executable `feed` adapter calls the original
enrolled parser and returns a typed notice exactly on its transition from
pending to complete. The notice carries the original decoded bit at the
singleton session ordinal. Its input must equal the entire canonical
wire line for the enrolled native address. A chunk containing a complete
line followed by malformed data retains the original stopped disposition.
[Adapter](notice.rs) · [Original enrolled parser](../padded-v2-prompt-wire-gate/README.md)

The proof assigns one remaining notice to a pending parser and zero
to a complete or stopped parser. For every chunk, the notice count plus
the remaining allowance after the call is at most the prior allowance.
EOF, explicit stop and addressed selections preserve this inequality.
Induction gives at most one delivered notice across any ordered sequence
of these operations on a single enrollment, including interrupted or
early-stopped prefixes. A new enrollment starts its own allowance.

On a route that forwards exactly these returned notices, the controller's
notice work costs at most one notice unit for the whole epoch. Reading,
polling and parsing retain their own costs, including when they produce
no notice. Deployment qualification still needs to connect the protected
pipe to its original publisher, the epoch and the controller consuming
the returned events. [Controller accounting](../padded-v2-serial-controller-work/README.md)

## Replay

Select the qualified Verus launcher and tools directory, then use the
authenticated boundary and roster exports.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-enrolled-notice-count/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The focused x86-64 build ran under QEMU and exercised 4,800 two-chunk
splits of 120 canonical records, along with refusal, malformed input,
EOF, stop and fresh enrollment. [Strict receipt](evidence.json) ·
[x86-64 replay](x86/README.md)
