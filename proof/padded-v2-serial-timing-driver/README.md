# Use the serial gate in the V2 timing-aware experiment

The experiment pairs the existing timing-aware packet driver with the
protected serial gate. A qualified source can admit the nominated
physical receive at its first licensed pending cut. The gate checks the
original enrollment, action and native request against the same pending
observation selected by the underlying driver. Its own token ordinal
counts the retained operations in this projection. The native request
keeps its distinct ordinal in the full socket ledger. Retained native
ordinals strictly increase, and repolls retain the exact existing token.
A successful return must match the token and
the original driver's qualified return, including its latest-sample
guard. Each physical transition projects to the same original
timing-aware step and vote. [Driver and custody proofs](serial_timing.rs)

The source may commit a matching failure, interruption or timeout
while that invocation is outstanding. One internal `Local` step records
the outcome in the gate ledger and latches retirement. Its timing
journal, raw state, channel phases and score stay at the reached cut.
Further proposals cannot enter or resume an operation. An outer stop
ends the machine immediately, and the protected stop retains the exact
reached ledger and outstanding token. [Terminal cut proofs](serial_timing.rs) · [Serial gate](../padded-v2-serial-schedule/README.md)

The first scope covers the nominated pending receive, its repeated
pending samples, and its matching return. Source-qualified ordinary
local steps can run with the slot empty. A direct physical receive
without prior admitted pending state, failure before that state is
observed, and unrelated work during a pending receive need their own
correspondence. The serial socket gate supports execution paths beyond
this particular attachment. The source must bind every accepted grant
to the trusted actual schedule, existing disclosure authority and
reached cut. It must justify the retained subsequence of the complete
runtime ledger, including the effects of omitted operations. The
application still needs exact native law and worker
qualification, and any silent terminal cut must be accounted for in
outer coverage. The private gate ledger does not enter the typed test.

Replay with the pinned Verus environment and authenticated warm
boundary and roster exports from the timing driver receipt.

```sh
python3.11 -B proof/padded-v2-serial-timing-driver/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Verification receipt](evidence.json)
