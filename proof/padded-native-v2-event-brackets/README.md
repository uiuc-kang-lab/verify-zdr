# Causal time windows for the native V2 client events

The relay recorded one monotonic clock for its own socket calls. In a successful
exchange, the accepted prompt follows receipt of the full second handshake
flight and precedes the first request write. Its time therefore lies between
call entry for the relay's final second-flight send and call return for the
relay's first positive request read. A writer can still be pending after the
peer has read its bytes. The lower bound uses send entry for that reason.
[Native prompt cut](../padded-x86-nitro/prompt-acceptance-cut-evidence.json)

Local receipt completion requires the authenticated response to have arrived
in full. The final relay send of response bytes gives the lower bound. In the
archive with separately qualified client completion and stream close, the
collector waited for the child and checked its output before issuing the
terminal EOF probe. Entry into that probe gives an upper bound for local receipt
completion. The proof uses the original stream, capture order and pinned client
control flow. [Native receipt cut](../padded-client-completion-native/evidence.json) ·
[Successful close witness](../padded-x86-nitro/native-completion-evidence.json)

The observed prompt windows relative to the respective observer origins were
`[732732331, 733063293]`, `[1433004207, 1433276908]` and
`[1496278871, 1505598273]` ns. The third archive gives the local receipt
window `[3676943385, 3691888831]` ns. The numbers describe those archived
sessions with their recorded tooling.

Given both windows, the checked classifier determines exactly which of the
three prefix states are feasible at any integer deadline under the interval
and prompt-before-receipt constraints. It proves a witness assignment for each
reported possibility. An unresolved window keeps every feasible prefix in
the comparison. These constraints alone provide no population weights or
timing law for live breakpoint delivery. [Classifier and proofs](brackets.rs)

For finite weighted populations, a test can assign its deadline and a
Boolean vote for every feasible prefix at each reached public view. The
lower acceptance count includes a row when every feasible prefix accepts.
The upper count includes it when any feasible prefix accepts. Both extrema
are attained under the stated row windows when there are no further
constraints between rows. The check keeps the original weights and can
be used with different real and ideal population masses. The host's choice
of deadline requires no separate schedule frequency. [Weighted bound and
witnesses](brackets.rs)

Run from the pinned Verus environment.

```sh
python3.11 -B proof/padded-native-v2-event-brackets/check.py
```

The replay checks archive digests and each socket call against its wire
bytes. A mutation that permits the prompt to occur after the latest
feasible receipt is rejected by the witness theorem. [Verification receipt](evidence.json)
