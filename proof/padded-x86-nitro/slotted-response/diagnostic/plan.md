# Guest clock campaign

Use a distinct non-debug diagnostic image with the 2.2-second slot and
two-token client. Record monotonic time at the final request read, the
first sealed response write request, the end of the gate wait, and the
call site immediately before the first underlying write. Keep these four
values in guest memory during the application exchange. After closing
the application stream send a fixed-size timing report to a separate
parent VSOCK collector, only for these public test inputs.

Run four fresh launches, in order, on this parent: public hello; the
UTF-8 prompt " hello" repeated 64 times; hello with the upstream write
half closed immediately after the complete request; and hello with the
parent application reader held for three seconds after request forwarding.
The third trial requests cancellation; retain the actual outcome including
missing receipt. The delayed reader is on the TCP side of the relay.
Keep every slot including missing timestamps or launch failures. Stop
if host cleanup fails or a different active enclave is present.

Classify sealing after 2.2 seconds as a missed slot. For each reached
write compute wait time, excess above the later of sealed readiness and
the slot, and wait-end to first-write dispatch. Compare these guest
durations with the parent VSOCK trace at the corresponding bytes. The
clocks have no qualified common origin. Score these as individual
development observations, without assigning deployment probabilities.
