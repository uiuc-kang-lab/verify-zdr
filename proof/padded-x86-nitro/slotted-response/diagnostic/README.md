# Guest timing on four fresh Qwen launches

The 384-byte prompt missed the 2.2-second deadline by 7.297 seconds. The
late response reached the parent relay and the stock client completed the
receipt. A simulator that always releases at the slot cannot reproduce
this history solely by buffering early responses.

| Public case (two-token budget) | Guest sealed response ready | Guest first write dispatch | Parent VSOCK interval | Receipt forwarded |
| --- | ---: | ---: | ---: | --- |
| hello | 1.795699 s | 2.200108 s | 2.200956 s | yes |
| 64 repetitions of " hello" | 9.496626 s | 9.496627 s | 9.496944 s | yes |
| Half-close after request | 0.151531 s | 2.200095 s | 2.200821 s | no |
| Delay parent TCP read | 1.809520 s | 2.200114 s | 2.201183 s | yes |

Guest offsets start immediately after the final request read. Dispatch is
sampled immediately before calling the underlying writer. The parent interval
starts at entry to the send containing the final request byte and ends at
return of the receive containing the first response byte. These durations
have separate clock origins. On cancellation the client exited with status
1 and the receipt send failed. The delayed reader waited 3.000224 seconds
before entering its TCP response read while the relay had already received
response bytes from VSOCK. Each case ran once as specified in the [plan](plan.md).

The replay checks the signed offers against the archived public challenges
and measured image, matches the signed module IDs to four distinct non-debug
launches, replays the seven frames and returned TCP calls, and checks the
VSOCK byte offsets and cleanup. The fixed-size diagnostic record travels on
a separate connection after the application stream closes. Its attribution
depends on the parent correctly enrolling the peer CID and recording the
bytes. The diagnostic image discloses guest timing and is for public tests.
The archive and exact nanosecond results are in [trials.tar.gz](trials.tar.gz)
and [hardware.json](hardware.json).

## Implication for the application proof

A longer slot can cover this observed miss. Selecting a maximum from four
runs supplies no worst-case bound on the next request. The next design
obligation is a public work limit with explicit semantics for a missed
deadline. To preserve genuine answers, prove the allowed workloads finish
within that deadline under stated platform assumptions. If the application
allows a timeout, model its observable outcome and prove that its occurrence
and subsequent resource use reveal only permitted information. Both designs
still need a coupling for scheduling, partial transfers and termination under
the original real and ideal execution laws. These observations carry no
deployment probability weights. The deployment-wide advantage ceiling remains 1.

## Reproduction

Use the proof environment and inputs listed in the [parent build instructions](../README.md).

```sh
p=proof/padded-x86-nitro/slotted-response
"$p/build.sh" --diagnostic "$NEW_BUILD_DIR" "$REFERENCE_EIF" "$QWEN_WEIGHTS"
source scripts/env.sh
trials=$(mktemp -d)
tar -xzf "$p/diagnostic/trials.tar.gz" -C "$trials"
python3 -B "$p/diagnostic/replay.py" "$REBUILT_VERIFIER" "$trials" > "$trials/report.json"
cmp "$p/diagnostic/hardware.json" "$trials/report.json"
```
