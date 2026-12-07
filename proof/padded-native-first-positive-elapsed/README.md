# First-positive elapsed observations from signed stopped routes

The signed route verifier checks the selected client and relay, both
authorities, original socket log, guarded route, addressed enrollment
and stopped prefix. The elapsed adapter reuses that receipt and the
stock forwarding cursor. It identifies the logged upstream send that
completes the request and the first logged positive upstream receive
of the response header on that same enrolled socket. A partial request
send does not start the elapsed clock. A one-byte header return does
end it. Later responses leave the first sample unchanged.
[Signed route replay](../padded-v2-serial-release-bound/signed_witness.py)
· [Exact sampled-deadline observer](../padded-admitted-dialogue/deadline.rs)

A returned observation gives two related measurements on the original
observer clock.

- `observed_elapsed_interval_ns` has equal endpoints. It subtracts
  the request wrapper-after sample from the first positive receive's
  wrapper-after sample. This is the elapsed value scored by the
  existing fixed-trace deadline test.
- `receive_completion_since_request_sample_ns` uses the corresponding
  differences at receive wrapper-before and wrapper-after. It brackets
  completion of that wrapped receive relative to the recorded request
  sample. The bracket includes transport, observer work and scheduling.
  It supplies no service-internal deadline or syscall-entry time.

The protected report includes both calls' exact ordinals, demands,
returned counts and wrapper samples, the signed route and log bindings,
and the sealing bracket. The original admitted callback remains a
distinct protected field.

A covered stopped prefix with no logged positive response gives
`{ "earliest": null, "latest": null }` for the deadline scorer. This
includes a stop before the completed request send, a stop with only
gate admission for an outstanding receive, and EOF with no positive
bytes. This classification describes the frozen original trace. A
continuation under a different stop or a different deadline needs its
own law and observations.

### Prior prompt notice

Pass `--prompt-ingress` to select the protected
`fv-zdr/padded-v2-native-first-positive-elapsed/v2` report. The default
keeps the v1 format. The new `prompt_ingress` field uses the same signed
stopped snapshot and finds the first committed request-phase receive
on the client leg, including a receive returning EOF.

| Status | Meaning |
| --- | --- |
| `consumed_before_entry` | The original recorder's `received_ns` is strictly earlier than the selected receive's wrapper-before sample. |
| `receipt_sample_tied_with_entry` | The receipt sample and the entry sample tie. |
| `receipt_sample_after_entry` | The receipt sample follows the entry sample. |
| `notice_unobserved` | The stopped record contains a committed request receive and no prompt notice. |
| `request_receive_unreached` | The stopped record contains no committed request receive. |

Only `consumed_before_entry` supplies `prior_accepted` and
`prior_received_ns`. A known false notice can precede an EOF. The output
keeps the first receive's original ordinal, demand, returned count, and
wrapper samples in `first_request_receive` when available. A pending
or failed callback provides no committed receive. The report contains
no local-completion event or prompt contents.

The receipt timestamp is sampled after decoding by the protected ingress.
A tied or later sample leaves the actual consumption order unresolved.
The client breakpoint, client syscall entry, and availability to a
simulator or host at an earlier command decision require separate evidence.
[Stopped notice recorder](../padded-native-v2-stop-capture/record.py) ·
[Original observer socket samples](../../tee/release/observer_tcp_returns.py)

The pinned archived exercise reproduces the observer's exact
`1,849,044,255 ns` sample and derives a receive completion bracket of
`[25,006, 1,849,044,255] ns` relative to the same request-after sample.
The controls also use archived cuts with ephemeral operator and
observer signatures. Applying these results to a deployed distribution
requires original weights, decision views, and source correspondence
for both experiments.
[Archived sample](../padded-admitted-dialogue/deadline-evidence.json)
· [Interval deadline calculator](../padded-admitted-dialogue/interval_bounds.py)

```sh
python3.11 -B proof/padded-native-first-positive-elapsed/elapsed.py \
  "$PROTECTED_EVIDENCE" "$SELECTED_ROUTE_SHA256" \
  --address "$ENROLLED_ADDRESS" --output "$NEW_PROTECTED_RECEIPT"
python3.11 -B -m unittest discover -s proof/padded-native-first-positive-elapsed
```
