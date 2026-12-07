# Fixed recipient buffers on admitted output

Two non-debug Nitro epochs used the same allocation-free client and supervisor `d6d4403630e1bdada05e7f6de1c76004d7f9d050`. Both returned readiness 1, the bytes `2 +`, and EOF. Each recipient supplied fixed buffers and read one byte, two bytes, then zero bytes. The service image, client, 210-second cutoff and boundary prompt matched the preceding admitted pair. [Signed paired replay](pair.json) · [Genuine provenance](genuine-supervisor.json) · [Cover provenance](cover-supervisor.json)

## From final pipe close to EOF

The brackets below are microseconds after the last writer released the pipe. The poll sample is the recipient clock sample after the EOF poll returns and before it reads. The EOF-return bracket also accounts for time inside the read. The difference column subtracts the cover duration from the genuine duration. Its interval accounts for uncertainty in both roles. [Recomputed brackets](comparison.json) · [Previous admitted pair](../receipt-visibility-timer-fixture/admitted/pair.json)

| Capture and event | Genuine (µs) | Cover (µs) | Genuine minus cover (µs) |
| --- | ---: | ---: | ---: |
| Earlier, EOF poll sample | [1,542.498, 2,150.397] | [791.484, 1,210.720] | [331.778, 1,358.913] |
| Earlier, EOF return | [1,542.498, 2,218.443] | [791.484, 1,286.097] | [256.401, 1,426.959] |
| Fixed buffers, EOF poll sample | [166.069, 226.999] | [244.206, 335.655] | [-169.586, -17.207] |
| Fixed buffers, EOF return | [166.069, 274.537] | [244.206, 389.770] | [-223.701, 30.331] |

In the earlier pair, the genuine reader took at least 256.401 µs longer from final close to EOF return. In the fixed-buffer pair, the return brackets overlap, so either role could have taken longer from final close to EOF return. Each condition has one epoch per role. These intervals describe those executions.

Measured from each observed checkpoint receipt, the genuine reader was ahead in returned bytes throughout [399.293875, 400.017806) ms. It had returned EOF before the cover reader throughout [899.273713, 899.461084) ms. These measurements include time preceding the final pipe close.

## Poll evidence

The supervisor reported `POLLIN`, `POLLIN`, and `POLLHUP` in both new epochs. Replay checked polls and reads on the read end of the guarded kernel pipe. In the table a dash indicates a signal-interrupted poll whose restart result was omitted by the tracer. Its supervisor-reported mask is retained separately. [Raw masks and recipient return delays](pair.json)

| Role | First positive read | Second positive read | EOF |
| --- | --- | --- | --- |
| Genuine | — | POLLIN | POLLHUP |
| Cover | — | POLLIN | POLLHUP |

## Reproduce

Unpack the role archives into one directory and supply the enrolled EIF and binaries. Replay revision and source hashes are recorded in each provenance file.

```sh
p=proof/v3-oblivious-inference
f="$p/fixed-buffer-recipient-fixture"
for role in genuine cover; do tar -xzf "$f/$role.tar.gz" -C "$bundle"; done
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" "$bin/nitro-client" \
    "$bin/mailbox-encode" "$bundle/genuine" "$bundle/cover" --candidate-profile allocation-free-withheld-recipient-v1 \
    --fixture-case boundary64 --require-private-notification --require-closed-source --require-prearmed-output \
    --require-guard-pipe --require-receipt-timer --private-record "$f/boundary64.record" \
    --reference-binary "$bin/v3-verified-recipient" --addressed-exit-helper "$helper"
```
