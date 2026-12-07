# Two caller-readiness trials on Nitro

The campaign registered two fresh trials, numbered 01 and 02 before either fixture was drawn. Each trial used separately launched service and recipient enclaves and the cooperative caller. The host preconnected the service relay and preloaded the public selector, then forwarded the four handshake flights. The caller completed session approval, initialized the nonce, acquired its stdin lock and returned the public readiness challenge. Only then did the host take the opening samples, draw the synthetic fixture, and submit its single 65-byte packet.

The capture used collector commit `08f66889` with `--caller-ready --preconnect-service --random-fixture-at-opening --native-serial-service --native-outer`. The .bin files contain the qualification exchange and public evidence. The numbered directories retain the raw launcher trace and task-group observations. [Trial ledger](attempts.json) · [Caller readiness enrollment](../caller-ready.md)

The launcher and detached caller counters count user-mode instructions. The signing interval starts at the host opening marker and ends at the signed origin receipt. Its lower and upper cuts bracket signing using the last encrypted request byte and the first encrypted response byte under the enrolled origin's source order. The detached counter covers both the connected wrapper and its caller child. The source-derived 211–305 instructions from opening to request entry apply to the caller child under its checked libc and socket-grant assumptions. Subtracting that subset retains the wrapper and the caller's subsequent work. [Loaded caller schedule](../ready-caller-read.json) · [Origin order](../signed-receipt-order.md)

## Results

Both independent draws selected the admitted fixture. Each caller verified its own signed completion, and both strict lifecycle audits passed. The two caller counters were identical through signing. The two launcher intervals differed with the same private input; this pair alone cannot compare admission against refusal.

| From the opening through signing | Trial 01 | Trial 02 |
| --- | ---: | ---: |
| Launcher tree | 658,062–2,061,738 | 653,676–2,179,320 |
| Detached caller and wrapper | 10,460 | 10,460 |
| Sum of launcher and detached caller | 668,522–2,072,198 | 664,136–2,189,780 |
| Detached work outside the checked 211–305 instruction segment | 10,155–10,249 | 10,155–10,249 |
| Launcher lifetimes in the capture | 74 | 73 |

The earlier preloaded-selector admitted trial measured 1,398,965–1,399,031 detached instructions through signing with the previous caller. The readiness handshake places approval and session/nonce setup before the observation starts. Both of these captures measured 10,460 detached instructions over the shorter interval. The later public evidence verification and cleanup are outside that signing window. [Previous admitted trial](../preconnected-random-fixture/preloaded/verified.json) · [Complete campaign results](verified.json)

The two registered attempts completed in order. Enclave pairs used CIDs 519/520 and 521/522 respectively. Each run restored the empty enclave inventory, original CPU pool `1,33`, online set `0,2-32,34-63` and zero 2 MiB huge pages on node 0. Recombining the raw `trace` and `groups` records with the tracer’s original JSON encoding reproduced both capture SHA-256 digests.

| Trial | Raw tracer SHA-256 |
| --- | --- |
| 01 | `3547d9d79af2457725d4c15007b2adf2595f2c03231cbe65f9154390f1170725` |
| 02 | `c6982581762ff3eaf33679a86acb575e35179e1a6981eb8c5967e556ad089f8f` |

Replay the numbered campaign in the pinned proof environment.

```sh
python3 -B proof/v3-oblivious-inference/blind_opening_trials.py \
  --caller-ready --preloaded-selector \
  proof/v3-oblivious-inference/caller-ready-random-fixture \
  /path/to/verify-private-ingress /path/to/verify-public-offer /path/to/verify-private-completion
```
