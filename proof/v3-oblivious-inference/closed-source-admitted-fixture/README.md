# Admitted output after decoder-pipe closure

Two non-debug Nitro epochs used the same enrolled client, EIF, 210-second cutoff and capture supervisor at revision `e251ed5798d16a824944288fd6509a90be6af37e`. Both produced readiness 1, the three bytes `2 +` and EOF. The genuine client received the preloaded 64-byte fixture. The cover owner read the length byte and 64-byte prompt from its private file. [Signed paired replay](pair.json) · [Genuine provenance](genuine-supervisor.json) · [Cover provenance](cover-supervisor.json)

In each enrolled staging thread, the source poll reported hangup. The first read requested 1,025 bytes and returned three. The one-byte EOF probe returned zero. The staging thread then made one three-byte output write and closed that descriptor. The strict replay checks the raw thread, descriptors, order, write return and close. The cover replay also checks the sealed encoder and answered record against the independent reference. [Owner encoder](owner-encoder.json) · [Addressed decoder](sidecar.json)

## Receipt-relative timing

The table gives returned byte counts at the first three stops. The final row records whether EOF had returned. A range covers the possible return instants within the measured syscall brackets. The earlier pair used supervisor `42b94b12` and its built-in cover fixture. Each column describes one captured epoch. [Earlier admitted pair](../uniform-decode-admitted-fixture/pair.json)

| Stop after observed receipt | Earlier genuine | Earlier cover | Closed source, genuine | Closed source, cover |
| --- | --- | --- | --- | --- |
| 399.9 ms | 1 | 0 | 0 | 0–1 |
| 400.13 ms | 1 | 3 | 0–1 | 0–1 |
| 400.5 ms | 3 | 3 | 0–1 | 0–1 |
| 900 ms | EOF | no EOF | no EOF | no EOF |

The output target is scheduled from cutoff, while these durations are measured from actual receipt. Both roles use the same scheduling rule. The table shows how far the write target and measured write brackets fell from each observed receipt.

| Epoch | Target (ms) | Write begin (ms) | Write end (ms) |
| --- | ---: | ---: | ---: |
| Earlier genuine | 398.383446 | 398.811532 | 399.423659 |
| Earlier cover | 399.495032 | 399.762490 | 399.831520 |
| Closed source genuine | 398.795054 | 399.231705 | 399.903979 |
| Closed source cover | 398.712015 | 399.136688 | 399.744826 |

The new pair necessarily differed in returned byte counts over [400,608,290, 401,319,028) ns after each receipt. These intervals were selected after capture.

The new pair necessarily differed in returned widths including EOF over [400,608,290, 401,319,028), [900,567,029, 901,156,421) ns after each receipt. These intervals were selected after capture.

Cover returned all three bytes and EOF earlier in the corresponding intervals. A single constant shift between the two receipt clocks still leaves at least 7,991 ns of error across the three syscall brackets. One epoch per role does not estimate a timing distribution.

## Reproduce the strict replay

Unpack both role archives into one directory. Use the enclosed record and the enrolled EIF, verifier, client, owner reference and addressed decoder. The replay revision was `b8b58e14f4a2c6b99ca75ba7a965dd4f287b697f`.

```sh
p=proof/v3-oblivious-inference
f="$p/closed-source-admitted-fixture"
for role in genuine cover; do tar -xzf "$f/$role.tar.gz" -C "$bundle"; done
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" \
    "$bin/nitro-client" "$bin/mailbox-encode" "$bundle/genuine" "$bundle/cover" \
    --candidate-profile uniform-decode-recipient-v1 --fixture-case boundary64 \
    --require-private-notification --require-closed-source --private-record "$f/boundary64.record" \
    --reference-binary "$bin/v3-verified-recipient" --addressed-exit-helper "$helper"
```
