# Host relay counts at matched frame lengths

The counted admitted and refused runs both carry a 32-byte service challenge and a 4,669-byte offer. The signed offer in each has request and response limits of 1,052 and 16. The successful enrolled client uses the genuine protocol in both arms. Its seven flights give the following directional wire lengths, including each four-byte length prefix.

| Flight | Client to service | Service to client |
|---|---:|---:|
| Challenge | 36 | |
| Offer | | 4,673 |
| First handshake message | 52 | |
| Second handshake message | | 52 |
| Request | 1,085 | |
| Response | | 50 |
| Receipt | 36 | |
| **Total** | **1,209** | **4,775** |

The archive retains the challenge and offer bytes. The last five widths follow from the enrolled successful protocol and its negotiated limits. The counted archive omits the corresponding ciphertexts and socket return sizes. The separate control connection delivered a framed completion of 4,496 bytes admitted and 4,497 bytes refused to the root adapter. Those bytes bypass both proxy copy workers.

| Host task lifetime | Admitted instructions | Refused instructions | Refused minus admitted |
|---|---:|---:|---:|
| Proxy | 653,445 | 652,445 | −1,000 |
| Two copy workers together | 196,650 | 199,662 | +3,012 |
| **Total** | **850,095** | **852,107** | **+2,012** |

The difference survives matching all seven logical frame widths. The two copy workers forwarded 1,173 and 102 bytes in the two directions. The counted deployment used a 65,536-byte receive limit. Alternating round trips required at least three and two positive reads respectively. Byte-at-a-time delivery permitted up to 1,173 and 102. The proxy issued one Python sendall per positive read. An offline replay of that historical proxy exercised both extremes with identical representative bytes and causally ordered flights. The archived PMUs contain no per-read sizes or retry histories. Separate challenges, offers, epochs and public selectors leave the cause of the observed difference open.

The current proxy reuses one one-byte buffer in each copy worker. For a successful transfer, every positive recv_into delivers one byte and triggers one sendall. On the seven-flight profile that gives exactly 1,173 and 102 successful copies plus one terminating EOF read per worker. The same rule forwards arbitrary trailing bytes and preserves independent socket half-closes. The regression exercises whole-flight and fragmented delivery and checks the buffer identity, read and send counts, byte order and EOF. A real socket-pair test closes the service write side first and checks that late client bytes still reach the service. Closing the service socket entirely propagates a forwarding error.

These counts cover post-offer Python copy operations. The header and body reads for the challenge and offer, blocking and retries inside socket operations, thread scheduling, and total retired instructions still require separate accounting. Both measured totals above belong to the historical proxy. The original fragmented relay regression can be rerun from commit `74a8d8e7`.

Run the signed comparison with the pinned verifiers in the proof environment.

```sh
cd proof/v3-oblivious-inference
python3 host_relay_io.py recipient-pair-v2-fixture recipient-pair-v2-fixture/guest-image.json \
  "$V3_BOUND_RECIPIENT_VERIFIER" "$V3_OFFER_VERIFIER"
python3 -m unittest -v test_host_relay_io
```

## Replayed hardware runs with the fixed-copy relay

Both fixtures completed on the enrolled two-guest Nitro pair. In the run pair with terminal counters, the complete three relay lifetimes retired 6,589,443 host-user instructions for admission and 6,590,011 for refusal (refused minus admitted **+568**). The signed service offers were 4,670 and 4,668 bytes respectively. The five fixed post-offer flights retained the same widths. [Terminal captures](recipient-pair-v2-byte-relay/terminal)

A second pair used live PMU sweeps at task births. Comparing the same two observer-defined cuts, after proxy birth and after the first teardown subprocess birth, gave the following results. In each arm the lower and upper host bounds coincided across all included task lifetimes. [Interior captures](recipient-pair-v2-byte-relay/swept) · [Sweep replay](host_birth_sweeps.py)

| Instructions during exchange | Admitted | Refused |
| --- | ---: | ---: |
| Three complete host relay lifetimes | 6,592,170 | 6,587,720 |
| Entire observed host tree between cuts | 6,948,311 | 6,947,342 |
| Enrolled recipient callback and parent wipe, conditional minimum | 34,999 | 35,002 |
| Host plus recipient, conditional minimum | 6,983,310 | 6,982,344 |

The host exchange difference in the swept pair was **−969** retired instructions (refused minus admitted). These are individual measurements with public fixture selectors, distinct challenges, signed service offers and different guest lifetimes. A single pair does not establish a distinguishing probability. The recipient minima follow from successful signed execution and the enrolled ABI witnesses. The service guest and the rest of the recipient execution remain unmeasured. [Guest floor and signed replay](guest_exchange_floor.py)

Run the signed sweep and guest-floor commands in their linked proof notes with `recipient-pair-v2-byte-relay/swept` as the archive and `recipient-pair-v2-fixture/guest-image.json` as the recipient identity. The terminal records use the same identity and the existing `host_task_lifecycle.py check-counted-pair` command.
