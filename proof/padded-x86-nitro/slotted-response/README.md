# Enclave-side buffered response candidate

This x86 development image places the release gate inside the guest, between
the padded protocol's sealed-frame writer and the VSOCK stream. After the
Noise handshake the gate counts positive reads through the last byte of the
public fixed-width request. The clock sample immediately following that
guest read starts a **2.2-second** slot. The first response write waits for
the monotonic deadline. Later writes, retries and receipt reads follow the
original protocol. An ordinary refusal after a complete request also waits
before returning to the enclosing service, which can close the stream.
A truncated request never arms the slot. Late computation sends its genuine
result as soon as it can. The slot was chosen as a development parameter
using the earlier two-token Qwen measurements. A late result counts as an
exception for timing analysis. The gate exports no per-request timing flag.
[Implementation](release_slot.rs) · [Padded service integration](stage.py)

## Two non-debug launches

The stock client submitted public `hello` with a two-token budget. Both
sessions returned `Hello!`, completed the receipt and restored the host's
original inventory and huge-page count. The independent replay checked the
candidate PCRs, signed offer, client executable, complete wire transcript,
receipt, and launch ID. It rejected the other launch's challenge in both
directions. In each trace, the parser follows the VSOCK inode connected to
the enrolled CID and locates the request and response in stream order. Its
parent-clock interval begins at entry to the send containing the final
request byte and ends at estimated return of the first receive containing
response bytes (traced entry plus syscall duration).

| Trial | Parent interval | Bytes in first parent response receive |
| --- | ---: | ---: |
| 1 | 2.201157 s | 4 |
| 2 | 2.200675 s | 8,192 |

This parent interval includes request delivery, scheduling, transport and
tracing overhead. It cannot distinguish early computation followed by a
sleep from computation finishing just after the slot. Neither the guest's
exact request-return instant nor a worst-case upper bound on wakeup lag
follows from the trace. [Hardware receipt](hardware.json) · [Capture archive](trials.tar.gz)

The [model theorem](../../padded-v2-execution-kernel-overlap/buffered_release.rs)
gives identical timing and size histories when both sealed frames are ready
by the same modeled slot and both transports realize the same public turns.
Applying that result to this binary still requires coupling the guest
request-return anchor, wakeup and transport capacity to the simulator under
every allowed host. Charge misses, abnormal exits and any observable
pre-release contention, including on stopped paths. The two observed first
receive sizes already require a model that permits fragmentation. Private
delivery, receipt and full release qualification still use their own
obligations. The changed executable and PCRs require a new approved release
selection before deployment.

## Build, test and replay

On the configured x86 Nitro parent, supply the original reference bootstrap
EIF and Qwen BF16 weights to the clean build. It stages the pinned padded
protocol, builds the service in the pinned offline Rust image, assembles
the EIF, and compares its independently replayed measurements and member
digests to the [candidate image receipt](image-evidence.json). The
[candidate development policy](policy.json) identifies the new binary,
weights, tokenizer and measurements.

```sh
p=proof/padded-x86-nitro/slotted-response
"$p/build.sh" "$NEW_BUILD_DIR" "$REFERENCE_EIF" "$QWEN_WEIGHTS"
rustc --edition=2021 --test "$p/test_release_slot.rs" -o "$WORK/test-slot"
"$WORK/test-slot"
python3 -B "$p/launch.py" "$NEW_BUILD_DIR" "$CLIENT" "$WORK/new-trial"
```

To verify the two saved launches, use the pinned proof environment and
the rebuilt offer verifier from the x86 development campaign.

```sh
source scripts/env.sh
trials=$(mktemp -d)
tar -xzf "$p/trials.tar.gz" -C "$trials"
python3 -B "$p/replay.py" "$CLIENT" "$REBUILT_VERIFIER" \
    "$trials/trial-1" "$trials/trial-2" > "$trials/hardware.json"
cmp "$p/hardware.json" "$trials/hardware.json"
```
