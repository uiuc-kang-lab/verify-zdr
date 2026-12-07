# EOF during the client's second Noise flight

After the selected ARM64 client has written its first flight, EOF at any of the 52 proper offsets in a second flight framed as `00 00 00 30 || 48 bytes` returns the original I/O error. The production caller follows its error path before the request and private-output calls. On the packet scheduler, the corresponding client attempt retains its earlier first-flight call and can never make another addressed game call. Other attempts can continue.

| Bytes already consumed | Next native read | On zero return |
| --- | --- | --- |
| 0–3 | Remaining bytes of the four-byte header | Return I/O error |
| 4–51 | Remaining bytes of the 48-byte body | Return I/O error |
| 52 | Frame complete | The full-frame control reaches Noise finish |

## Native and source evidence

The existing ingress proof connects a completed native first-flight write to second-flight reads. This checker reruns its symbolic progress, zero and EINTR cuts for both selected Linux syscall routes, its initial/header transitions and four ordinary cleanup layouts. The selected reader is `0x384398`. On EOF the underlying connector writes I/O code 3 and error discriminant 2 in the original return slot. The production caller proof executes the real wrapper's stack setup and binds that slot to the one read after the call at `0x389f14`. Through the ordinary conversion, allocation and cleanup helpers, it returns the error to the exact CLI call at `0x38a8ec`. The native constructor’s success arm supplies a nonnull provider data word. Four wrapper cleanup shapes cover the possible optional destructor and owned allocation; the original provider pointer and layout are checked on the respective calls. [Native caller proof](caller.py) · [Original ingress proof](../model-decoder/second_flight_ingress.md)

The checker follows both branches of cleanup conditionals from the CLI's error arm at `0x38a85c`. This subgraph contains 59 original instructions and excludes the normal request and private release sites. The native result covers ordinary helper returns, valid owned layouts and saved registers, stable live storage, and the selected non-reentrant cleanup callbacks. The graph allows process exit as a terminal call. Physical cleanup and process termination require their own evidence.

The source theorem starts with the actual first-flight flush on the named attempt. It relates each positive native read, including arbitrarily fragmented headers and bodies, to the ordinary scheduler's exact buffered bytes and next read extent. EINTR retains the same cursor. A terminal zero on any proper prefix closes this endpoint. The original terminal-owner theorem then excludes all subsequent client calls at this attempt across any finite schedule. `stop_at_offset` constructs all 52 proper cuts directly from the successful first flush. [Cursor proof](cursor.rs) · [Terminal-owner proof](../partial-session-cancellation/README.md)

For each offset on QEMU `max` and `cortex-a53`, an inherited local socket supplies a prefix of the public reference reply and a write-side EOF. The fixture checks the original emitted first flight, every actual `recvfrom` requested size and return, the total sent and received, and the connector's two returned error bytes. A complete reference flight on each CPU returns the original direction keys and saved transcript. The same per-syscall fragments and bytes are then fed into the compiled scheduler. The monitored fixture counts its genuine earlier publication and any later calls on that attempt. It uses the published key agreement and a post-approval Ready checkpoint. The production wrapper/CLI branch is checked separately on original instructions. [Guest workload](guest.py) · [Scheduler replay](runtime.rs)

Applying the result to deployment requires the successful native first write and source flush to refer to the same attempt, and the same ordered stream fragments and EOF to reach the addressed scheduler. Neither the disposition of another endpoint nor a distribution on production schedules follows from this client-side return.

## Replay

Use the pinned client, Clang, Rust LLD, QEMU, Capstone 5.0.6 and Triton with Z3 and Bitwuzla. The temporary directory must support execution and local Unix socketpairs.

```sh
source scripts/env.sh
python -B proof/native-partial-handshake-stop/check.py "$CLIENT_ELF" \
  --clang "$CLANG" --lld "$RUST_LLD" --qemu "$QEMU_AARCH64" --check
```

The checker accepts `--sources PATH` for a sparse checkout. Omitting `--check` prints the canonical JSON receipt.
