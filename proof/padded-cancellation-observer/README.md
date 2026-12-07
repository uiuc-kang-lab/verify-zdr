# A selected worker’s cancellation poll in the mixed history

An interleaved worker can finish a cancellation query between packet transfers. The padded service captures the descriptor of its one accepted stream in the selected producer. On each callback it polls that descriptor for peer write shutdown with a zero timeout. A negative normal return, or a returned bit for peer write shutdown, hangup, socket error or an invalid descriptor, cancels the generation. The checked source is among the inputs of the unsigned padded build. [Service callback](../../tee/nitro/src/bin/service.rs) · [Build receipt](../padded-arm64/evidence.json)

The checked observer binds a worker ID to its descriptor, issues one entry with its current ordinal, then consumes that pending invocation at return. `sample` calls the kernel interface with the retained descriptor. A normal return advances that same worker’s ordinal once. The disclosure mode fixes what the observer can see.

| Mode | Entry | Normal return |
| --- | --- | --- |
| Hidden | No notice | No notice |
| Result class | Worker and ordinal | Error, zero or ready |
| Decision | Worker and ordinal | Cancel or continue |

A readiness-class report can be identical for different cancellation decisions. The result of the private producer check stays the same under every mode. [Verified observer](poll.rs) · [Earlier registered poll semantics](../shared-responder-v2/handoff_poll.rs)

A delivered notice is encoded with its route, ordinal and permitted class. A reserved reporter’s host adapter decodes only signals for that ID. The interleaved application routes the notice to its local public-command branch. On a reached turn with one available coin it appends exactly one public row, produces no private reply, and preserves the seats, queue and saved party states. The original observer gets the appended row before choosing its next action. This requires an empty reporter inbox and a dedicated route/encoding. Physical attribution of the FD to the worker and timely delivery of the selected disclosure are deployment premises. Ordinary Nitro host visibility of an enclave’s internal poll entry, errno or returned mask has not been established. A host-authored byte string alone provides no provenance. [Mixed scheduler](../padded-interleaved-application/interleaved.rs) · [Reached-turn proof](poll.rs)

## Linked ARM64 check

The available source rebuild produced service ELF `b200063f434a9eef2ecd32ea1501d155d26c2beaa57f830451ff653ef6220e18`. Its 80-byte out-of-line callback calls its own linked `poll` symbol. After relocating the one direct call to the earlier qualified address, every byte matches the independently checked callback. The replay preserves the rebuilt ELF’s load segments and invokes its callback on an actual Linux socket pair. The observed `ppoll` calls use one descriptor, the selected event, zero timeout and a null signal mask. In both musl modes the callback continued on idle and readable sockets, and cancelled after peer half-close and close. The evidence also covers ignored and invalid descriptors. The Verus checker replays the twelve recorded return classes and event masks in ordinal order through the executable observer and checks each public disclosure against the recorded callback result. These are local syscall observations without timing estimates. [Linked checker](machine.py) · [Rebuild receipt](rebuilt-machine-evidence.json) · [Earlier full machine proof](../model-decoder/cancellation_poll.md)

The original unsigned padded service is available in the retained build directory. Its 10,451,688 bytes match SHA-256 `0fb8a980070920b3721d8c250c9006bc05104b7bde60f9d448219c04808d536e`. Its 80-byte callback at `0xb086fc` calls the image's own poll. After relocating the direct call, the callback matches the previous instruction proof. With all original load segments preserved, QEMU replayed both musl paths on the Cortex-A53 and max profiles. Across 24 invocations, the return decisions and guest ppoll counts agreed for idle, readable, half-closed, closed, ignored and invalid descriptors. The runs used host Linux socket pairs. The runtime replay measures the out-of-line callback. [Original-image replay](selected_guest.py) · [Results](selected-guest.json)

The original generator also has two direct inlined calls to poll, at `0xb0c300` and `0xb0c380`. Starting with the captured socket reference in the live frame, symbolic execution follows both pointer loads into the descriptor, verifies the pollfd fields, and checks one descriptor and a zero timeout. At each ordinary poll return, every negative 32-bit result takes the cancellation edge. For every nonnegative result, the edge depends exactly on whether the returned mask intersects `0x2038`. Both sites enter the same cancellation block. Z3 and Bitwuzla checked these cases. Removing POLLERR at either site failed its control. The return rule assumes a valid frame, disjoint live objects and an ordinary ABI return. A deployment still needs the descriptor lifetime and the law for when poll returns and what it reports. [Inline transfer](selected_inline.py) · [Checked edges](selected-inline.json)

## Reproduce

For the formal check, set `ZDR_VERUS` and `ZDR_VERUS_TOOLS` to the pinned Verus executable and tool directory. For the machine replay use a native AArch64 Linux system with GNU binutils and strace. The service-only rebuild also needs Rust 1.100.0 with the AArch64 musl target, the pinned Verus source tree and the locked Cargo packages. The path in the example matches the recorded run; build paths and Cargo cache locations can change the full ELF digest.

```sh
python3 -B proof/padded-cancellation-observer/check.py > /tmp/poll-proof.json
cmp /tmp/poll-proof.json proof/padded-cancellation-observer/evidence.json
python3 -B proof/padded-cancellation-observer/rebuild.py /tmp/poll-source-replay /path/to/verus-source > /tmp/poll-rebuild.json
```

When the exact unsigned padded artifact is available, run `python3 -B proof/padded-cancellation-observer/machine.py /path/to/nitro-service`. This entry point requires its full recorded file size and digest before decoding or executing the callback.
