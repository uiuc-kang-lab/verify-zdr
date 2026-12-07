# Addressed event source for the selected V2 client

The replay checks that an execution breakpoint at each of the four qualified prompt destinations identifies just its checked incoming edge in the selected x86 main routine. The same check identifies the local response-completion edge by its destination `0x1ca90a` in the delivery routine. After an ordinary prompt stop, the adapter publishes only the original address and the acceptance bit. After an accepted prompt, a qualified receipt stop marks completion only inside the trusted client interface. The same address cannot produce either event twice. A stopped or exited process retires its outstanding events. [Projection and process binding](event_source.py) · [Prompt cuts](../padded-x86-nitro/prompt-acceptance-cut-evidence.json) · [Local receipt cut](../padded-client-completion-native/evidence.json)

## Trusted x86 controller

1. Check the existing operator signature and selected policy and executable digests. The trusted parent creates the sealed snapshots and owns the exact child execution, starting from its exec stop before any application instructions. Authenticate the executable mapping against the live executable snapshot, use the observed virtual mapping and file offset to derive the PIE bias, and retain the launch lifetime and original enrollment. A numeric PID can be reused. The controller retains ownership of the live child and anchors its per-launch identity to that lifetime. [Selected launcher and snapshots](../../tee/release/run_padded_v2.py)
2. Arm the four relocated prompt destinations as x86 hardware execution breakpoints on the child's main thread. For a candidate stop, require the kernel's hardware execution-breakpoint cause, the recorded thread, the armed instruction pointer, and the original stream binding. The stream can be registered after exec and must be matched before publication. The proof uses the selected client's ordinary control flow and the trusted observer's intact execution and connection identity.
3. Before resuming the child, send the addressed prompt bit through the admitted public interface. Disarm the prompt sites. If the bit is positive, arm the sole local receipt-completion destination on that thread. At that site, repeat the custody checks, mark the original client internally, and disarm the breakpoint before resuming. The public interface never receives the native PC, rejection class, receipt marker or private result. Service confirmation and private-output authorization retain their separate gates.

The controller design keeps the measured executable bytes intact. The synchronous breakpoint stops and observer work can change scheduling, elapsed time and the physical observations that V2 already permits. Any deployed comparison must carry those effects through its real and ideal trace laws. A failure to attribute a stop supplies no event.

## Replay

Run `python3 -B proof/padded-native-v2-event-source/check.py` with Capstone installed. It verifies the image and predecessor pins, checks the unique destination predecessors, and projects generated breakpoint stops at the actual native ELF mappings and socket identities from two signed x86 Nitro exchanges. It checks the empty, refusal, accepted and receipt-complete stopped prefixes and all six interleavings of two accepted dialogues. The original traces observed syscall returns. Breakpoint stops in this replay are generated from the checked sites and were never observed on those launches. Live tracing, registration and notice custody still need a deployed x86 witness. [Native mapping evidence](../padded-x86-nitro/native-write-dispatch-evidence.json) · [Replay receipt](evidence.json)

With the pinned Verus and Rust tools, run
`python3 -B proof/padded-native-v2-event-source/replay_controller.py` to feed
the generated notices into the compiled [joined client controller](../padded-client-event-history/README.md).
The replay exercises 30 prefixes of the two-session trap orders and six refusal
histories. It supplies decoder status, service receipt and output outcomes
through their own fixture callbacks. It includes service confirmation before
local completion, service refusal after local completion, and private output
refusals and retries. [Joined replay receipt](controller-evidence.json)
