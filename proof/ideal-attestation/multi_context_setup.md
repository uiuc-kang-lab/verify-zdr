# Bounded adaptive setup on a single packet challenger

`multi_context::run` executes a bounded sequence of setup attempts on the same mutable query driver, queue, issuer, challenge history and sealed packet port. Attempt zero calls the existing Fresh bootstrap. Later attempts call Next on that retained state. The policy can stop before its first request or after any successful context. The runner stops immediately at the first terminal outcome or when it exhausts the public horizon.

The policy sees each prior request, diagnostic, published offer, scheduler command/action, submitted packet and public reply in chronological order. Its mathematical choice depends only on those public values, with all byte buffers represented as byte strings. `policy_path` proves the choice of each submitted request from the exact preceding prefix, and distinguishes a policy stop, a terminal status and a horizon stop. `KeyPolicy` is an executable, verified example that stops on a byte of the public key from the most recent Ready result.

## Retained state and exact charges

- `post` identifies the final snapshot and protected state by replaying all accumulated commands and observed packet outputs from the original snapshot and original seed. The total queue and port invocation sequences each extend their actual prior prefix. The scheduler still accounts for the whole queue and its Forward projection equals the charged calls.
- Each accepted call consumes one private word, including a silent call. Enrollment, feedback, refused calls and public policy decisions consume zero. `channel_bound` gives the exact contribution for each channel across all attempts. Start costs at most one call. Each attempted context can contribute at most one Context and one Prologue. Reserving zero words at horizon zero or `1 + 2n` for positive horizon `n` suffices. The port retains every unused word.
- `sourced` inherits the selected-context key, canonical source offer, binding and evidence authorization relation on every offered result. Ready also proves the exact scheduler path and framed challenge/offer response. A repeated public challenge remains admissible.
- For every reached prefix, `retains` identifies all original epoch slots and the complete attempt table as unchanged at the end of the run. After the first attempt, boot state is preserved too. Every earlier Ready keeps its responder role enabled. An admitted initiator attempt targets that same context. Ready context identifiers are strictly increasing. This includes histories that later stop on a failed setup.
- A nonempty sequence ending in Ready is eligible to continue. A policy stop or a horizon stop can leave an eligible context. The application gate may still close it. An empty sequence or a terminal result closes the handoff.

The verifier stages proof-only contracts and calls onto the frozen one-context Rust bootstrap and checks byte-for-byte restoration. The executable operations are identical to the pinned predecessor. The checked query-driver supplement exposes slot preservation and successor-role facts for this specific setup schedule.

## Replay

From the repository root, source `scripts/env.sh` and run `python3 proof/ideal-attestation/check_multi_context_setup.py`. Native fixtures exercise zero, one, two and three contexts, early public-key-dependent stops, repeated and changed challenges, exhausted context slots, silent replies and a previously used Start. They also submit real responder and initiator role calls through the retained port after a completed context, including after a later terminal result.

For a deployment, the existing packet-port semantics, authorized issuer, byte encodings, actual random setup law and efficient execution premises remain necessary. Restricting the policy to the public transcript applies to its specified result. Resource arguments also need to account for executing the policy and retaining the public history.
