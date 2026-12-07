# Archived V3 application security with response-length disclosure

This historical experiment and its proof receipts describe the superseded length-release interface. The active [V3 experiment](security-experiment-v3.md) targets bounded oblivious inference.

V3 inherits the real service, the restricted measured responder, the private client interface, the resource accounting and the stopped-execution observations of [V2](security-experiment-v2.md). It adds one piece of information to the simulator's interface. This is a target for a full application theorem. Production qualification and the theorem for complete executions remain open.

## What the simulator receives

For each admitted request, the protected functionality runs the genuine handler under that request's limits, model and cancellation schedule. At the first successful prepare operation it retains the immutable, encoded response privately and releases its exact length in bytes to the simulator. The release identifies the active public context, attempt and socket. These identify an already scheduled request. The private request-ID octets, status, tokens and response contents stay inside the functionality.

The length counts the complete plaintext protocol record, including its ten bytes of overhead. A canonical empty-body result therefore discloses ten, including when the handler produces that record for a terminal error. A refused operation, an outstanding invocation, or a failure that produces no record issues no length. In particular, admission alone cannot trigger disclosure.

## When the simulator can use it

Prepare and response submission are distinct activations. Successful prepare releases the length once, before the simulator chooses or seals a dummy response. The simulator can remember that number. The authority to submit belongs to the same pending request and can be spent once. Changing sockets, replaying an activation or using a later request with the same length cannot transfer that authority. A system that recycles socket numbers must distinguish their live attempts. Other requests may advance independently.

Disclosure adds no packet or header write to the real service. The privacy claim permits the simulator to use the length in its subsequent observable behavior. If execution stops after prepare and before the first header byte, V3 already permits knowledge of the length. A stop before successful prepare earns no such disclosure. At a partial write the host still sees the actual prefix and I/O outcome. The private client receives the retained answer only under the existing addressed receipt rule. Learning the length authorizes neither delivery nor a claim that a write succeeded.

## Completing the theorem and returning to length hiding

The application proof must connect each release to its genuine parked result, give the simulator the event in its own history before its choice, and compose independently scheduled requests with the packet game, private deliveries and resource bounds. Request-side leakage, handler timing and cancellation, entropy and provider assumptions, and correspondence to the release executables retain their existing obligations. A functionality test or a response-sizing lemma establishes only its covered step.

V2 retains the original response-submission deadline. To recover that guarantee later, replace the V3 length input with a construction using only the V2 history available by that deadline, or revise the protocol and prove the new framing and observation law. The authentication, receipt and result-origin arguments can be reused where their premises continue to hold. A completed V3 theorem alone would give no length-hiding guarantee.

## Checked components

The private coordinator derives the addressed count from the actual retained result and sends a dummy response through the original peer's gate on a later consuming call. The joint experiment checks each activation separately, projection at a pre-header stop, preservation of other addresses and the transfer of a published request's true record into a protected receipt queue. [Private coordinator](../proof/v3-length-disclosure/README.md) · [Joint experiment](../proof/v3-length-experiment/README.md)

The comparison application's session table now implements both activations. It checks context, attempt and socket before preparing, preserves the other sockets' outstanding releases, and sends a published ciphertext of precisely the disclosed count plus its authentication tag. [Application verification](../proof/v3-application-length/README.md)

Two executable adapters now connect those application calls to the protected witnesses in the joint game. The prepare witness uses the actual parked record, and the later submit witness uses the actual publication outcome. Suppression spends the notice without installing a private answer for receipt processing. The adapters require synchronization at their entry points. Proving that every reachable scheduler prefix maintains it remains open. [Joined transition proof](../proof/v3-application-experiment/README.md)

For finite prefixes of prepare and submit actions, the session invariant now synchronizes every live address and its exact held bytes, starting at the actual session constructor. A separate receipt poll calls the original comparison application's completion method and privately delivers the queued record to the same attempt and context when its receipt writer finishes. Its remaining premise is continuity of the published record through intervening scheduler actions. [Session invariant](../proof/v3-session-invariant/README.md) · [Receipt completion](../proof/v3-receipt-completion/README.md)

The receipt writer proof now preserves the published bytes and recipient across any finite sequence of transfers and I/O returns on that writer. Positive transfers return the addressed writer's actual byte slice. A final private poll either consumes that same record once or retains it in the game queue. Other families of scheduler actions still need corresponding preservation and observation proofs. [Receipt writer prefixes](../proof/v3-receipt-writer/README.md)
