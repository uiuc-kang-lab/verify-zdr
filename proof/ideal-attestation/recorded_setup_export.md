# Public export of a sequential acquisition

`recorded_setup_export::acquire` invokes the original sequential acquisition once. It returns the same reached driver and sealed port for the existing suffix, plus a public document. The encoder consumes the real transcript from that call. It borrows the format label already stored in the reached object. It records the result of the public handoff predicate on that label.

A document decodes to the complete `sequential_driver::visible` transcript, the original sequence of format values, and the handoff decision. The proof also fixes the canonical tag numbers, address and order padding, and the byte encoding of every label item. The generic label codec must generate bytes that are a deterministic function of its public value and decode to that value. The included u16 codec uses exactly two network-order octets. The public record's input consists solely of the transcript and public label. The challenger, its word stack, issuer capabilities and private slot tables stay in their existing owners.

The batch collector processes supplied initializer occurrences in order under one public policy and limit. Each occurrence has its own issuer, challenge book, port and words. For any aligned sequence of original integer weights, `histogram` proves row-by-row equality of its weighted public documents and the projection of the original setup-population records. It also proves equality for every natural-valued public test. This includes duplicate tickets, zero weights, refusal, silence and closed handoffs.

`reconstructed` is a proof function with an additional private initial seed argument. It replays the public order stream from the configured scheduler limits and evolves the same challenger on the recorded addressed packets. `restore` proves that its result equals the complete reached row, including the queue and residual words. `capture` instantiates the existing Draw capture condition when each entropy ticket is bound to that starting seed, acquisition policy, format, issuer provenance and reconstructed row. Establishing those bindings for a particular challenger and the original weights for a deployment still requires evidence. Reconstruction needs the private initial seed. The public export supplies neither that input nor an open-handoff residual certificate.

## Standalone fixture

The file `recorded_setup_export_samples.json` contains five occurrences from one deterministic toy setup. Their original weights are 3, 2, 1, 1 and 0. Four distinct documents have positive mass. The fixture exercises two Ready contexts followed by a limit, an issuer denial, a silent second Ready reply, and a policy stop after the first public key. It consumes each actual retained object in the original suffix and independently exercises an empty batch and a scheduler epoch refusal. The checker regenerates every order, address, selected argument, offer, response byte and label from a separate description of this fixture and checks the complete JSON. This finite law is a test input.

The root fields are `version`, `scope`, `label_codec` and `rows`. Each row consists of `attempts`, `end`, `history`, `handoff` and the separately supplied `weight`. The end text is Limit, Policy or Terminal. History is the sequence of lowercase hexadecimal label encodings. Empty octets are an empty string. A missing offer or a silent packet reply is JSON null.

Each attempt contains the original request (challenge, four deployment digests and request/response limits), a numeric result, an optional offer, an order array, and a packet array. A present offer contains the complete claim (context, challenge, public key, four deployment digests, limits, binding) and the entire canonical public offer byte string.

| Numeric field | Representation |
| --- | --- |
| Result | 0 InvalidLimits, 1 ConfigurationMismatch, 2 MalformedChallenge, 3 StartRefused, 4 StartSilent, 5 StartFeedback, 6 EpochRefused, 7 ContextRefused, 8 ContextSilent, 9 MalformedKey, 10 ContextFeedback, 11 Denied, 12 IssueFailed, 13 BadEvidence, 14 PrologueRefused, 15 PrologueSilent, 16 MalformedReady, 17 PrologueFeedback, 18 Ready |
| Channel | 0 Start, 1 Context, 2 Prologue, 3 ResponderFlight, 4 ResponderReceive, 5 ResponderSend, 6 InitiatorFirst, 7 InitiatorFinish, 8 InitiatorSend, 9 InitiatorReceive |
| Command | `[0,0,0,0]` Epoch, `[1,0,id,0]` Attempt, `[2,channel,id,0]` Ask, `[3,channel,id,feedback]` Feedback. Feedback is 0 Output, 1 Leaked or 2 Abandon. |
| Action | `[0,0,0,0]` Refused, `[1,0,id,0]` Enrolled, `[2,0,0,0]` Recorded, `[3,channel,context,session]` Forward |
| Packet call | `[channel,context,session]` with the original zero-based coordinates |
| Packet address | `[0,0,0,0]` Root, `[1,i,0,0]` Context, `[2,i,j,0]` Session, `[3,i,j,k]` Message with the original one-based coordinates |

An order is a pair of its command and action. Packet arguments carry one of `["unit"]`, `["prologue",binding,challenge,offer]`, `["peer",key,body]`, `["send",body,original,counter]`, or `["receive",counter,body]`. Every byte-valued field in this JSON is lowercase hex. The handwritten JSON text transport is checked on the concrete fixtures. The Verus theorem covers the typed document, normalized wire fields and codec laws. A consumer can compare the four public row fields with its acquired population under the same public field/label convention. Its hidden residual and weight provenance have separate obligations.

Run `python3 proof/ideal-attestation/check_recorded_setup_export.py --verus "$ZDR_VERUS"` in the pinned environment.
