# One public event per acquired attempt

`attempt_event_format::acquire::<H>` runs the recorded sequential acquisition with limit `H`, returns its original reached driver and sealed packet port, and exports a public document. Its format records one event for every completed attempt. The event includes the complete public request, outcome, optional returned offer and claim, scheduler commands and actions, addressed packet arguments and actual replies. Silence and a present zero-length reply have distinct encodings. The source of each event is the public projection of that single attempt.

For every public attempt, `roundtrip` proves that decoding its event recovers every field. For any two histories and any shared prefix, `prefix` proves equal events throughout that prefix regardless of the subsequent attempts and endpoint reasons. The sequence has the original attempt count, and decoding it returns the entire ordered attempt history. Every original-history test can therefore be applied to the recovered attempts. The exporter generates the history at acquisition completion. Equivalence to a streaming implementation with byte-level early observations would require a separate timing argument.

`terminal` uses the actual acquisition policy path. A final non-Ready outcome gives Terminal, including at the limit. Otherwise reaching the limit gives Limit. An earlier stop gives Policy, including a policy that stops on an empty history or immediately after Ready. The concrete gate resumes only at a nonempty Limit endpoint whose last attempt is Ready. The stopped vote is true precisely on Terminal. A zero limit produces an empty Limit with a closed gate. `document` binds the serialized labels and these decisions to the actual returned object. The batch wrapper preserves occurrence order and the predecessor's document/held-object relation. Its existing weighted histogram applies to arbitrary supplied multiplicities, including duplicates and zero. The protected challenger, residual words and scheduler remain with the reached object.

## Wire format

Public documents follow the schema in `recorded_setup_export.md` with `label_codec` set to `attempt-event-v1`. Each history entry is a lowercase hexadecimal string. Its first octet is the public outcome code (0 through 18). The remainder is one canonical term, with the grammar below. `prefix_free` proves that equal encodings followed by arbitrary suffixes have equal terms and equal suffixes. The proof and the executable writer use the same little-endian u128 specification.

| Tag | Payload |
| --- | --- |
| 0 | Empty |
| 1 | One octet |
| 2 | Exactly 16 octets, unsigned little endian |
| 3 | Exactly 32 public digest or public key octets |
| 4 | One term |
| 5 | Two consecutive terms in order |

A four-field tuple is a binary pair of binary pairs. An array uses empty for zero elements, unary for one element, or a binary split after the first floor(length/2) elements. Octet buffers use that array rule. The body tuple contains request, optional offer, orders and packets. All discriminants, field order and padding follow `make`, `packet` and the independently implemented `attempt_event_format_codec.py`. Encoding a completed public attempt requires linear space/time in the represented data and uses balanced sequence trees. Resource accounting for a selected deployment also needs concrete costs for allocation, observing all published bytes and the suffix.

## Replay and scope

The standalone `attempt_event_format_samples.json` contains exact public captures for a deterministic toy acquisition with supplied weights 3, 2, 1, 1 and 0. The Rust fixture runs the original issuer, policy, public packet ports and same-input ticket list as the historical u16 fixture. The Ready, denied, silent and policy-stop paths produce 2, 2, 2, 1 and 2 events. They share their earlier public events whenever their observed attempts agree. Each reached object is consumed by the existing sequential suffix. Additional executable cases cover zero capacity, zero horizon, an empty-policy stop and an empty batch. A second implementation reconstructs every event from the independent public oracle fixture and parses the captured bytes back to the original attempts, checking lengths, ends, gates and weights.

Run `python3 proof/ideal-attestation/check_attempt_event_format.py --verus "$ZDR_VERUS"` for the strict proof, controls and compiled replay. The independent codec also accepts `encode FILE` for a public attempt object or `decode FILE` for a JSON string containing one event.

The historical u16 terminal summary and its earlier evidence remain independently reproducible. This richer attempt-by-attempt format defines a different public observation experiment. Using it for a deployment requires the actual deployed public observer and event convention, a justified law for the tickets and the measured state handoff, an authorized release, and security evidence for the selected challenger. These seven toy units supply software examples and no production probabilities.
