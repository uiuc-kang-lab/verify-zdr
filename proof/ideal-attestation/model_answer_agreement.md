# Comparing the real and ideal model answers

The product runs the selected registry’s actual private delivery and the ideal owner’s dummy-wire exchange and redemption. It retains both original returns. A ghost observation carries the typed body length obtained from the ideal pending answer. The wire protocol receives its existing inputs. [Executable product and record theorem](model_answer_agreement.rs)

The comparison applies when the real return is qualified, the ideal return releases an answer, and both name the same recipient and true request. For two successful model invocations, the theorem also uses equal workspace shapes and equal sizes of the producer’s output buffers. The negotiated maxima for encoded responses may differ. Each side authenticates its source bytes under the same selected digest. The checker stages the two production-derived implementations together and verifies their common dependencies. [Real delivery](selected_delivery_observation.md) · [Ideal completion](ideal_private_completion.md)

* If both invocations succeed with identical authenticated model bytes, the entire addressed records agree and the real record length is ten plus the ideal body length. The production determinism proof uses tokenizer formatting and encoding, generation, and decoded output. The theorem permits different prior caches, scratch contents and callback histories. It takes neither equality of completed byte counts nor equality of output bytes as an input.
* Equal rejection, cancellation or failure yields the same ten-byte role, true ID and status record. These cases require no equality of model bytes, buffer contents or capacities.
* Different completion classes produce different private records, including when both bodies are empty. Conversely, differing records or differing real and ideal lengths under the alignment above imply different actual completion classes, or two successful invocations with distinct loaded byte strings sharing their approved model digest.
* A private return on only one side differs from an empty observation. When neither side releases anything, their private observations agree. An unmatched real return retains the established failure classification from its exact pre-delivery state.

The completion class comes from the actual producer result. Its wire code follows from the production encoder, including the successful text bound on the number of bytes. The encrypted status stays private. Probability of divergent completion classes, public cancellation and length scheduling, misrouting, one-sided release and a hash collision still need a deployment coupling. The product implements a source comparison for these obligations. It also assumes the established resident primitive, native arithmetic and ideal I/O contracts.

The executable fixture opens local Noise sessions with the existing test evidence provider. It authenticates the pinned 1,192,099,840-byte checkpoint for each side, runs independent producer invocations and uses the production response encoder for the source comparison. The approved ideal client uses its full dummy-wire path and its successful receipt flush. Both sides return the private `Hello` record under `true-ID!` and agree on two actual rejected requests. Cancelling the source invocation on that same successful input produces the ten-byte status-2 record. Seven separate wire failure sessions suppress the ideal return. The fixture exercises the producer and encoder directly on the source side. The universal product verifies the registry capability call. [Fixture](model_answer_agreement_vectors.rs) · [Evidence](model_answer_agreement_evidence.json)

Run the checker from the repository root with the pinned Verus and Cargo toolchains, the cached Rust dependencies and the selected packed checkpoint.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_model_answer_agreement.py --weights /path/to/weights.bf16 > /tmp/model-answer.json
cmp /tmp/model-answer.json proof/ideal-attestation/model_answer_agreement_evidence.json
```
