# Honest private completion after the dummy client’s receipt flush

An owner submits its private ID and encoded body to the production Qwen producer, built from a checkpoint authenticated against the model digest selected by the client’s approved policy. The functionality retains the resulting response before the public wire exchange. Its witness records the actual producer’s sole invocation on that private body, its output buffer and completion. For any independently selected checkpoint with this digest, the returned record satisfies the production response contract for that checkpoint, or the authenticated source bytes and selected bytes are distinct inputs with equal model hashes.

The public client receives an approved dummy channel, a public address and an authorized request-body length. Its exchange calls the existing consuming dummy-client operation once. The verified I/O history records the outgoing byte positions of successful flushes. A successful exchange has two additional successful flushes, the last at the end of the exact 36-byte receipt frame. That receipt hashes an authenticated response on the approved channel, with the synthetic ID. The operation returns a sealed witness carrying its address and authorized length. A truncated request, failed response validation or failed receipt flush cannot produce that witness. [Dummy client](CLIENT-WIRE.md)

The private coordinator calls the combined operation and routes its addressed return to the private interface. Its release operation consumes the retained record and the flush witness. Both the recipient address and the request length must match. The resulting joint-environment reply carries the true address, ID, status and bytes. On wire failure the private observation is empty. The public responder can separately receive a typed value containing only the authorized response body length. [Joint observer](JOINT-ENVIRONMENT.md)

Ordinary safe Rust introduces a fresh invariant lifetime for every connection through a higher-ranked callback. Its linear factory, pending response, length, approved channel and flush witness have private constructors. The same handle cannot be redeemed twice and another owner’s witness cannot be supplied, including when numeric addresses coincide. Trusted enrollment associates the supplied numeric address with the intended private recipient and supplies the selected policy and receipt-hash implementation. A scheduler chooses when to disclose the permitted lengths, invoke the wire operation or drop a pending return. The proof covers each such local operation and stopped prefix. A shared multi-owner scheduler, a coupled probability law, operator release identity and native cryptographic or arithmetic refinements remain separate obligations.

## Executable evidence

The positive session loads the pinned 1,192,099,840-byte packed BF16 checkpoint, uses the production workspace dimensions, and submits the private prompt `hello` for one token under ID `true-ID!`. The producer returns status zero and `Hello`. The functionality sends only a `ResponseLength` to the dummy responder over a separate in-process channel after the producer computes the record. The receiving peer uses its value, five, to generate five spaces under the zero ID. The fixture checks the 31-byte response ciphertext, its four-byte framing prefix, and the complete SHA-256 receipt. The verified dummy peer checks that the encrypted request opens to the canonical synthetic input. Both response bodies have the same length. This fixture fixes the release schedule for that session.

Two further sessions deliver genuine model rejection records. Seven cases exercise a damaged authentication tag, a wrong synthetic ID, truncated request, response and receipt frames, a failed flush after all receipt bytes were written, and rejected approval. The local evidence provider uses the frozen binding-marker fixture. The proof assumes the stated hash, Noise, evidence-verification, safe UTF-8 conversion and native floating-point contracts. [Published packed-weight selection](../../tee/nitro/local-validation.json)

From the repository root with the registered Verus toolchain, the offline Cargo cache and the selected model, run

```sh
source scripts/env.sh
python proof/ideal-attestation/check_ideal_private_completion.py --weights /path/to/weights.bf16 > /tmp/ideal-private.json
cmp /tmp/ideal-private.json proof/ideal-attestation/ideal_private_completion_evidence.json
```
