# Counting native client calls from public instruction locations

The monitor takes a thread selection and an instruction address. From one request-entry address and twelve transfer destinations in the pinned ARM64 client it reconstructs the first request’s seal, open, Snow encrypt and Snow decrypt issues and returns. It can also identify when the adapter’s clearing call has returned and when the caller has classified an opening as accepted or rejected. These are public control-flow observations in the security experiment. The monitor receives no registers, application buffers, keys or externally supplied call labels. [Security experiment](../../assurance/security-experiment.md) · [Native transfer definitions](../client-provider-prefixes/README.md)

The same address can have two meanings. The error block at `0x385858` can follow a path that has yet to issue an open, or it can follow a returned open whose result was rejected. The monitor emits a rejection there only if it has already seen the adapter return for the scheduled thread. Before it observes the first request entry on a tracked thread it ignores Snow calls made by the handshake.

## Exact finite-prefix result

The executable certificate checker uses the predecessor’s 1,186 native control-flow edges. For each allowed source phase on every edge it checks that decoding the destination address gives the original edge's event. Summarized helpers can remain suspended. Their hidden steps preserve the monitor state. The Verus proof then erases the edge labels, drops uninteresting addresses, and projects arbitrary interleavings to thread selections and address observations. It proves that the executable decoder’s output for each nonzero event is exactly its count on the original execution, for every represented finite prefix. Combining this with the native balance theorem yields issued = returned + outstanding separately for each of the four call boundaries. Each input to the decoder requires constant work and it keeps one phase byte per supplied thread slot. [Verified decoder and projection](monitor.rs)

The input stream must have delivered the selected instruction observations through the cut being counted. If one last access is still undelivered, the true count for an event can exceed its delivered count by at most one. The bound is attained. Immediately before the seal call and after transfer to its first instruction, the public words already delivered can coincide if that destination is still pending. The seal issue count is zero at the first cut and one at the second. This distinction also applies when the process stops before the next observed instruction.

The deployment premises are a qualified client image, stable assignment of each tracked execution thread to a public slot, faithful scheduling and instruction observations, and the predecessor's control-flow and ordinary helper-return assumptions. Each slot covers one first-request invocation. Thread reuse or concurrent execution on several cores requires the corresponding public lifetime identities and event ordering. A processor may stop anywhere. The theorem covers every prefix represented by the graph and supplies no estimate of its probability. No trusted deployment observer is assumed to have been installed or qualified.

## Replay

On both `max` and `cortex-a53`, the monitor received eight pre-request instruction observations per run and charged none of them. The original socket and numerical checks still produced the same results on nine native cases per CPU. The checker fed the 18 recorded public streams through the compiled decoder individually and in 162 deterministic pairwise interleavings. Those pairwise tests use shuffles of the individual recordings. The all-interleavings claim follows from the proof. Semantic controls hide or relabel a native transfer, remove a context switch, and count every visit to the error block as an authentication rejection. [Frozen receipt](evidence.json)

Use the repository verifier, Capstone, Python cryptography and the selected fixture’s recorded native tools. The native fixture needs local Unix sockets. The temporary directory must allow executable files.

```sh
source scripts/env.sh
python3 -B proof/client-access-monitor/check.py "$CLIENT_ELF" \
  --clang "$CLANG" --lld "$LLD" --qemu "$QEMU_AARCH64" --check
```
