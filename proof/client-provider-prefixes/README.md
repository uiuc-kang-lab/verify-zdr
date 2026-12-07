# Issued and outstanding native client calls

For any finite prefix of the selected ARM64 first-request control flow, the number of issued calls equals the number of returns plus the number of invocations still inside the call. This holds separately for the seal adapter, Snow encrypt, the open adapter, and Snow decrypt. Distinct requests may interleave. Each invocation contributes at most once to each operation. The proof includes prefixes that end inside a helper or before the caller observes the authentication verdict.

The checker decodes the request, its finish method, both record adapters and both Snow methods in the pinned client ELF. It checks the selected cipher table and the instructions that read each slot. Edges into the seal and encrypt bodies reach 0x5138c8 and 0x5149b8 respectively. Edges into open and decrypt reach 0x5137d0 and 0x514534. The return edge of each Snow method, the return from the adapter’s key-clear helper, the adapter's own return, and the caller's verdict branch each have distinct meanings. The clear marker records return from the selected setter. The earlier numerical receipts supply its key-slot interpretation. [Client record sites and numerical receipts](../native-client-record-sites/README.md)

The graph has 1,063 native instructions and 1,186 edges, including suspended helper calls. The executable Verus certificate checker verifies every edge against its allowed phases. An induction over interleaved invocation steps proves the balance for all finite prefixes accepted by this graph. Replay checks that all 18 prior native traces project onto the graph. Four controls relabel real transfers and must fail the certificate checker. A separate Verus control removes outstanding calls from the equation and must fail verification.

Applying the theorem to a running deployment requires faithful per-invocation edge order, the selected cipher table, and the ordinary call discipline of the summarized helpers. Each such helper may stay suspended arbitrarily long. Its ordinary return resumes its own continuation and it contributes no hidden event of the same invocation. This proof supplies neither a scheduling distribution nor a termination guarantee. [Machine-readable receipt](evidence.json)

With the pinned client ELF, Capstone 5.0.6 and the repository Verus toolchain available, run the following from the repository root.

```sh
source scripts/env.sh
python3 -B proof/client-provider-prefixes/check.py "$CLIENT_ELF" --check
```
