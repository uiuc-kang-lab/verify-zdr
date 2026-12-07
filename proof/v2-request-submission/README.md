# V2 request submission and its first returned header

The verifier runs the original comparison and honest application implementations with an addressed private input port. The port invokes the selected CLI's bounded UTF-8 reader and inference-envelope encoder when the application reads the private input. It uses the CLI's zero request ID. Erased evidence associates the successful read's input and EOF with its encoded request. The environment selects a socket and a prompt length and tests the four bytes actually returned after the application submits its request.

| Successful submission | First four bytes decoded as a big-endian integer |
| --- | --- |
| Honest application | Actual private prompt byte count plus 33 |
| Fixed stock comparison | Smaller of the previously selected request-body prediction and the authenticated cap, plus 25 |

The difference of eight bytes is the CLI inference envelope. Both arms then add the nine-byte outer request header and the 16-byte authentication tag. The checker strengthens two postconditions on the original executable methods. A successful submission initializes the addressed writer's header cursor at zero. A subsequent four-byte progress operation on that writer returns all four bytes. In both arms the certified request-packet call already occupies the addressed journal row when the environment reads the header. A refusal, silent answer or other unpublished result gives the test no bytes and no passing vote.

The executable comparison pair runs two independently supplied application sessions with the same fixed prediction. For distinct tested prompt lengths, both can pass only if their successful orders have different authenticated caps. The true prompt data, prior history, publication outcome and private callback may differ between arms. For the honest source, a published request passes precisely when the private reader returned the prompt length that the environment selected.

With a common authenticated cap of 16,392 bytes, consider a fresh, independent private uniform choice of 13 bits. The existing 13-bit menu uses 223 plus that value as the byte length of an ASCII prompt and requests one generated token. Its encoded body lengths run from 231 through 8,422. All 8,192 encodings fit the cap. [Verified menu generator](../request-header-source-view/law.rs) Conditional on any one fixed stock prediction, at most one of these lengths can pass the comparison test, even if some requests fail. The ceiling is **1/8,192**. If the honest source emits the full request header with probability *p* for those actual inputs, the test gives a conditional distinguishing advantage of at least max(0, *p* − 1/8,192). The distribution and *p* are experiment inputs, with a separate reach probability needed for a conditional deployment cut. The result concerns the stock request-size strategy. An alternative construction may use any size information legitimately available before its own commitment.

The local proof uses the V2 source model of the selected client's prompt reader, the registered application and raw-port contracts. Mapping accesses, allocations, timing, cryptographic provider behavior and approval success to the release executable remains a separate obligation.

The default checker authenticates the fully verified predecessor sources and compiler exports, verifies both changed original methods and each added module, then compiles both complete augmented crates. It rejects replacing the addressed request read with a receipt read in each arm. Use `--all-bodies` to include the unchanged predecessor bodies in a fresh strict replay.

Run the checker in the pinned proof environment against the registered response-token continuity graph.

```sh
python3 -B proof/v2-request-submission/check_request_submission.py "$CONTINUITY_GRAPH"
```
