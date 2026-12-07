# Executing the bounded retry selector

For one worker, `worker` takes the original context weights and ticket bound plus two ordered tapes of little-endian byte words. It scans the context words with the existing arbitrary-width weighted selector until it reaches an accepted rank. It then scans the coordinate words independently and returns the chosen context and the original accepted coordinate bytes. A failed context stops before the coordinate scan. Both scans take time polynomial in the explicitly supplied input size. They do not enumerate the product of the worker's choices. [Executable selector](selector.rs) · [Weighted selector](../padded-trial-sampler/wide.rs)

For every well-encoded input, including an empty tape or zero-weight rows, the theorem equates the result with applying the bounded retry law's first-accepted-word rule to both tapes and then the original ticket selector. The helper also identifies the accepted attempt index and proves every preceding word was outside the allowed range. This gives the per-worker selector executable semantics for the joint counting theorem. Its input tapes are provided by the caller. Relating them to OS or device returns under the actual scheduler, and accounting for observations of the retry process, remain deployment obligations. [Joint counting theorem](../padded-rank-joint-law/README.md)

Use the Python, Rust and Verus environment specified for the joint counting theorem and run from the repository root.

```sh
python3 -B proof/padded-retry-selector/check.py > /tmp/padded-retry-selector.json
```

The checker rebuilds the native dependencies, strictly verifies and compiles the selector with the original counting and ticket-selection proofs, and requires verification to reject stopping at the first rejected word and returning coordinate zero's word after a later successful attempt. [Checker](check.py) · [Evidence](evidence.json)
