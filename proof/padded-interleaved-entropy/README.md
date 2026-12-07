# A shared entropy stream across overlapping calls

Suppose a bounded execution has reserved a finite set of distinct byte positions, labeled by worker, draw, attempt and offset. A scheduler can choose any remaining position after seeing the labels and values of all earlier returns. It may stop after any prefix. If the complete byte stream is jointly uniform given the fixed initial inputs, the acceptance count of every test of that stopped history is identical in these two executions.

- The returning call consumes the next byte of the shared stream.
- The returning call reads the byte reserved for its own position.

The theorem permits a worker to resume after another worker returns. For example, after one worker rejects a context word, the policy may consume another worker’s coordinate bytes before resuming the retry. The labels encode the caller’s allowed positions. The policy represents choices available before the next byte is read. A fixed environment and its earlier feedback can be incorporated in that policy. A missing or out-of-range choice stops the history. [History equality and counting proof](interleaved.rs)

The proof constructs both directions of the rearrangement. Reading a reserved cell places its byte at the next stream position. In reverse, the previous returned history selects the cell that receives the next stream byte. On a stop the two maps preserve the remaining bytes in order. They are inverses on the complete finite sample space, including tapes on which the first action stops. The separate full-law theorem therefore also applies to a test that scores unused reserved cells in a mathematical coupling. With an alphabet of size 256 and a positive denominator, the acceptance counts give equal probabilities. [Finite counting measure](../padded-service-tapes/count.rs)

This extends the successive-worker tape argument to arbitrary causal orders of returned cells. Connecting it to the bounded-retry application requires the release’s cell layout and word decoder, an account of the scheduler’s information at each return, and the real provider’s joint distribution under the selected conditioning. A pending call need not supply a byte. If its eventual completion order depends on unrevealed values, or an error consumes or discloses otherwise hidden bytes, that behavior needs its own model. [Successive service workers](../padded-service-tapes/README.md) · [Executable retry selector](../padded-retry-selector/README.md) · [Application bound](../padded-retry-application/README.md)

Run the checker in the repository’s pinned Rust and Verus environment.

```sh
python3 -B proof/padded-interleaved-entropy/check.py > /tmp/padded-interleaved-entropy.json
```

The checker strictly compiles the original finite counting theorem and the adaptive rearrangement together. Its controls change the returned cell, drop the suffix at a stop, and reuse a consumed stream symbol. [Checker](check.py) · [Strict verification receipt](evidence.json)
