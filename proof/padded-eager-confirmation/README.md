# Confirm a service receipt before the observer’s EOF probe

At exact response fill, the source schedule and the ideal planner can process a separately selected service confirmation as soon as an addressed receipt is pending. The public cursor stays at phase four, offset 61,474. A later read still observes the response boundary. The service action leaves the client’s previous private delivery, the writer table and the saved response bytes unchanged. [Confirmation rule](confirmation.rs)

The native theorem consumes the linear capability created when the verified client reader split its result. Its owner must match the selected worker. The strengthened source contract retains the actual bounded receipt reader’s returned bytes (at most 36) and its acceptance bit. Passing those bytes to the pending service action produces the same addressed public event in the ideal and source worlds. The service accepts exactly the four-byte length and 32-byte digest of the published ciphertext. [Native correspondence](native_confirm.rs) · [Original read observation](../padded-receipt-read/observation.rs)

While the service input is pending, its activation is refused and leaves the stored confirmation available. A returned empty stream, partial header or body, or incorrect digest yields a negative confirmation and consumes the pending entry. A matching receipt yields a positive confirmation and consumes the same entry. Every returned case has zero private replies, and a duplicate confirmation is refused. The unchanged client action reuses the one-delivery theorem, including the private recipient, source record and receipt bytes. [Client writer](../padded-eager-delivery/README.md)

The history comparison covers adaptive finite schedules. Starting from related states, each completed non-read activation agrees across the two worlds. The first disagreement, if any, is an unequal public read. The finite application bound and bounded-retry theorem use this updated world pair: they retain the worker cryptographic cost, the real-world mismatch term, the weight of unequal simulated reads, and the failed-tape test disagreement. [History and bound staging](stage.py) · [Bounded-retry theorem](../padded-retry-application/retry.rs)

The source-to-model claim starts at an exact-fill observation bound to the enrolled worker and its pending published ciphertext. Socket-to-ordinal binding, the worker roster law, and the correspondence for other executable actions and ciphertext generation remain premises. No deployment probabilities are estimated.

## Reproduce

Use Python 3.11 or later with `cryptography`, the pinned Rust toolchain and the project Verus release. The [native proof setup](../padded-cutoff-schedule/README.md) also supports an architecture-matched verifier under a container wrapper.

```sh
python3 -B proof/padded-eager-confirmation/check.py > /tmp/eager-confirmation.json
```

The strict checker rebuilds the native imports and checks the source, both worlds, the finite-history comparison and the application bounds. Semantic controls disable pre-EOF confirmation, retain a consumed receipt and force acceptance of any returned bytes. [Checker](check.py) · [Strict evidence](evidence.json)
