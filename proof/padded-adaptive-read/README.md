# Public stopping during a padded frame read

A public observer can decide whether to request the next byte after seeing each prefix, including the empty prefix. Two frames that agree through the observer's first stop yield the same stop position under the same public budget. The proof allows both the stop rule and the budget to depend on prior public context. [Causality and reader](read.rs)

The executable reader takes a ciphertext body, derives the four-byte outer length header, and checks the stop rule before each additional byte. It returns exactly the observed prefix. If it returns `k` bytes, it reads exactly `max(0, k - 4)` bytes from the body. The check covers reads within the model's slice and excludes operating-system I/O, elapsed time and the cost of the caller's rule. The model clips the public budget to the frame length. The executable takes that clipped budget as an argument.

The same observer and vote apply to both stock traffic operands. The verifier identifies the observed frame byte sequence, including the full 16-byte serialized tag, and carries the existing equality of ideal acceptance counts and two-term real count bound through this observation. A caller that submits no query passes `None` to the vote. Stopping immediately on an issued frame passes an empty prefix. The enclosing analysis covers one admitted packet under its existing fresh-key assumptions. [Adapter](game.rs) · [Traffic proof](../padded-traffic-privacy/README.md)

Run `python3 -B proof/padded-adaptive-read/check.py EXPORTS` in the pinned proof environment. The replay builds the reader, exercises 45 native cases, verifies the joined game and checks four mutations. [Receipt](evidence.json)
