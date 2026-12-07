# Three fresh starts for the two-token public test

Use the existing development bundle, emulated ARM64 client, pinned policy and x86 Nitro service identified in [the pilot record](two-token-session.json). Use the same loopback collector with the public input `hello` and token limit two. The pilot and preparation runs are outside this prospective campaign.

Run exactly three consecutive attempts from new enclave starts with the existing local launch procedure. Number them 1, 2 and 3 before reserving memory. Use a separate directory per attempt. Start each after the preceding attempt has cleaned up. If safe cleanup fails, stop and give zero credit to any remaining slots. Do not replace a failed attempt or change the client, host procedure or test based on its result. Ordinary background work may continue. The observer uses the existing 240-second session deadline.

Give an attempt one credit only if its archived, successfully replayed session proves a four-byte response header on the addressed connection announcing 26 through 314 ciphertext bytes. Require a matching client receipt, successful client and relay exits, and a measured non-debug launch for this positive witness. A startup failure, timeout, missing archive or incomplete witness receives zero credit. Zero credit can therefore include a header that arrived without a verified receipt. Preserve the original launch and archive digests, all three slots, and the final enclave and memory state.

The campaign event is **three credited starts**. Under a comparison law where the conditional chance of a qualifying header on each designated read is at most `q = 578/65,536` given all earlier trials, the chance of this event is at most `q³`. Iterating the conditional bound proves the product without assuming independent startup failures. The fair-word stock theorem supplies the single-read ceiling when each trial uses a fresh draw and its public read faithfully represents the selected length. Applying it to the observed network read also requires correspondence between the scheduled game read and the addressed wire header. Publish the credited count whatever its value. This development campaign has no production sampling law or independent release witness. [Game bound](../response-token-budget/stock_range.rs) · [Archive verifier](two_token_session.py)

Frozen inputs are SHA-256 of the pilot record, collector and local launch procedure respectively.

```
0bc6dee6df93c4b4c591dfa2579d103233b0a8ff868119d139e71f3456299c96  proof/v2-arm64/two-token-session.json
6a503a006646eec3b8c56de020fa5d272febdf1e954ef5794e7e75d9b07fe230  proof/v2-arm64/two_token_session.py
4605cefa8085af9c7a8b3d1868edad2669eaffd2cd800579effb276854558f15  target/v2-arm64/two-token/run.py
```
