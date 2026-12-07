# Stock padded packet workloads

The checker runs the existing traffic encryption tester on the two actual output vectors from `stock::submit` in each direction. It uses the documented public body caps, the stock zero request ID, the eight-token arithmetic prompt, and the reply recorded by the routed Qwen test. The request alternate encodes the empty prompt with one token, and the response alternate encodes an empty success. Each run uses empty associated data and nonce zero. Independent ChaCha20-Poly1305 encryption must reproduce every tag and ciphertext byte. The keys used for these deterministic checks are public fixtures. [Stock operand proof](../padded-stock-operands/README.md) · [Routed model fixture](../padded-routed-replay/evidence.json) · [Traffic tester and signed privacy positions](../packet-traffic-privacy/README.md)

| Per tested operand | Plaintext and authenticated field bytes | ChaCha20 full blocks | Poly1305 blocks | Ciphertext with tag | Complete application frame |
|---|---:|---:|---:|---:|---:|
| Request, either operand | 16,405 | 258 | 1,027 | 16,421 | 16,425 |
| Response, either operand | 61,454 | 962 | 3,842 | 61,470 | 61,474 |

The ChaCha20 count includes counter zero for authentication. Poly1305 processes the padded ciphertext body and a final 16-byte length block. The four runs together fetch 2,440 full blocks, process 9,738 MAC blocks, authenticate 155,718 field bytes, and return 155,782 ciphertext bytes. Framing adds 16 bytes across the four calls. Each old traffic ceiling rejects the new plaintext before the first oracle call. [Executable tester](../packet-traffic-privacy/tester.py) · [MAC implementation](../packet-exposed-tester-work/tester.py) · [Checked totals and controls](evidence.json)

## Guarded metered integrity leaves

Using the original signed primitive coordinates and the existing two-epoch, three-attempt, 64-command example, the checker extracts the four new traffic widths from the verified padded guard. The two handshake rows retain their empty plaintext, 16-byte tag and 32-byte associated data. For each leaf it applies the existing ideal random-function inequality to the new domain. With degree `d` and at most `q` candidate opens, the numerator is `8 d q` over `2^106`. [Metered vector](../packet-resource-frontier/metered-example.json) · [Guard](../padded-packet-guard/README.md) · [Signed CryptoVerif bindings and Poly1305 root count](../packet-exposed-integrity/README.md)

| Signed leaf | Weight | Opens | Degree | Full-block query ceiling | Ideal numerator before weight |
|---|---:|---:|---:|---:|---:|
| 19 request | 4 | 1 | 1,027 | 259 | 8,216 |
| 21 response | 4 | 1 | 3,842 | 963 | 30,736 |
| 22 second flight | 4 | 1 | 3 | 2 | 24 |
| 30 first flight | 6 | 3 | 3 | 4 | 72 |

The four weighted ideal terms sum to **156,336 / 2¹⁰⁶**. The extra four bytes on each traffic plaintext keep it within the previous 16-byte MAC and 64-byte stream-block ceilings. The new domain digest binds the padded dispatcher, stock operand proof, metered vector and recomputed leaf rows. The calculation takes no prior primitive certificate as an input. Converting this ideal contribution to an application security bound still requires applicable real primitive advantages, complete tester times, and correspondence between the deployment and the guarded game. [Prior primitive certificate requirements](../packet-primitive-certificates/README.md)

Run `python3 -B proof/padded-packet-work/check.py EXPORTS` in the pinned Verus environment with Python cryptography and the authenticated boundary exports.
