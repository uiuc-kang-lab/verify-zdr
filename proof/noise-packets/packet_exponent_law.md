# Two exact collision terms for the X25519 exponent sampler

In the Curve25519 interpretation of the selected CryptoVerif process, `Pcoll1rand(Z_t)` and `Pcoll2rand(Z_t)` are both exactly **1 / 2²⁵¹**. The first is the maximum probability of hitting a fixed exponent independent of the draw. The second is the probability that two independent exponent draws agree. These are the only calls to these two families in the checked secrecy expression. [Verus article](packet_exponent_law.rs) · [Checker](check_packet_exponent_law.py) · [Receipt](packet_exponent_law_evidence.json)

Let N = 2²⁵¹. The pinned library samples the exponent 8(N + i) for a uniform index 0 ≤ i < N in its X25519 model. Its ambient type represents residues modulo 8qq′, where q and q′ are the standard prime subgroup orders of the curve and twist. The article checks that N + i is positive and smaller than both orders, and that the full exponent is already below the modulus. None of these indices is filtered out. The existing little-endian scalar encoder gives exactly this exponent and a unique inverse index.

The proof constructs both directions of the counting argument. For each supported exponent exactly one index hits it. A point outside the support has zero hits. For two independent indices, the equal pairs are in bijection with the N diagonal ranks in the N²-element pair space. Each index also has exactly 32 raw 32-byte seed preimages, one for each value of the five bits discarded by the native clamp. Thus a uniformly sampled raw seed induces the required uniform index. Equality of two observable public keys has its own count because reflected scalars can encode the same public key. [Native scalar and public-key counts](../public-key-sampling/README.md)

To generate a packet calculator input under this particular sampling law, run the following command. It sets these two entries and leaves the five other primitive families and the hash-output cardinality open.

```sh
python3 proof/noise-packets/check_packet_exponent_law.py template --epochs 2 --attempts 3 --commands 7 > /tmp/packet-input.json
```

Using those numbers for a deployed release requires agreement between its sampled exponents and the game law conditional on the relevant history. This includes each client and responder draw, any scheduling or failure selection, and independence wherever the game draws independently. The measured service's finite entropy theorem describes what a uniform device tape would imply. The chosen client RNG and live entropy laws still require evidence. Assessing the remaining primitive assumptions and applying the packet bound are separate steps. [Entropy theorem](../entropy-sampling/README.md) · [Packet calculator](packet_advantage_bound.md)

Replay from the repository root with the pinned tools.

```sh
source scripts/env.sh
python3 proof/noise-packets/check_packet_exponent_law.py verify > /tmp/packet-exponent-law.json
cmp /tmp/packet-exponent-law.json proof/noise-packets/packet_exponent_law_evidence.json
```
