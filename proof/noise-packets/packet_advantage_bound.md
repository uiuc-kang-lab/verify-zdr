# Evaluating the shared-bit packet bound in application units

The checker reruns the four positive CryptoVerif queries for the repository’s length-dummy Noise NK game. It requires the signed bit-secrecy expression and all 35 referenced time aliases to match the pinned receipt. It then generates a Verus statement directly from that expression. For any assignment of resource counts and primitive numerators, the reported expression equals the sum of 45 nonnegative monomials involving 38 distinct leaves. This includes the inverse cardinality of the hash-output type. [Packet game](LENGTH-DUMMY-GAME.md) · [Arithmetic proof](../ideal-attestation/packet_advantage_arithmetic.md) · [Verification receipt](packet_advantage_bound_evidence.json)

Each primitive upper bound supplied to the calculator must hold for every listed call to that primitive, at every allowed query count and runtime, for the chosen driver and its bit-complement. The outer polynomial increases with its nonnegative counts. Some resource time aliases inside the primitive arguments have signed terms. The calculator retains their full expressions and requires a uniform primitive bound over that domain. The cardinality input is a positive lower bound for the hash-output type in the selected game. Mathematical bounds, group and hash representations, computation time and the correspondence between a concrete driver and the CryptoVerif game require their own justification. [Resource assignment](query_resources.py)

To inspect the calls, generate a template for the intended limits. These example limits allow two contexts, three attempts and seven commands.

```sh
python3 proof/noise-packets/packet_advantage_inputs.py template \
  --epochs 2 --attempts 3 --commands 7 > /tmp/packet-assumptions.json
```

Fill in the seven `primitive_upper` entries as exact nonnegative fractions or integers written as strings. Set `hashoutput_cardinality_lower` to the justified positive integer. Keep the generated domain with those assumptions. Evaluation reconstructs it from the pinned game, including the caps, original probability expression, call arguments and time aliases, before reading the estimates.

```sh
python3 proof/noise-packets/packet_advantage_inputs.py evaluate \
  /tmp/packet-assumptions.json --weight 49152
```

With total weight **W** per bit arm and a justified upper probability **N/D** for the signed advantage, the common ticket allowance is **min(W, floor(W × N / D))**. Each orientation compares the correct guess to the wrong guess over **2W** tickets. The division by two is already accounted for in that signed difference. The forward and complemented drivers may use different resources within the common envelope. When a bit arm is weighted differently from the other in the available data, applying this conversion requires first establishing the common probability law and its exact denominator. Replacing **W** by an empirical sample size needs a separate justification. [Normalization and two orientations](../ideal-attestation/packet_advantage_arithmetic.rs)

The calculator prints the contribution of each primitive family and the event-ticket bound. One deliberately artificial exercise uses the same upper bound of **1/65,536** for every primitive, a cardinality lower bound of **257**, and **49,152** tickets per arm. The calculation yields **1,588** tickets. Those choices illustrate the arithmetic only. No primitive estimate or release probability is established by the example.

Replay both verifiers from the repository root with the pinned tools.

```sh
source scripts/env.sh
python3 proof/noise-packets/check_packet_advantage_bound.py > /tmp/packet-advantage.json
cmp /tmp/packet-advantage.json proof/noise-packets/packet_advantage_bound_evidence.json
```
