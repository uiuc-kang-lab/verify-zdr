# The hash-output term in the packet bound

The selected CryptoVerif secrecy expression contains one inverse-cardinality term, `2 × #c_config_initiator / |hashoutput_t|`. Interpret its abstract hash-output type as the set of all 32-byte strings and its encoding as those same bytes. The term then equals **2q / 2²⁵⁶**, where q counts initiator configuration calls. The packet driver's public query cap bounds q, including when the caller stops early. [Signed packet expression and calculator](packet_advantage_bound.md)

The Verus proof ranks each 32-byte string by its base-256 digits and reconstructs the original string. The reverse direction constructs a unique string for every rank below 2²⁵⁶. A call to the Noise NK primitive on the two input slices returns a value in this carrier, with the specified hash of their concatenation. The arithmetic proof carries the entire term, including its factor of two, to the packet calculator's common denominator. Four fixtures check the parsed coefficient and query cap at zero and positive budgets. [Article](packet_hash_carrier.rs) · [Checker](check_packet_hash_carrier.py) · [Receipt](packet_hash_carrier_evidence.json)

This counts possible values of the declared type. The distribution of SHA-256 on a particular input distribution, the collision advantage charged to `P_hash`, and the correspondence between the game's keyed family and the concrete implementation each require separate evidence. The other four open primitive families cover encryption, ciphertext integrity, PRF and PRF-ODH.

To generate a calculator template under this carrier interpretation and the [uniform clamped exponent law](packet_exponent_law.md), run the following from the repository root. The five primitive estimates remain open.

```sh
python3 proof/noise-packets/check_packet_hash_carrier.py template --epochs 2 --attempts 5 --commands 3 > /tmp/packet-input.json
```

For these budgets the initiator configuration count is at most three, so the hash-output contribution is at most 6 / 2²⁵⁶. Replay the proof with the repository toolchain.

```sh
source scripts/env.sh
python3 proof/noise-packets/check_packet_hash_carrier.py verify > /tmp/packet-hash-carrier.json
cmp /tmp/packet-hash-carrier.json proof/noise-packets/packet_hash_carrier_evidence.json
```
