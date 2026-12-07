# What two outstanding Snow calls require of a packet reduction

A reduction that maps each observed native cipher issue and return immediately to a selected issue and return on a single synchronous packet backend cannot preserve every observed prefix of the two-client run. At each of three actual cuts the native issuer has two more observed issues than returns. The synchronous backend can have at most one. The cuts were recorded on both ARM64 emulator CPU profiles. [Two-client observation](../two-client-access-observation/README.md) · [Governed backend entry and return](../pending-packet-activations/README.md)

| Native cut | Public messages delivered | Encrypt issues / returns | Decrypt issues / returns |
| --- | ---: | ---: | ---: |
| Both clients held inside encrypt | 24 | 2 / 0 | 0 / 0 |
| First client held inside decrypt and second inside encrypt | 30 | 2 / 1 | 1 / 0 |
| Both clients held inside decrypt | 36 | 2 / 2 | 2 / 0 |
| Both clients finished | 45 | 2 / 2 | 2 / 2 |

The positive witness uses the actual two-slot monitor. A verified executable checker passes each recorded public message to the original `Monitor::feed`. On a selected prefix it certifies that issues exceed returns by exactly two, for encrypt, decrypt or both together. The checker also replays the one-message-shorter first encrypt cut, which has only one delivered issue. Terminal totals alone cannot witness the obstruction. [Cut checker and theorem](projection.rs) · [Receipt](evidence.json)

For each synchronous backend, take any stable selection predicate on its addressed calls and use that same predicate for the paired return. The original prefix theorem makes the selected issue list's count equal to the selected return count or one greater. Summing over any finite number of backends gives a bound by the number of backends on their total outstanding work. A completed backend contributes zero outstanding calls.

Suppose native issues exceed selected backend issues by at most *m*, and selected backend returns exceed native returns by at most *e*, at the common cut. At these observed cuts the formal consequence is **2 ≤ number of backends + m + e**. Thus two backends are necessary for exact cut counts. With a single backend at least one charge or return count has to differ there. Establishing that two backends realize a cryptographic game also requires the appropriate joint state and game laws.

A simulator can expose separate public release and completion events, queue requests, or produce the permitted instruction leakage while its packet backend works serially. Such a construction needs its own proof connecting those public events to the native observer. The measured cuts describe the two post-approval emulated clients, under the controller's recorded schedule. This result derives a condition on a proposed reduction. The calculation of a security advantage still requires the game and its deployment assumptions.

Run the strict joined proof, concrete cut checks and three proof mutations from a full source checkout.

```sh
source scripts/env.sh
python3 -B proof/native-overlap-projection/check.py --check
```
