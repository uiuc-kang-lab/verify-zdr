# Four public Montgomery ladder bits in the Noise driver

The history adapter compares the cofactor classes of public X25519 coordinates. Its concrete projector calls Dalek 4.1.3 with the big-endian bits `[true, false, false, false]`. For every input coordinate, the field calculation extracted from that call returns the class defined by the public Noise game. The theorem includes the quadratic twist, noncanonical wire coordinates and a zero projective denominator. [Kernel article](rfc7748_public_provider.ml) · [Original public class theorem](PUBLIC-CLASS.md)

The extractor checks the crate archive against the application lockfile and checks the selected unpacked source against that archive. It reads the input bit sequence from the driver fixture. In Dalek, it checks the initial projective points, every swap in the loop, the final swap, the numerator-times-inverse conversion and the output accessor. It translates the differential-add-and-double arithmetic, the serial 64-bit field constant and the actual inversion addition chain into HOL terms. The proof checks both returned projective points after the fourth bit and the resulting affine value. The inversion chain computes the field power with exponent `2^255 − 21`, including at zero. [Source extraction](provider_ladder.py) · [Locked caller](../noise-packets/flight_history_vectors.rs)

| Field operation | Per projection |
| --- | ---: |
| Squaring | 270 |
| Multiplication, including the curve constant and final affine multiplication | 36 |
| Addition | 16 |
| Subtraction | 16 |

There are four differential rounds and five calls to conditional point-pair swap. These counts describe the parsed field program. A bound in machine cycles also needs costs for the field primitives, swaps, byte conversion, memory and target execution. Across the bounded driver, let `E` be the context limit and `C` the eligible initiator attempt limit. The adapter computes one projection for each published honest first flight and each forwarded responder input. Verus proves their combined count is at most `C + E`. A rejected responder request performs no projection. [Driver invariant and resource theorem](../noise-packets/flight_history.rs) · [Game correspondence](../noise-packets/FLIGHT-HISTORY.md)

The nine statements passed the stock HOL Light axiom, hypothesis and free-variable checks on an initialized bytecode kernel. Changing the last scalar bit, curve coefficient or inverse exponent causes its designated theorem to fail. Changing the swap condition fails source recognition. Qualification is at the field-operation level. It assumes RFC coordinate decoding, canonical field encoding, correct field primitives and conditional swaps. Binding these operations to instructions in a final simulator binary and connecting its calls to the deployed application remain open. [Recorded inputs and results](provider-ladder-evidence.json) · [Kernel transcripts](provider-ladder-kernel.json.gz)

## Replay

The first command checks the stored transcripts and source identities. The second produces a standalone article. Load that article into a stock HOL Light session with `EC/x25519.ml` available. The `--control` option on the generator selects one of the four negative controls.

```sh
python3 proof/public-key-sampling/check_provider_ladder.py --check-evidence
python3 proof/public-key-sampling/check_provider_ladder.py > /tmp/zdr-provider-ladder.ml
```
