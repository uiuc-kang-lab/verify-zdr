# A total public rank for the stopped application simulator

The common application driver can initialize from one independent uniform 128-bit integer. For any positive installed ticket mass T fitting a u32, it computes the integer remainder modulo T and runs the original observer on that rank. Every draw starts the original driver. The coded entry carries the caller’s prefix through. The byte-bearing entry initializes the original stopping rule on the supplied history. It preserves an already observed prefix satisfying that rule, as required by the application theorem. For an invalid zero-mass installation, the byte-bearing entry returns the prefix with the original rejection outcome. The original source client and its random-number generator have separate contracts. [Implementation](rank.rs) · [Original application observer](../observed-full-byte-driver/README.md)

Let N = 2¹²⁸ and j = N mod T. Each rank less than j has one more representative than each remaining rank. For every Boolean test, the difference from sampling a uniform rank in T is at most **j(T − j)/(TN)**. The test selecting those j ranks attains this difference on the rank alphabet. A particular stopped observation may reveal fewer distinctions. The common bound for all positive u32 masses is strictly less than 2⁻⁹⁸. Powers of two have zero additional error.

## Application bound

The strict application theorem uses the two original source laws, one preinstalled public table and decoder, one observed stopping rule and the same signed packet reduction. On an arm of weight A, let W be the original packet-reference weight, d the source-to-reference discrepancy in AW units, M the two existing application limits plus the single packet allowance in W units, and E the weight of source tickets with a first reached schedule or payload mismatch. The physical stopped observer’s acceptance probability differs from the new simulator’s by at most

    d/(AW) + M/(2W) + E/A + j(T − j)/(TN).

The direct two-arm guessing bound remains the original one. It compares the physical populations directly and incurs no initialization term. The executable adds one fixed-width remainder for a positive table and retains the previous stopping and decoding work. This is a source-level operation count. Generating the independent draw, original wire bytes, a common efficiently provisioned midpoint law, native scheduling and deployment timing still need evidence. The shared public provisioning and entropy distribution must apply across the hidden cases and permissible tests. [Joined theorem](application.rs) · [Stopped reader](../stopped-reader-schedule-loss/README.md)

The checker reconstructs the full predecessor application and its independently compiled prerequisites. Its staging adds a proof of the existing positive-weight expectation lemma with explicit zero-weight and final-row arithmetic. The predecessor statement and executable code are preserved. The compact crate calls the same public routines on high and low ranks, including the maximum u128, nonempty prior histories, both activation bits and byte, terminal and empty-prefix stops. An independent finite check exhausts Boolean subsets at small masses and verifies the exact worst-case error.

```sh
source scripts/env.sh
python3 -B proof/total-public-rank/check.py --check
```
