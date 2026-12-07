# A response header offered before its write returns

The responder may have to offer all remaining header bytes in one write. It learns the number of bytes the socket accepted when the write returns. A public strategy must therefore commit to one remaining header for every possible positive acknowledgement at that call. The verified public routine takes the response limit, the already accepted prefix and a fixed public reference profile. It uses the ordinary response encoding, including the 26 bytes of ciphertext overhead. The responder's choice can be computed before the call. [Frame and public header](public_response_header.md) · [Checked offer and probability bound](header_deadline_mass.rs)

For a given public history, each weighted row in the source law holds a pending response writer and the number of bytes it will actually transfer. The count and the hidden response length may be correlated. The public profile describes the reference distribution of accepted header chunks and their weights. A deployment instantiation must justify that distribution from the allowed information at decision time. Recorded observations of the current response cannot serve as advance knowledge of its next transfer.

1. Enumerate the remaining headers consistent with the public prefix and permitted body lengths. The largest policy has 61,441 candidate lengths.
2. For each offer, sum the weights of every reference chunk that matches its prefix. Several offers can match the same short write. The greatest score is attainable by publishing one complete offer. Preparation checks for integer overflow and the selection itself scans only the prepared public table.
3. Subtract that score from the total weight. The result is the exact minimum mismatch mass for this positive write under the conditional product law. Randomizing the offer with coins independent of the source row given the allowed public history cannot reduce this quantity. The theorem also sums the integer masses across weighted histories and preserves each conditional coin denominator. Waiting misses a due positive write. [Profile construction and calibration](header_deadline_profile.rs)

The proof relates the accepted slice to the actual frame writer's positive transfer. An aligned reference profile lists the same weighted accepted chunks as the source attempts. This is sufficient to prove calibration of all candidate scores. An alternative calibration proof may establish those scores directly. Each supplied profile and resulting offer must depend only on the allowed public past. Zero-byte writes, interruptions and failures keep their separate scheduling obligations. The calculation measures disagreement in this coupling on a positive write. Using it in the application bound also requires reaching a matching history, preserving the intended marginal laws, and accounting for the continuation. Shared setup or additional authorized public information can change the conditional law.

## An unknown acknowledgement size matters

With two zero bytes already accepted, take seven tickets on which exactly one more zero byte will be accepted. On six other tickets the next two bytes are `01 00`. Offering a suffix starting with zero matches seven tickets, and offering `01 00` matches six. The minimum loss is six out of thirteen. Choosing a different offer after learning the accepted count would appear to match all thirteen. This is a synthetic distribution. The fixture also checks every positive header cut and every admissible offer under caps 0, 229, 230 and 61,440, including ties, repeated observations, zero weights and overflow rejection. [Executable checks](header_deadline_vectors.rs) · [Verification receipt](header_deadline_mass_evidence.json)

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_header_deadline_mass.py > /tmp/header-deadline.json
cmp /tmp/header-deadline.json proof/ideal-attestation/header_deadline_mass_evidence.json
```
