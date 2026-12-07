# First disagreement on a stopped reader

A model can predict a different sequence of socket returns even when it uses the same stopping rule as the selected client observer. This article compares the two returned sequences on each finite source ticket. It replaces the complete coded-word equality required by the earlier full-byte application theorem with two counted losses. A source ticket pays at most once. [Previous full-byte application](../observed-full-byte-driver/README.md) · [Committed reader and passive stopping](../stopped-committed-reader/README.md)

## Observation and loss

`physical_schedule::read_only` calls the committed reader's checked FIFO replay on each connection and direction. The original passive host observes its own positive second-flight socket reads and qualified zero-byte returns on positive demand. A pending read, a peer action, a half-close or a commit alone appends no item. On a valid row, replay yields exactly the prior history and new reads selected by the v1 stopping rule, including its stop and terminal flags. EOF is an observed empty read. It does not set a global terminal flag.

`schedule_loss::prefix` compares the physical word and the original model word along their common public prefix. It returns the earliest index and one cause.

| First disagreement while the common prefix is active | Charge |
| --- | --- |
| One word ends before the other's next visible return at the chosen observation cutoff | Schedule, labeled missing or extra return |
| The coded item differs in phase, transfer kind, endpoint direction, count or terminal bit, or the physical item exceeds the admitted coding range | Schedule, labeled wrong public label |
| Codes agree and the common generator supplies no matching literal from that same history | Payload |

The comparison latches the first cause before checking later indices. A shared stop on the empty or a later prefix suppresses every subsequent mismatch. The generator can itself fail or produce bytes that change the next adaptive stop. The first reached failure already accounts for that change. `schedule_loss::ambiguous` proves a lower bound of `min(u,v)` payload tickets when two possible first returns share a coded label but have different contents and carry positive weights `u,v`. A fixed deterministic generator receiving the same public prefix and code has only one answer there.

## Application theorem

`reader_application::complete` invokes the common online application driver directly with its original arms, source-to-reference certificates, finite rank sampler, bit tape, public decisions, issuer charges and signed packet term. Each arm supplies a physical committed-reader history for every positive source ticket. Its original coded word is evaluated on that very ticket. The values may differ, including in length. Agreement of each marginal separately cannot establish this joint correspondence. The same generator, full-byte rule, prior history and Boolean test are used on both sides. Extending an instance to a family of hidden cases requires the driver and the generator to be fixed from available public information across that family. [Shared driver and midpoint theorem](../shared-online-application-driver/README.md)

For arm weight `A`, packet mass `W`, rank-space size `N` and its measured or bounded ticket counts `S,P`, the additional numerator is `2 W N (S+P)` over `2 A W N`. The direct two-arm guessing bound adds `W (B E_left + A E_right)` over `2 A B W`, where each `E=S+P`. The theorem includes a single packet middle term and preserves the rank-rejection charge. The two oriented inequalities hold for every common Boolean test. The proof also returns the exact equality between physical acceptance computed from the reconstructed stopped cut and acceptance on the source-ticket literal word.

The earlier FIFO result establishes where bytes in a positive read came from. An application using a public commitment to generate those bytes still needs to charge generation of the committed write. The read-only rule here sees the resulting returned fragments. A code-only generator cannot consult private queue state or unobserved future input. Real use requires a joint source realization with correctly addressed connections and cutoffs, the qualified socket EOF conditions, and the existing packet, issuer, and common-driver assumptions. A host whose stopping decision changes future scheduling needs a corresponding common-prefix realization. The passive item contains endpoint labels and no connection identifier. If two different physical associations produce the same returned record, the passive comparison cannot distinguish them. Valid connection lineage therefore remains part of the physical realization. Physical profiles select separate deployment binaries. Both cryptographic arms apply within either profile.

## Replay

From the repository root, using the pinned Verus toolchain, run

```sh
. scripts/env.sh
python proof/stopped-reader-schedule-loss/check.py --check
```

The checker builds the verified dependency exports on one thread, stages both previously frozen articles, checks the complete application and compiles the smaller executable stage. It then runs one installed eight-rank public driver and one byte book against 12 weighted examples at three cutoffs. The independent Python reference takes actual header bytes, EOF counts and the staggered pending cut from the archived two-client loopback receipt. It checks the peek hashes and reconstructs the nonempty fragments from the known header and returned counts. The wrong phase, count, direction, terminal flag and byte are proposed model outputs. The chosen row weights demonstrate finite accounting. Deployment distributions, syscall laws and production probabilities require separate evidence. [Native TCP records](../committed-tcp-reader/README.md)

| Stop after at most this many returns | Ticket weight | Native yes | Coded yes | Schedule loss | Payload loss |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 31 | 0 | 0 | 0 | 0 |
| 1 | 31 | 2 | 2 | 3 | 2 |
| 9 | 31 | 8 | 22 | 14 | 7 |

In the last row the acceptance difference is 14 tickets and the first-disagreement budget is 21. The missing EOF after a two-byte read and the extra EOF while the second read is pending each first disagree at index one. The equal-length model header ending in `0031` and the observed header ending in `0030` also first disagree there, through the payload bucket.
