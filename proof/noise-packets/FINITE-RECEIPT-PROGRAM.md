# Finite adaptive receipt programs

The Rust interpreter runs a public bytecode program against the labeled outputs of the replicated Noise game. Its returned bit equals the application’s adaptive public-receipt test for every executable program, public poll maximum, initial scratch contents and release trace. It also verifies the exact lane, cumulative byte cursor and first announced write cut in each scratch entry, and preserves every unused entry. [Interpreter and proof](finite_receipt_program.rs) · [Two-poll predecessor](EXECUTABLE-OBSERVER.md)

## Instructions and repeated polls

A read names a session and direction, a poll length, and a byte offset **relative to this poll**. It tests the byte for equality or tests that the offset produced no byte. Separate jump targets implement the true and false branches. A program can revisit the same lane after arbitrary intervening polls, take a cycle, halt with either bit or use an invalid jump target. A missing target returns the public fallback bit. A caller can request the final Boolean complement on every run.

The public instruction reached after the preceding observations supplies its own poll-length limit and absolute poll-count cutoff. Reaching a read at or after that cutoff returns the fallback bit. The program and caller also supply global poll bounds. The smaller global bound determines required scratch capacity; halting and per-instruction limits can reduce actual use. If the budget expires immediately after jumping to a halt instruction, the halt’s bit is returned.

The first poll of a lane fixes the accepted-write cut supplied by that instruction, including when its poll length is zero. A revisit uses that first cut and resumes at the number of bytes actually delivered on that lane. Supplying a different write cut at a later instruction cannot expose new bytes from that lane. Missing requests, missing or truncated receipts, duplicate outputs, either direction and maximum-size integer offsets are included. The public phase policy takes the first released request and receipt on each lane. The abstract wire test constructs the four-byte request length, the raw ciphertext and the fixed four-byte receipt header, and reads available digest bytes from offsets 4–35 of the released frame. [Source scheduler and first-announcement rule](../../tee/boundary/src/receipt_channel_hybrid.rs) · [Machine-tested byte cases](finite_receipt_program_vectors.rs)

On a run that makes `k` polls and receives a trace of `m` releases, the implementation scans that slice once per poll. It scans the preceding scratch entries to find the last cursor and original cut. This takes `O(k*m + k²)` fixed-word operations, stores one fixed-size metadata entry per poll and allocates no payload buffers. Those costs apply to postprocessing a completed trace. Producing, labeling and retaining that trace must also fit the cryptographic driver’s resource assignment.

## Finite secrecy bound

For each challenge bit, a weighted coupling pairs reached monitored source runs with actual public game-output runs. Each pair uses the same public bytecode and initial configuration. The two arms can have different atoms and equal total weight. For `W > 0`, `application` proves

```text
absolute difference in source acceptance probabilities
    ≤ source write-policy mismatch probability in arm 0
      + source write-policy mismatch probability in arm 1
      + queried-field mismatch probability in arm 0
      + queried-field mismatch probability in arm 1
      + B_CV(bit secrecy).
```

On a reached poll the alignment check compares the delivered lengths computed from frame lengths, phases, the first write cut, cursor and poll limit. If the selected byte exists it checks the relevant wire-field agreement. These conditions synchronize the two program counters and every lane’s cursor and first cut even when previous uninspected bytes differed. A run is charged once for a mismatch, independently of the number of subsequent reads. The compiled tester produces a guess on all draws, including halted and partial sessions. Its complement uses the same program. The symbolic CryptoVerif bit-secrecy loss is charged once for the whole bounded run.

For the header-only subclass, pair the positive rows of the two game arms with the same weights and program. At every reached poll, both sides must have the same delivered count. Each selected byte is absent in both or falls in the four-byte receipt-length header of requests of equal public length with a receipt present. The verified `application_headers` theorem then gives a zero game term for arbitrary ciphertext and digest contents, retaining both arms’ source write-cut and queried-field discrepancies.

The program is public auxiliary input. Its code can select future read operations, budgets and first cuts according to preceding byte comparisons. It cannot inspect all intermediate bytes of a poll retrospectively or inspect wall-clock time, OS scheduling or secret state. A deployment must justify the two source and game marginal distributions, monitoring and lane labels, probability of policy or field mismatches, admissibility under the real game and concrete computational resources. The retained CryptoVerif proof concerns its selected fair bit and primitive assumptions. [CryptoVerif experiment](RECEIPT-HYBRID.md)

The replay verified 682 boundary, 16 predecessor and 26 program obligations. Nine changed implementations failed semantic checks. The compiled interpreter matched 8,400 independent guesses and their complements across 59,185 polls, including 50,841 lane revisits, 22,916 ignored later cut changes and 919 stops at an instruction-specific cap. The fixtures also isolated the exact cutoff for every one of the 32 digest bytes. CryptoVerif reproduced its bit-secrecy term and 35 time definitions; changing the receipt to release plaintext lost that query. [Qualification record](finite-receipt-program-evidence.json)

## Reproduction

```sh
source scripts/env.sh
python3 proof/noise-packets/check_finite_receipt_program.py --phase packet
python3 proof/noise-packets/check_finite_receipt_program.py --phase source
```
