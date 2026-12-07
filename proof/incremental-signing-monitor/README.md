# Incremental signing monitor

The monitor computes the registry loss event used by the adaptive receipt-owner bound in [the registry law](../receipt-owner-advantage/registry_law.rs). After every admitted prefix, its enrolled key set, signing history and loss flag equal `receipt_registry_law::monitored` on that prefix. A successful check sets the flag exactly when the key was already enrolled and that key had no earlier signing record for the exact message. The flag then stays set. A signing record entered before enrollment still counts as prior signing. Changing the signature on a repeated check leaves earlier signing records available.

## Running the monitor

Construct a `Monitor` with caller-owned `&mut [Slot]` and `&mut [u8]`. Call `step` with one enrollment, signing, or completed verification at a time. Key identifiers are comparable byte strings. Signing and verification inputs include the original message. A verification carries the actual signature and Boolean result of the external checker. The monitor uses the result, key and message. The signature remains part of the specification’s exact observation.

An applied step reports the new loss flag to the operator and preserves the original verification reply. A fresh enrollment or signing record that exceeds either buffer returns `Capacity`, preserves the tables for the last admitted prefix, and permanently stops the monitor. Its status then contains no loss verdict. Duplicates and verification events need no new storage. A sufficient budget counts every enrollment and signing event, including duplicates, and sums their key lengths plus all signing message lengths.

The optional `drive` interface pulls from an adaptive source with finite fuel. On a fresh source, pass `None` as the initial feedback. To resume a fuel-limited run, pass its returned feedback. The source receives only the previous verification reply, or `None` after enrollment or signing. It receives no registry flag or work counters. Its specification describes observations already emitted. No history or future trace is supplied to the executable monitor.

## Bounds and assumptions

Each running step probes exactly as many descriptors as are occupied. Its byte-pair comparisons are bounded by the occupied byte count. Each equal-length segment comparison stops at its first difference, and unequal lengths cost zero byte comparisons. Across a drive, total copying equals the increase in occupied bytes. Slot probes and byte comparisons are bounded by attempted steps times the respective configured limits, including a final capacity rejection. The monitor does no heap allocation. The erased 64-bit target uses 32 bytes per descriptor alongside the separate byte arena.

The correspondence requires the delivered order, key normalization, original messages and verification results to match the chosen signing game. Conditional on a law of fitting traces with those observations, the executable flag is exactly its loss indicator. Source and transport work, key normalization, cryptographic verification, target machine cycles and timing observations are outside these bounds. An undersized execution reports capacity separately and needs separate accounting in any whole-run comparison.

## Replay

From the repository root with the pinned toolchain installed, run

```sh
source scripts/env.sh
python3 -B proof/incremental-signing-monitor/check.py > /tmp/incremental-signing-monitor.json
cmp /tmp/incremental-signing-monitor.json proof/incremental-signing-monitor/evidence.json
```

The single-worker checker verifies the staged predecessor and monitor together, runs five semantic mutations, and builds the erased Rust monitor. Its reference-set tests check 200,007 prefixes across 50,001 streams. Four adaptive runs exercise a zero-fuel start, reply-driven choices, resumption through source exhaustion, and a terminal resource limit.
