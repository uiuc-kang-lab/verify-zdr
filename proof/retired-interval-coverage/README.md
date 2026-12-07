# Zeroed bytes in the retired decoder interval

Both selected worker profiles identify the same 8,168-byte interval, from 11,016 bytes below the close stack pointer to 2,848 bytes below it. At a supplied stopping point, the checker counts exactly how many original virtual bytes are covered by qualified per-frame clear observations. It returns no count for an invalid stack pointer or incomplete inventory. It gives zero credit to a row with the wrong virtual page, physical frame, allocation generation or owner, a missing exclusive-ownership claim, or an invalid clear extent. [Verified implementation](interval.rs)

For each of the two or three intersecting pages, the checker takes the intersection of the retired bytes on that page with the prefix covered by completed zeroing blocks. The supported block widths come from the selected kernel clearing proof. The sum counts original virtual bytes. Two original virtual pages can refer to the same physical frame. An inventory must identify their actual backing and the same allocation lifetime at the cut. [Native clear and stopped-prefix scope](../guest-worker-reused-frame-clear/README.md)

The Verus theorem proves the count is 8,168 exactly when every retired byte is covered. If each qualified frame observation supplies zero values for its completed blocks under uninterrupted exclusive custody, every credited byte has value zero at that cut. For an accepted certificate from the original retirement checker, a corollary uses each actual row’s checked clear length and allocation event. The caller must bind those events to the current owned observations. [Retirement certificate](../retired-epoch-handoff/README.md) · [Cross-worker custody](../interleaved-epoch-custody/README.md)

All 256 possible stack alignments were exercised in ordinary compiled Rust. With a four-byte zeroing block, 255 alignments permit every retired byte to be covered before the final page has been completely cleared. For the remaining alignment the interval ends exactly at the page boundary. Stopping one block before the last required offset leaves four retired bytes uncredited. [Boundary cases](vectors.rs) · [Frozen receipt](evidence.json)

A production application must establish the original mappings and generations, the completed zeroing operations through the chosen cut, continuing exclusive ownership, and absence of intervening writes, including through hidden translations, privileged access and DMA. The checker does not observe cancellation or a successor mapping. Safe transfer of the whole physical frames still requires the existing full-frame conditions. Architectural byte values do not establish physical erasure or disposal of other private data.

## Replay

From a checkout with the repository toolchain installed, run:

```sh
source scripts/env.sh
python3 -B proof/retired-interval-coverage/check.py
```

The default compares the complete new receipt with its frozen bytes. A sparse checkout can pass `--sources` for the pinned predecessors, and `--out` writes a separately generated receipt.
