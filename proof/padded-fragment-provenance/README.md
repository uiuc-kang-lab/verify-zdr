# Byte provenance and application behavior at a mismatching receive

The receiver selects an enrolled connection by application socket, attempt, context, epoch and direction. A stale or different address leaves the destination buffer and relay journal unchanged. A positive return carries the selected route, original ticket, call demand, stream cut and exact bytes copied into the destination. Reading zero bytes from the bounded relay journal produces a separate empty result. Transport EOF needs its own observation. [Receiver and routing](fragments.rs) · [Physical return](continued.rs) · [Existing multiplexed relay](../multiplexed-session-relay/relay.rs)

A fixed policy reads an archive of previously disclosed public bytes. Each byte position in its selected submission can specify its own value or an earlier archive position. This represents a retained fragment, part of one, or a sequence spanning different earlier fragments. The policy sees the archive in disclosure order. The verifier separately receives the journal positions witnessing those disclosures. For each accepted prefix of the original relay write, the proof extends the audit annotations over exactly the accepted positions. Each actual recipient byte then has a unique earlier write on its connection and direction. A retained byte also has its recorded prior public occurrence. Equal byte values alone cannot identify the policy that selected them. [Accepted writes and read origins](fragments.rs)

At the first byte that differs from the expected frame within a positive return, the application observer receives the entire actual fragment. Its checked prefix stays at the previous successful cut, the ticket becomes faulted, and the application core and recipient inboxes stay unchanged. The theorem identifies the particular earlier write that supplied the mismatching byte. Other lanes keep their state at that cut. Across any subsequent accepted application schedule the failed lane remains frozen. [Mismatch and continuation](fragments.rs) · [Original application observer](../padded-raw-history/README.md)

The physical transport can still supply bytes after that ticket faults. The exterior continuation records these later positive returns under the same enrolled route and frame base when the observer requests another receive. Consecutive recorded cuts telescope by their actual returned counts. These rows enter the rich public history and incur its existing work charges. They preserve the private application history and confer no logical completion. The original application transition has no accepted step for a new receive on the failed ticket. [Post-fault observations](continued.rs)

The caller supplies the installed epoch table, the frame’s absolute starting offset and the evidence of which earlier journal bytes were available to this relay. The route check is relative to that installed table. If a descriptor number is reused, the surrounding registry must allocate a fresh journal connection identity for the new epoch or establish the corresponding lifetime boundary. Applying the source-frame theorem to deployment requires identifying the raw source edge and FIFO journal batch for the same physical call. The proof applies to finite transcripts and uses no empirical traffic probabilities. Authentication and sender authorization remain separate protocol checks.

Run the strict checker with the pinned repository Verus toolchain.

```sh
python3 -B proof/padded-fragment-provenance/check.py
```

[Checker](check.py) · [Verification receipt](evidence.json)
