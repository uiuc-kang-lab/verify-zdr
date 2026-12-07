# Addressed response reads at a stopped native cut

The extractor replays the verified socket log to the nominated upstream response receive. It recovers the original framed cursor and compares the bytes already retained, as well as the selected return, with the independently supplied addressed model frame. The selected frame has a four-byte header and 61,470-byte payload. The header uses a phase-4 ticket at offset zero with budget four. The body uses a phase-4 ticket at offset four with budget 61,470. Each physical demand is the unfilled portion of its ticket. [Stopped extractor](project.py) · [Typed stop rows](../padded-native-typed-stop-rows/README.md) · [Original addressed demand](../padded-original-demand/README.md)

A pending call keeps the addressed lane and has no physical return row. A committed empty receive closes the lane without advancing its byte count. A positive receive adds exactly the returned count and preserves the open lane, including when it fills the ticket. The returned row carries the unchanged ticket, exact frame cut, physical demand and original bytes. A complete header makes the body read available. A complete payload makes downstream forwarding available, with zero bytes forwarded at that cut. Logical `Finish` and private delivery remain separate operations. [Successor proof](successor.rs)

For a reached original raw driver state whose selected ticket, frame, and return geometry match the native cut, the checked correspondence applies the original `Receive` transition. It updates the addressed lane, appends the exact typed physical row under the original forwarded signal and preserves the frame bank, core and actors. The original transition consumes one tape entry. The pending mapping carries no such transition. Live capture and deployment qualification still need the trusted session binding, the original selected action at every reached cut, and provenance for the frame and return geometry in both application laws. [Raw driver](../padded-raw-return-driver/driver.rs)

The fixtures check the retained first header return, the archived 52,736-byte short body return, and the 4,126-byte return that finishes the payload at exactly 61,470 bytes. They also check the derived stopped pending header and a derived EOF after the short body return. Wrong frame bytes, the downstream send and an unlicensed request leave the mapping unavailable. [Checker](check.py) · [Verification receipt](evidence.json)

```sh
python3.11 -B proof/padded-native-stop-successor/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The replay requires the pinned Verus toolchain and checks the warmed export hashes against the qualified predecessor receipt.
