# One outstanding ticket returns on its enrolled registry reader

`snapshot` records the existing ticket ordinal, socket, phase, offset, budget, epoch challenge and currently available frame. The backend's physical reader identifier must equal the service read endpoint for phases 1 and 3, or the client read endpoint for phases 2 and 4. The platform supplies these endpoint identities. The same ticket, reader, challenge, ready bytes and cursor must still be present at the poll. Other seats can progress independently. [Ticket and source correspondence](terminal.rs)

`poll` uses the original controller's physical poll exactly once. A wait retains the ordinal and leaves the entire registry untouched. A fault or denial also leaves the registry untouched. On completion the ticket is cleared, the finished counter increases by one, and the online reader applies one logical transition to the enrolled seat. Reading that retained flight or application buffer performs no socket I/O and no issuer call. [Physical ticket controller](../padded-outstanding-read/pending.rs) · [Live registry transition](../padded-online-registry-reads/online.rs)

For a returned data fragment, the byte-provenance premise compares its actual bytes to the interval beginning at the submitted offset and bounded by the frame length. The transfer must fill the requested budget or reach the frame boundary. The existing controller contract supplies the end flag from the successful count. Together these facts prove the terminal answer equals the decoded registry slice, including an empty end probe. The original eager completion and the online registry’s eager step then emit the same single addressed read event and update the same public memory. The online successor contains the new seat projection. A premature short return, foreign bytes or an unavailable phase cannot use this agreement theorem. The controller’s physical event and the registry’s predicted successor remain distinct observations in those cases.

The source proof makes physical endpoint mapping, byte provenance and the return boundary explicit. The prior Linux TCP fixture exercises outstanding-call behavior; it does not establish these physical premises for all deployed calls. [Controller evidence](../padded-outstanding-read/README.md)

Reproduce with the pinned Rust and Verus environment used by the online registry checker.

```sh
python3 -B proof/padded-terminal-registry-read/check.py > /tmp/padded-terminal-registry-read.json
```

The checker stages the original controller and online reader in the same crate and rebuilds their imports. Four controls change the polled socket, reset the registry offset, allow a premature short return, and pin a service reader for a client phase. [Checker](check.py) · [Strict receipt](evidence.json)
