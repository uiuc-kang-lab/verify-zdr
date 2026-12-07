# Exact terminal traces for the original V2 packet ballot

A finite trace starts at an original modeled state and its corresponding packet-machine cursor. Each step identifies the action selected by the original host policy on its tape and public view, the exact optional-table ticket, the successor model state and the consumed machine steps. Replay checks the actual reach through the original driver and preserves the complete journal until the first append.

A returned step requires the source's committed-return qualification and appends precisely its typed round. An absent ticket requires a source-licensed silent stop, an actual stopped cursor, an unchanged journal and its original absence ballot. A trace also may finish at the original host stop or depth limit when the packet machine has stopped with that journal.

[`exact_terminal`](terminal_trace.rs) identifies the actual terminal local state and full journal, then proves that the original test on that journal equals the packet ballot. [`original_ticket_ballot`](terminal_trace.rs) proves the same equality for the original draws selecting the certificate's ticket indices. [`original_packet_ballot`](terminal_trace.rs) proves the full normalized optional-ticket ballot count from the original machine initialization when every ticket at each reached draw cut agrees with the recorded ticket.

The runtime source, starting packet channels and commitment or silent-stop authorization require their own qualification. The theorem uses the original table, driver and test supplied by those proofs.

The [strict checker](check.py) uses authenticated boundary and roster imports and the exact original source for the packet cursor and optional law. Its [receipt](evidence.json) covers the original graph and controls for a substituted action, a different ticket and unlicensed silence.
