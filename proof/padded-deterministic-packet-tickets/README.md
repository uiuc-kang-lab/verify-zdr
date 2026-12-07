# Deterministic packet ballots on uniform model tickets

Fix one packet setup and one host tape. If every ticket at each reached, live cut gives the same successor and complete reply for the selected action, every valid system tape runs the same stopped history. The successor must agree as well as the reply because later actions can use its state. The host chooses from its own reached view and the proof keeps the ordinary stop rule. The result needs only the table entries reached by this execution. Rows after a common stop are unused. [Deterministic run and reached-cut condition](deterministic.rs)

On a table of width \(N\) and a horizon of \(d\), the original host-envelope vote count is \(N^d\) times the deterministic Boolean vote. The tape law still counts all unused suffixes when the host stops early. The checked example stops after one action, with no defined rows after the stop, and counts all 64 tapes of width four and depth three. A second theorem constructs a table by repeating the actual deterministic transition \(N\) times. [Exact tally and repeated-table construction](deterministic.rs) · [Original host vote](../padded-common-host-envelope/envelope.rs)

This comparison applies to a fixed realization of the packet game. Binding the supplied transition and stopped vote to the original cryptographic tester, and preserving the setup weights when averaging over realizations, remain premises for the surrounding packet and deployment proof.

Replay with the pinned Verus environment.

~~~sh
python3 -B proof/padded-deterministic-packet-tickets/check.py
~~~

The checker verifies the original tape and host-envelope modules with the new proof. Its controls keep the old packet state, ignore the actual stopped history, or omit one copy of the packet row. [Checker](check.py) · [Strict receipt](evidence.json)
