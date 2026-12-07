# Interrupted request transfers before the handler

The pool returns the same public `RequestStopped` stage for several failures. On the retained sockets, the checked I/O call history distinguishes them. Each write label contains the entire public request frame supplied to the call, the bytes exposed by the write and the returned Boolean. Each read label contains its requested width, the bytes delivered to the service and its returned Boolean. These are API observations. The socket’s actual byte history contains only the exposed bytes. [Label relation](trace.rs) · [Original socket pool](../padded-socket-completion/README.md)

| Request path | Client calls | Service calls |
| --- | --- | --- |
| Rejected before transfer | None | None |
| Write returns false | One failed write, with any prefix through the full frame | None |
| Flush returns false | Successful full write, failed flush | None |
| Short service read | Successful full write and flush | One failed read with fewer than 16,425 bytes for the stock profile |
| Different full frame | Successful full write and flush | One successful full read whose bytes differ from the retained frame |
| Full matching read | Successful full write and flush | One successful full read equal to the retained frame |

A full matching transfer can still be followed by `RequestStopped` if the pool’s subsequent protected-order lookup or comparison fails. Every `RequestStopped` result leaves the handler and the exchange unchanged, carries no private reply and cannot confirm a service receipt. The enclosing pool consumes the selected route once. Its stored address and the other routes retain their original meaning.

The proof uses the existing I/O contracts and exact call labels, including flush results. A failed write may expose the entire frame. A successful flush places no assumption on what bytes another endpoint receives. The receiver can report a genuine strict prefix or a different full frame. The staged proof spells out the three original short-circuit calls in their original order so that it can state each observation. The TCP replay exercises the existing pool implementation. [Formal replay](check.py) · [Formal evidence](evidence.json)

Eight independent locally signed TCP sessions are run out of enrollment order. The fixture reports false writes after 0, 3 or all 16,425 bytes, a failed flush after the full write, service reads of 0, 11 or 16,424 bytes, and an honest round trip. It checks the recorded call order, returned results, byte prefixes, handler count, private release and service confirmation. It also checks a mixed address and a repeat run. The byte counts describe the controlled local adapter. They do not specify OS segmentation or timing. [TCP fixture](peer.rs) · [TCP evidence](native-evidence.json)

```sh
python3 -B proof/padded-socket-request-stop/check.py "$EXPORTS"
python3 -B proof/padded-socket-request-stop/native.py
```
