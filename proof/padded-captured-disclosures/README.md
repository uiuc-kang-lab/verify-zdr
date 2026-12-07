# Retained relay disclosures and accepted public submissions

Across seven retained TCP/VSOCK development traces, the parent relay made 46 protocol sends totaling 456,193 accepted bytes. Every offered byte was already present in an earlier receive on the opposite leg of the same worker. For the four phases supported by the packet driver, the compiled checker verified 28 sends and 423,079 accepted bytes. The result supplies the driver’s public-byte selection and accepted-prefix relation. [Verified driver join](bridge.rs) · [Native checker](capture.rs) · [Capture replay](replay.py)

| Capture | Returned calls, including EOF | Driver-phase sends | Accepted driver-phase bytes |
|---|---:|---:|---:|
| Completed session | 22 | 4 | 78,003 |
| Pair with 3-byte cutoff | 41 | 8 | 94,535 |
| Pair with 4-byte cutoff | 41 | 8 | 94,536 |
| Pair with 61,473-byte cutoff | 41 | 8 | 156,005 |

The checker assembles two archives per run: all positive protocol receives, and the first flight, second flight, request and response receives that correspond to the driver phases. For a pair, it uses the recorded worker clock origins and orders completed receives by their return brackets. A send can select only bytes observed strictly before the start of its call. The receipt records each driver-phase send’s offered length, return count, phase, leg, cut and earlier receive ordinals, including ranges split between a frame’s header and payload. Copies from the two workers stay distinct. Clock order is the recorded parent-relay order. An application-level observer requires separate evidence that those rows were disclosed to it. [Archived call schema and healthy replay](../padded-successor-nitro/replay_returns.py) · [Interrupted-worker audit](../padded-successor-nitro/audit_interruptions.py)

The role-to-CID correspondence, two distinct worker sessions, phase order, send/receive legs, call demands and counts are present in the recordings. The collector forwards each worker’s received frame through its own connection and limits the interrupted response to its selected prefix. Both workers’ full responses were present at the relay before either response send. At the three-byte and four-byte cutoffs, the other worker’s response has the same prefix because the fixed-width frame headers agree. Those prefix bytes alone cannot distinguish worker identity. The receipt compares the actual bytes at each selected response cut. [Collector](../padded-successor-nitro/interrupt_session.py) · [Pair gate audit](../padded-successor-nitro/interruption-audit.json)

The driver’s complete FIFO witness additionally needs the destination endpoint’s read from the same connection, its initial unread queue, the installed application socket/attempt/context/epoch mapping, the outstanding read ticket and frame cursor, and the public history and policy in force. The recorded TCP and VSOCK calls were made by the relay. Its ingress receive and egress send concern opposite connections. Its final zero return is a read on the relay’s client-facing TCP connection. Client exits, output, and normal-session receipts support protocol outcomes, while syscall-by-syscall peer read counts and kernel queue depths remain unrecorded. The socket-enrollment fixture checks ownership and crossed-session refusal in a different local execution. Its socket zero and enrollment values cannot be assigned to these Nitro recordings. [Original socket-enrollment fixture](../padded-socket-enrollment/native-evidence.json) · [Full FIFO requirements](../padded-public-fragment-driver/source.rs)

Run with the pinned Verus toolchain. The audit operates entirely on retained files.

```sh
python3 -B proof/padded-captured-disclosures/check.py
```

[Checker](check.py) · [Verification and per-send receipt](evidence.json)
