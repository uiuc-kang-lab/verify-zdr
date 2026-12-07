# Byte-free notifications at the source read boundary

For a pending read, the checked adapter calls its listener with the original
addressed ticket, current offset and physical demand before it invokes the
existing receive operation. After that operation returns, the listener gets
the same identifiers and the actual count or result class. A listener can
therefore observe a pending issue while a read is blocked. An idle lane
emits neither notice. Positive returns preserve the actual public fragment
in the application's ordinary byte-bearing observation. The count listener
sees identical notices for two different fragments of the same length.
[Source adapter](monitor.rs) · [Underlying read](../padded-original-demand/demand.rs)

The application experiment permits disclosure of actual transfer counts and
syscall result classes in chronological order. When both experiments
receive the same genuine return disclosure at the corresponding cut, a
simulator can read its result class and count directly. This needs no
independence or uniformity assumption for that particular count. A stop
with only an issue visible supplies no return. The caller must establish
the public ticket binding and the origin and timing of both disclosures.
The source callback establishes ordering in this adapter. A deployment
still needs evidence identifying the actual observation point, defining
timestamp and scheduling correspondence, and accounting for any overhead.
[Observation boundary](../../assurance/security-experiment.md#exact-observation-boundary)

The stage adds a method to the existing Lane implementation and calls its
original receive method exactly once. Run the checker with the repository’s
qualified Verus toolchain and Python environment.

```sh
python3 -B proof/padded-causal-read-count/check.py > /tmp/causal-read-count.json
```

The packet-driver proof decodes only a matching reached return. With the
source lane’s actual return disclosure, the driver's classification can
still report a payload mismatch. It incurs zero discrepancy for the
geometry itself, including EOF, interruption and failure. A new issue
leaves the result unavailable even if an earlier completed call had the
same identifiers. Each arm must receive its disclosure through an admitted
causal interface. This theorem establishes no equality of the two arms’
disclosure distributions. [Packet classification](disclosure.rs)

The executable sender receives only the addressed ticket, current offset,
demand, a published frame and the current notice. It returns the exact
observed slice of that frame for a valid positive count, and handles EOF,
interruption and failure without copying frame bytes. Its output projects to
the same public event as the packet driver's specification. A stale notice,
unreturned issue, or invalid positive count produces no response from this
adapter. The surrounding experiment retains unsupported outcomes in its
exterior loss. [Executable sender](sender.rs)

The controls predict a return at issue, misclassify EOF or interruption,
reuse an old return, hide a positive payload mismatch, and copy from the
wrong frame offset. [Checker](check.py) · [Strict receipt](evidence.json)
