# Put the actual raw environment signal before the host choice

At a fresh raw cut, the existing environment callback provides the private
prepared input and its authorized public signal. The typed stage exposes the
signal before invoking the original raw host on the same public history.
The input remains in the protected preparation. The proof matches the
resulting command and the exact order of the environment and host traces.
A held raw turn keeps the original input and command and triggers no new
signal. An environment stop consults no host.
[Raw adapter](raw_signal.rs) · [Generic signal stage](../padded-environment-signal-cut/README.md)

For a selected command with a reached append, the original causal packet
guide supplies the new row. Projecting the staged signal and command pair
recovers the actual raw row and its addressed private deliveries. The
original packet cursor pays only for the guide's original microsteps. The
proof preserves the difference between an earlier signal and a later
command reply. Actual native signal delivery, operations without a raw
append, and the conditional laws still require their corresponding
certificates. [Causal packet guide](../padded-causal-packet-guide/README.md)

Run in the pinned proof environment.

```sh
python3.11 -B proof/padded-raw-environment-signal/check.py
```

Use `--exports BOUNDARY ROSTER` to reuse the already qualified artifacts.
The checker authenticates their hashes and rechecks the joined graph.
The controls reject publishing a new signal from a held turn or replacing
the original environment signal. [Checker](check.py) · [Strict receipt](evidence.json)
