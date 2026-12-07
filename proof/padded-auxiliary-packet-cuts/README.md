# Authorized auxiliary cuts in a stopped packet run

The augmented driver distinguishes packet actions from requests to a typed auxiliary authority. An authorized auxiliary request records the authority's original public value and changes only its auxiliary state. The checked transition preserves the original packet channels, cursor, remaining fuel, and raw history. It creates no environment-private delivery. The authority receives its own state and the permitted host view. Its contract must authorize the value it returns, including for a prompt notice, a forwarded environment signal, or a clock observation. A private client completion can remain in the authority's own state. [Typed transition and custody checks](auxiliary.rs)

A packet action calls the established causal model with its original packet state. A qualified packet reply follows the driver's actual selected command and uses its original appended raw observation and addressed private deliveries. The augmented transcript keeps the public auxiliary rows and the original packet rows in order. Its projection erases only the non-packet rows during a qualified run. [Packet and projection checks](auxiliary.rs) · [Original causal packet guide](../padded-causal-packet-guide/README.md)

At any qualified finite stop, the projected history agrees with the actual raw driver's history through the consumed packet steps. The same cursor and local state result from running the original packet driver with exactly that packet budget. A host that stops after an auxiliary observation can leave packet fuel available. The ordinary stopped ballot uses the reached prefix. Comparing an augmented terminal test that observes an auxiliary value requires a justified equality to the corresponding original tester. [Stopped-prefix and ballot theorems](auxiliary.rs)

The theorem separates the authorized auxiliary callback from the deterministic packet continuation. Applying it to the deployed V2 law still requires the ordered native event source, its custody and allowed values, and the conditional probabilities for those cuts. [Environment-first signal cut](../padded-environment-signal-cut/README.md) · [Reached prompt notice](../padded-causal-prompt-request/README.md)

Use the pinned toolchain and the authenticated boundary and roster exports listed by the causal-branch proof receipt.

~~~sh
python3.11 -B proof/padded-auxiliary-packet-cuts/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
~~~

The checker validates those export hashes and rechecks the joined graph. The controls reject consuming packet fuel on an auxiliary event or attaching a private delivery to that event. [Checker](check.py) · [Original verified graph](../padded-causal-branch-application/evidence.json) · [Verification receipt](evidence.json)
