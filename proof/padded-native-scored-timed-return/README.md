# Native timing on the scored receive return

`timed_return::authorized_return` links the exact native return observation to
the scored packet reply at the same outer action. The certificate uses the
actual frozen invocation, native return authority, and first journal append
of the existing scored driver. It records one fused row at the same successor
cursor and one unit of machine fuel. The original packet reply and any
environment delivery are preserved. The native observation keeps the exact
address, ordinal, demand, entry sample, post-return sample, stop sample and
returned bytes. A committed empty receive matches the original EOF row.
[Timed return proof](timed_return.rs) · [Scored return](../padded-native-pending-scored/native_scored.rs)

The fusion requires a permit for the exact view, action and observation. A
return license alone supplies no timing-release authority. The fused row
projects back to the exact existing scored journal append. The original
driver's vote is still the original typed journal test. Applying the result to
an outer host that reacts to timing requires a policy and test on that
authorized fused history, a corresponding driver refinement, and qualified
native reply laws and branch certificates. The certificate consumes the timing
of the receive itself in its packet reply.

Replay with the qualified Verus toolchain and authenticated Boundary and roster
exports.

```sh
python3.11 -B proof/padded-native-scored-timed-return/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Verification receipt](evidence.json)
