# Retained reply mass by branch

A uniform depth bound uses a single guaranteed number of matching rows for
every supported action and state at that depth. The branch certificate
instead assigns each supported pair of states and history its own lower bound
on the number of full remaining tapes it can keep. For every allowed action,
the sum of the successor bounds must cover the bound at the current cut.
Only rows that agree on the complete reply and lead to a supported successor
enter the sum. Each original ticket still contributes with its original
multiplicity. An early stop keeps the entire unused suffix.

This check covers every allowed adaptive policy. It walks the paired rows
for the action the common policy actually selected. Both vote counts still
use their own full conditional laws. The policy sees the authorized host
view. The lower bound can depend on both internal states because it is a
proof certificate and supplies no input to the policy. A root whose branch
later loses all credit can still retain tickets through another branch.

The checked two-step example has four full tapes. Both initial tickets agree,
then one successor preserves both remaining tickets while the other preserves
none. The branch certificate retains two tapes at the root. A uniform bound
has to use zero at that second depth. [Branch theorem and example](branch.rs)

For a weighted population of paired starts, add the reserves at the original
setup weights. The result plugs into the existing signed composition with
the packet fee. Deployment and packet votes and their normalizations stay
the same. For a finite certificate, bounds can be assigned from the last
cuts toward the root by summing the reserves of covered successors for each
allowed action and using the smallest such sum. This requires the actual
conditional tables and supported successors. [Application comparison](../padded-host-envelope-composition/README.md)

Replay with the pinned Rust and Verus toolchain.

```sh
python3.11 -B proof/padded-branch-reply-envelope/check.py
```

The mutation control rejects giving credit to an uncovered reply.
[Checker](check.py) · [Strict receipt](evidence.json)
