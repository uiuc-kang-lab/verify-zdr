# Lazy routing for the original reserved serial controller

The executable `Lazy` router uses the existing reserved public view and
the actual selected action. It binds its procedures to the installed
request route, response route, base designator and base emission function,
including their original simulator word. It forwards fallback operands
by their existing typed offer representation. The route wrapper copies
only the existing fixed-size dispatch slot.

The callback contract tracks an exact four-component invocation count.
The route wrapper has the following paths.

| Original selection | Calls |
| --- | --- |
| Physical receive or finish | No routing callbacks. The integrated controller bypasses the router. |
| Halt | No callbacks. |
| Launch with the current seat already marked | No callbacks. The original dispatch gives the cached corrupt or honest mark precedence. |
| Launch requiring a designation | One designator call at the original next ordinal. |
| Request route present | One request route call. |
| Request absent and response route present | One request and one response route call. |
| Neither route present on an ordinary action | One request, one response and one base fallback call. |

The fallback receives the concrete original own-cache slot. It also
takes an erased witness for the full original own-move sequence.
Its declared context must suffice to implement the original emission
function on that reached sequence. Only a reached fallback requires
that context. For an own-independent or cache-sufficient fallback the
provider can establish its contract without retaining the complete
own log. An arbitrary original fallback may need more context.
Provider work and typed action decoding retain their own cost
obligations.

The archived reserved-controller proof used a generic router contract
with no premise connecting a specific installation and its own-move
inputs to that router. The checker retains that archived source and
receipt unchanged. In the isolated staged copy it adds the router's
explicit readiness predicate, passes the existing concrete dispatch
slot through a verified copy accessor, and requires readiness only
at reached ordinary router calls. The original `advance` and `turn`
expose the exact router count for that selected branch, with zero
router calls on physical or closed cuts. The checker recompiles the
controller's original selection, seat, history and notice code against
the stronger contract. The staged adapter stores no additional journal
and adds no public field.

## Replay

Use the authenticated boundary and roster exports and the qualified
Verus launcher and Rust toolchain from the reserved controller.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-serial-route/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

Set `ZDR_VERUS` and `ZDR_VERUS_TOOLS` to the pinned launcher and tools.
The checker uses one worker and checks mutations to request priority,
unneeded designation and dropping the reached fallback offer.
[Strict receipt](evidence.json)
