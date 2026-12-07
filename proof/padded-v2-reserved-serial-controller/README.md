# Fixed-storage serial V2 controller and host view

The integrated executable keeps one initialized public descriptor vector,
one installed serial seat, and a one-shot enrolled notice latch. It starts
with the original empty raw and own-move histories. Initialization
requires enough initialized descriptors for the original public fuel.
The protected typed predecessor journal is a proof input. The only
runtime history vector is the reserved raw prefix buffer.

`Integrated::select` passes the same borrowed reserved prefix to the
existing lazy host consultation. It makes one host callback on a fresh
original decision, reuses the reached held choice, and has no callback
when the original choice is closed. `advance` uses the selected action
to invoke the caller's typed router on that prefix. A physical action
bypasses the router. The existing seat then performs the installed
prompt, response threshold and cached dispatch, and the reserved
recorder retains the exact newly observed original row.
`turn` combines both operations for a qualified reached cut. A closed
turn leaves both the descriptor vector and the fuel unchanged.

The invariant equates the borrowed raw prefix with the original
`common::record` view and with the raw projection of the typed prompt
predecessor. An own prompt selection extends only the typed journal.
A reached original raw row extends both projections and leaves the
prompt slot unchanged. The outgoing move, own journal and enabled
attempt journal remain exactly those of the original candidate step.
The returned cut charge counts original selections, public rows, own
moves and attempts using the existing serial work definitions.
[Original serial work](../padded-v2-serial-controller-work/README.md) ·
[Original host consultations](../padded-v2-serial-host-consult/README.md)

The notice interface retains only a trusted delivered prompt notice
for the enrolled ordinal zero. The first such notice retains the
original accepted or refused bit in the existing seat and adds its
typed row without changing the raw history or consuming fuel. Later
duplicate or foreign notices leave the invariant unchanged. Empty
reads, pending events and malformed bytes never supply that trusted
notice. The original ingress and its enrollment custody establish
the authority and exact ordering of the first delivered notice.

During a run the integrated recorder grows no vector and copies no
payload to form its borrowed view. The original caller still provides
its typed route, source and observation correspondence. The costs of
host execution, route or fallback computation, initial provisioning,
native I/O and retained backing storage require their own prices.

## Replay

Use the authenticated boundary and roster exports from the serial
work and public-history proofs and select their qualified Verus toolchain.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-reserved-serial-controller/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The checker uses one worker. It exposes three unchanged reconciliation
lemmas from the staged original work proof. The strict replay checks
duplicate notice, incorrect public prefix and physical routing controls.
[Strict receipt](evidence.json)
