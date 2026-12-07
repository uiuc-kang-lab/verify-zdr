# Deliver a reached pipe outcome at the original V2 stock request cut

The host has already chosen an ordinary action on its original public
history. The checked stock entry point requires that the fixed request
classifier nominates the enrolled stock slot for that action. It then
polls the matching open source once. A foreign address or retired reader
makes no read call. The source supplies only the actual read outcome
and bytes. It never supplies the decoded prompt decision.
[Enrolled stock entry point](delivery.rs) · [Fixed request router](../padded-v2-serial-route/README.md)

When that read finishes a canonical record, the entry point immediately
delivers its decoded bit to the integrated controller. The delivered
notice extends the typed prompt history before the action is dispatched.
The raw history, descriptor capacity, own-move cache, and remaining
fuel are preserved at delivery. The original seat is ready with that
exact bit, including a completed refusal. The stock turn then uses the
program lowered at the updated typed predecessor. Its returned decision
and own-move journal agree with the original simulator at this cut.

A pending read supplies no notice. Clean EOF closes the reader and
preserves a previously ready slot for selection. A malformed record,
truncated EOF, or fatal read result latches failure. That invocation
returns its read disposition and leaves dispatch fuel untouched. Later
attempts on the failed enrollment cannot start another read or advance
the stock action. A fresh epoch requires fresh enrollment. [Read outcome
semantics and original pipe bounds](../padded-v2-enrolled-reader/README.md)

The fixed controller and gate share a proof invariant at every live
poll. While the descriptor is open, the seat has retained a notice
exactly when the enrolled parser is complete. Returned data preserves
the original byte, positive-read and notice budgets. Repeated empty
polls still incur their own call costs.

Applying this theorem to a deployment requires a source implementing
the original protected descriptor's read outcomes, authenticated
enrollment and timing, the received observation for a reached stock
step, and a router realizing the fixed program. The Linux pipe replay
exercises the read adapter with real descriptors under x86-64 QEMU.
The generic source contract and proof witnesses are distinct from a
timing or confidentiality measurement on Nitro. Native error codes and
previously committed observations still enter the deployment's stopped
transcript. [Linux replay](../padded-v2-enrolled-reader/x86/README.md)

## Verification

With the qualified Verus launcher and tools directory, use the
authenticated boundary and roster exports.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-enrolled-controller/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The checker recompiles the reached-router and reader stages. It
strengthens the controller notice postcondition to expose the original
own cache and ready slot after delivery. [Strict receipt](evidence.json)

The native AArch64 Linux harness links the library emitted by this proof
and runs the integrated seat and lazy router with a real pipe. Its
fixture checks the accepted and refused stock moves, one-shot spending,
and retirement without another read or dispatch. [Linked runtime replay](linux/README.md)
