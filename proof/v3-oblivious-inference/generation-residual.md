# Cancelling the service generation in a paired count

For the enrolled ordinary worker, one full call through all 262 decoder steps, including the generation caller and resets, retires 2,015,148,178,841 user instructions. A cut inside a step or reset can charge a strict fraction of that total. The existing worker order and native progress lemmas identify the charge for a particular task birth and invocation.

The paired theorem in `generation_residual.rs` sums every remaining service user instruction directly from the run sequence and includes every recipient user instruction. For each arm it derives the generation charge G from the two native cursor positions. Write R for that remaining guest count, H for the host interval from the double sweeps and T for the physical total. Then

    (R₂ − R₁) + (H₂.low − H₁.high) ≤ (T₂ − T₁) − (G₂ − G₁)
                                  ≤ (R₂ − R₁) + (H₂.high − H₁.low).

Two windows crossing their respective full calls have equal G. For a partial, absent, or differently scheduled call, the expression retains the measured progress difference. In particular, two valid cuts one instruction apart inside the first decoder step have different counts even if both workers eventually finish. A regression mutates that example to demand equal counts.

The adaptive theorem checks a separate cumulative prefix at each reached observer action. Its residual certificate bounds R, accounts for actual generation progress, and requires the host-plus-residual interval to collapse to the required public reading. It calls the existing whole-run theorem to preserve all observations and absolute receipt counts, with arbitrary host decisions and early termination. Equality in the signed terminal receipts alone supplies none of the intermediate cursor evidence.

Using the theorem in deployment requires faithful sweeps, correct role and component assignment, and matching native worker windows covering the same physical runs as each stop. The current scoped-worker witness handles one identified invocation per prefix. It excludes competing labelled worker invocations from that witness; the result does not charge work from a different invocation to the selected generator. A nonzero response can witness successful generation on an appropriate route. A sentinel or late response by itself does not establish how far the worker ran.

## Provider-side instruction grants

The service grant proof begins at entry to the ordinary enrolled generation call. Its capacity includes the caller, every decoder step and all resets. A provider tracks the service worker by lifetime and dynamic invocation. Each grant debits that task's actual user-mode runs against both the public grant and the remaining 2,015,148,178,841-instruction capacity. If the call still has work, the stop must exhaust the grant. Execution may interleave with other tasks or migrate between CPUs. This rule fixes the worker's progress at every stop, including partial steps, from the opening ordinal and cumulative debits.

For a recorded native cursor, the theorem derives its closing ordinal from the debit. If two cuts each land inside a decoder step, the native step intervals are disjoint in ordinal space, so the decoder round and offset also agree. The premise specifies neither the matching round nor the matching closing cursor. This result concerns the instruction offset inside the decoder. Identifying a particular kernel PC or data access there requires its own instruction trace.

The aggregate includes every other service and recipient task and covered host user instruction. The physical sweep theorem leaves a bounded host interval and explicitly retains nonselected guest work. The adaptive theorem allows the next grant or early stop to depend on all earlier cumulative physical counts; agreement additionally requires a common residual increment at each reached round. Its negative control removes that premise and fails verification.

This contract requires the correct ordinary entry and layout, lifetime and invocation attribution, precise retirement debits and an actual enforced stop or a completed call. A cancellation, fault, blocked worker or unrelated on-thread handler needs its own accounting. Work after the final RET, even under an unspent grant, belongs to the next interval. Signed arrivals, timer wakes and two host PMU sweeps do not alone instantiate a service guest instruction-grant provider.
