# Addressed prompt and response completion in one stopped history

The joined client state machine allocates prompt, request and response state at
the same session ordinal. The trusted prompt publisher supplies the authorized
one-bit notice. The existing prompt gate consumes it when the host selects that
request. Only a positive selection enables response callbacks at that address.
Pending, rejected and out-of-range sessions ignore those callbacks. Each private
transition uses the existing response completion machine, including the separate
local receipt, service confirmation and qualified private output rules. [Joined
transition](history.rs) · [Prompt gate](../padded-prompt-acceptance/README.md) ·
[Receipt and private output](../padded-client-completion-event/README.md)

For an arbitrary finite reached prefix, the public prompt state equals replay of
the original public prompt choices and notices alone. Its projection leaves out
the private callbacks, including their count. Any emitted client completion or
private delivery requires an earlier positive request decision at its original
ordinal. The private history equals processing the qualified callbacks in their
reached order with the existing completion machine. Consequently a session
has at most one internal completion, and receiving an outcome for a different
ordinal cannot affect it. The original trace fixes the stop cut. [Prefix,
selection and isolation theorems](history.rs)

The controller assumes trusted attribution of prompt completion and subsequent
callbacks to a stable enrollment. A positive request decision allows the
response path to proceed when its authenticated returns arrive. Write success,
peer receipt confirmation and private output remain independently qualified.
Real transport returns and public clock or scheduling observations still
belong to the full stopped trace. [V2 observation boundary](../../assurance/security-experiment-v2.md)

From the pinned verification environment run

```sh
python3 -B proof/padded-client-event-history/check.py
```

The checker rebuilds both prerequisite modules from source, verifies the joined
state machine, and rejects controls that enable private callbacks for an
unselected session, let a rejected prompt enable responses, or feed a private
callback into the public request gate. [Checker](check.py) · [Verification receipt](evidence.json)
