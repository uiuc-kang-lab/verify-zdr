# Executable serial public proposal controller

One installed controller joins the original streaming prompt slot, the
public response threshold, and the singleton own-move cache.
It holds a fixed simulator word and threshold for the session. The
authorized host supplies the original selected action, and the typed
route identifies the scoped request or response. Requests take priority
if both existing route functions nominate the action.

A request selection consumes the original one-shot prompt gate. A
pending or spent prompt supplies the public fallback. A completed
refusal becomes the original negative request proposal. A response
selection runs the checked rank comparison without consulting protected
preparation. Launch, literal halt and no-own-move actions take their
original branches. Other ordinary actions forward a supplied, typed
fallback offer. Return offers borrow their frame.

`Seat::step` proves that this executable sequence emits the exact
selected move of the original common simulator at a reached cut and
updates the cache for the exact original own-move and attempt journals.
`Seat::observe` handles one authorized prompt-journal row in order. Its
reached-cut invariant joins both caches to their original journals.
Starting with the fresh seat and preserving this invariant allows the
same installation to continue across every covered serial cut.

The lowering into the earlier raw common program is proof-only. A raw
history by itself can omit the addressed prompt notice. The proof uses
the actual typed predecessor journal at that cut and proves that this
lowering keeps the original connected source, host policy and geometry.
It never installs a fresh runtime policy at a prefix.

Initialization allocates the original single prompt cell. Each observed
row updates at most one prompt cell. Each selected action performs at
most one cached prompt update or one rank comparison, followed by one
dispatch selection and at most one cached field update. These operations
perform no runtime journal fold, payload copy, or additional allocation.
The selected-action producer and public route classifier remain
caller-supplied. On a fallback action only the work of forwarding and
checking an already supplied offer is bounded here. Arbitrary host
policy, fallback computation, native sender, I/O and deployment
qualification have their own costs and obligations.

## Replay

Use the authenticated boundary and roster exports from the original
streaming prompt and serial dispatch proofs. Select their qualified
Verus launcher, tools directory and Rust toolchain.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-serial-public-controller/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The strict checker compiles the joined executable path using one
worker and rejects changes to threshold handling and prompt selection.
[Strict receipt](evidence.json)
