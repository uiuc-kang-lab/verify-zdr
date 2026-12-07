# Causal public history for the V2 prompt notice

The extended public history carries the original raw rows and the addressed prompt notice in their reached order. A notice carries only the existing session address and the acceptance bit. The controller retains its own selection calls in the same order. Projecting to the public history drops those own calls. Projecting again to the original raw history preserves every original row exactly, including any raw bytes and signal already in its type. [Typed journal and projections](history.rs) · [Existing raw history](../padded-raw-return-driver/driver.rs)

The checked lookup starts with the enrolled slots processing and folds only the prior typed journal through the existing prompt gate. A selection during processing waits. A completed notice can enable its addressed selection once, and another address has its own slot. Trusted completion makes the notice available at its reached callback. A repeated completion or an out-of-range address leaves the public history as it was. Substituting the private rejection reason or formed input while preserving the bit gives exactly the same public journal. The executable row adapter uses the same gate operations for incremental updates. [Causal and one-shot proofs](history.rs) · [Original prompt gate](../padded-prompt-acceptance/gate.rs)

The interface is generic in the original raw row type. The V2 packet controller can instantiate it with the existing public raw signal and observation pair. Its transport and handler consume the original projection. Its prompt selector uses the typed prior journal and the controller's own actions. Binding the trusted completion append and the controller's selection to the same actual reached application cut is the integration condition. [Original request handoff proof](../padded-prompt-acceptance/application.rs)

Replay in the qualified Verus environment.

```sh
python3.11 -B proof/padded-causal-prompt-history/check.py
```

The controls reject inventing a bit before completion, selecting a different session and dropping an original raw row. [Replay checker](check.py) · [Strict verification receipt](evidence.json)
