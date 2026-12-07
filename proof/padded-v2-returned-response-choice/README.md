# The public response choice after an admitted handler return

`process_and_prepare` calls the original fixed-cap endpoint's
`Ready::process`. It retains the pending responder, exact authenticated
request and presented frame, original producer call, returned record
prefix, and stock operand derived by the existing constructor. The
original endpoint obtains that record by passing the producer's actual
completion to the production encoder. The pending responder retains
its session, endpoint, and handshake transcript. Its receive history
adds exactly the authenticated request and its send history is still
unchanged at this cut. The original stock request has the zero request
ID inside the authenticated padded plaintext. The enrolled owner is
supplied by the surrounding trusted enrollment.
[Bridge](returned_choice.rs) · [Original endpoint](../padded-handler/handler.rs)
· [Production encoder](../../tee/boundary/src/composition.rs)

`returning_cut` applies to the qualified original routed seat with the
same enrollment, presented frame, retained request, and actual handler
witness. The original queue checks remain in force. The record and
operand establish preparation from the encoder's contractual result,
for every returned completion. The shared rule uses
`threshold(None)` for every seed. It appends the exact addressed
attempt to the prior journal and has the same next application state as
the original alternate packet machine. Neither a control discrepancy
nor a source discrepancy is charged at this one cut. The rule itself
uses no protected record, status, or later publication.
[Public actuator](../padded-v2-public-response-choice/response_choice.rs)
· [Original service path](../padded-server-read/service.rs)

The fixed x86 build installs the original padded service path. Applying
this local theorem to it requires correspondence between the selected
host decision and the original reached admitted return, with the
trusted enrollment and checked route. A stop or a handler that has
yet to return is outside the positive case. The proof ends before
response sealing and I/O. Wire prefixes, elapsed times, transfer
failures, and client receipt or service confirmation retain their
original qualification requirements. The executable constructor is a
proof witness and was not installed in the selected image.
[x86 staging](../padded-x86-nitro/stage.py)
· [Selected padded service route](../padded-arm64/service.in)
· [Measured endpoint and encoder](../padded-x86-nitro/README.md#authenticated-request-to-model-response)
· [Measured transport](../padded-x86-nitro/README.md#accepted-socket-and-partial-transfers)

## Replay

Use the authenticated boundary and roster exports and the pinned Verus
launcher from the public response choice article.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-returned-response-choice/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The checker strictly recompiles the original response choice graph and
the original issued endpoint with one worker. It rejects controls
substituting the private completion or original wire and disabling an
admitted returning response. [Receipt](evidence.json)
