# Local implementation review, 2026-11-26

These were separate source reviews by collaborating AI agents within the
implementation task. Reviewers did not author the components they reviewed.
They are internal review evidence, not an external security audit or a proof of
the verifier, compiler, cryptographic primitives or hardware.

## Reviewed connections

- The protocol reviewer examined the actual producer, text and generation
  implementations and their relational contracts. Successful response bytes
  depend on the current request, immutable model and public capacities; old
  cache/scratch/output contents are absent from the successful-body relation.
  Cancellation can prevent success, while status, timing, availability and
  callback side effects remain outside that relation.
- A separate integration reviewer traced executable/tokenizer authentication,
  the authenticated private model copy, `Workspace::producer`,
  `serve_producer`, the checked handler, and encrypted response selection.
  The review confirmed the documented distinction between the constructor's
  exact-byte model theorem and the reviewed loader's approval checks.
- The lifecycle reviewer examined release signing, canonical receipt parsing,
  inventories, fresh builds, copied artifact hashes and packaging concurrency.
  A second reviewer read the resulting fixes independently.
- The protocol implementation and Snow adapters were reviewed together for
  session key/prologue/role/nonce correspondence and preservation of exact
  handshake/transport relationships. SHA/Noise/PKI implementations remain
  explicit trusted primitive boundaries.
- The Snow erasure changes were separately reviewed against the selected,
  locked dependency field graph and its destructor behavior. The two flat hash
  object wipes have narrow unsafe scopes; transient primitive/compiler copies
  and abnormal termination remain documented gaps.

## Findings resolved before integration

The tokenizer review found repeated scanning for an added-token boundary across
short regex pieces. The checked encoder now retains the next plain-span boundary;
reference and scaling evidence are recorded separately under `validation/`.

The release review found that a successful filtered Cargo invocation can execute
zero model tests. The gate now requires the exact named model test to execute and
pass, both when producing evidence and when validating it.

The release review also found that checking a policy against a supplied PCR JSON
file did not link those PCRs to the actual EIF. Finalization now independently
inspects that EIF, validates its CRC and any present signature, compares its
computed PCRs, and binds the inspected file hash and result in the signed
receipt. The offline consumer checks that signed relationship. This still
trusts the builder and Nitro CLI and is not hardware attestation.

The reviewed `d6845e6` snapshot checked 402 inference/text obligations, 71 protocol
obligations and 8 concrete producer obligations with `--no-cheating`. The small
UTF-8 standard-library premise crate is explicitly exported separately. These
counts describe the reviewed source snapshot; the release gate records exact
commands, current source/dependency bytes and logs for each candidate.

See [the composition scope](service-composition.md),
[erasure inventory](../tee/ERASURE.md), and
[release acceptance](../tee/RELEASE.md) for assumptions and exclusions. No
production signing key, signed EIF or Nitro hardware acceptance was supplied or
claimed by these local reviews.

The later [observable-confidentiality extension](observable-confidentiality.md)
adds proof obligations and separate reviews of the effect/lifecycle adapters.
The earlier counts above are historical, not the current candidate totals.
