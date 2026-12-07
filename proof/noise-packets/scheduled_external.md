# Ordered cancellation for an unregistered public-model request

A released-key responder can ask for the next authorized cancellation decision at each actual production poll. The scheduling port receives no request body, request ID, model data, or future-event list. Its only operation returns one decision. A returned ciphertext comes with ghost evidence for the complete current request, concrete model-permitted plaintext record, and ordered observations from this computation. The experiment permits adversarial scheduling and cancellation and makes the weights public. [Experiment](../../assurance/security-experiment.md) · [Fixed-event predecessor](public_external.md)

## Polls and exhaustion

At a poll, `Some(false)` continues computation. `Some(true)` takes the production cancellation branch. The producer encodes the current request's cancellation result and the continuation uses the session's released send key to seal it. If the port returns `None`, the same local control flow stops computation, and the continuation discards the result before encoding or sealing. This consumes the one-use epoch. Resuming after an unavailable decision would require a suspended computation, outside this interface.

The formal trace consists of zero or more continue decisions, optionally followed by a single cancellation or unavailable answer. A successful release excludes an unavailable answer. A rejected application payload can return without polling. Partial framing, a failed tag or an invalid record header prevents model invocation. The responder's existing second-flight flush gate, released receive/send keys, exact response framing, one-use writer, response flush and receipt digest remain part of the checked path. [Port and trace](scheduled_external_polls.rs) · [Release type](scheduled_external.rs)

A live source can choose each result when its no-argument method is called. Its authorization and availability at that time are environmental premises. The concrete `Tape` source represents a finite recording of decisions already authorized for replay. Its cursor reads just the next entry, and exhaustion returns `None`. A recorded plan and consumed history are available only in specifications. No executable method on the scheduling interface reveals a later entry or requests a future event. An adaptive construction must supply a live port or an already-authorized prefix.

## Production correspondence

The checker stages the pinned predecessor stack and keeps the original generic producer, tokenizer, encoder and generation implementation. It adds a specialization whose callback argument is the ordered port. The four queries occur at the source-identical initial, prompt-prefill, token-selection and subsequent decoder-step sites. Each port query extends the actual source observation history exactly once. Before each query the verification checks that the number of new observations is below 2,304 for the production capacities. The wire theorem carries that bound through inference and response creation. A recording with 2,304 authorized decisions remaining therefore covers the poll count for one bounded computation. The independent generic proof supplies the finer prompt-, capacity- and token-dependent bound. [Staging](check_scheduled_external.py) · [Generic production bound](../model-decoder/generation_poll_budget.md)

The ordinary Rust comparison runs both the specialization and the original production `Producer` with a live, stateful closure. Ten real-checkpoint cases check the exact observed prefix, response status and ID, framed ciphertext and receipt. They include cancellation at polls one, two and three, an adaptive decision, exhaustion before the first and second polls, a completed context-limit request, a rejected payload, a bad tag and a bad receipt. Third-poll cancellation executes one real decoder step first. Both a completed request and a cancelled request leave their prepared trailing decisions unread. [Checked replay](scheduled_external_evidence.json) · [Vectors](scheduled_external_vectors.rs) · [Checkpoint](../../assurance/evidence/encrypted-model-9a01ad8.json)

Run from the repository root.

```sh
source scripts/env.sh
python3 proof/noise-packets/check_scheduled_external.py --weights /path/to/weights.bf16
```

This proof starts with an actual class-miss key release and a flushed responder flight. An ideal owner identity, private `Connect` and `Submit` accounting, and general host and cryptographic history coupling remain open. Connecting real Linux poll events to that ideal scheduling port at the corresponding times is a separate simulation obligation. [Linux poll](../model-decoder/cancellation_poll.md)
