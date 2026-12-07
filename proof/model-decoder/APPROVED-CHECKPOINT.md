# Which checkpoint produced the client's answer?

Choose a checkpoint byte string once, before considering any session. Its artifact hash must equal the model digest at deployment index 1 in the client's policy. For each observed client success, the proof identifies the **private response the client opened** and the **plaintext of the request the client encrypted**. A wrong response for that request implies at least one of two events.

- The successful opening lacks the matching responder send required by the existing receipt-origin relation.
- The authenticated loader's newly received bytes differ from the selected checkpoint and the two distinct byte strings have the same artifact hash.

The response criterion requires the client's actual private record to be a permitted successful inference response under the selected checkpoint, original request, shape and output capacity. It also requires every independently produced permitted success for those public inputs to equal that record. This includes the request identifier and output body. An empty set of comparison executions cannot establish correctness on its own, because the client's response must itself be permitted. The public receipt continues to hash the encrypted record. [Verus article](approved_checkpoint_receipt.rs) · [Original client receipt](application_receipt.rs)

## Byte identity and session correspondence

`load_selected` calls the original owned loader with the deployment's model slot. On success its immutable contents equal exactly the newly received suffix, and the loader observed EOF. If this suffix differs from the selected checkpoint, the two strings constitute the collision witness. In the serving path, `load_and_serve` constructs the producer from the authenticated model and puts its artifact hash in bytes 68–99 of the initial offer. For the client, `actual_hash` obtains the parsed offer prefix from the verified receipt and applies `approved_model` to the real client approval. The receipt hash and artifact hash have separate parameters. [Owned loader](../../tee/boundary/src/artifact_loader.rs) · [Startup and approval](../../tee/producer/src/startup.rs)

The session theorem takes the successful native capture and the actual loader receive history and send event from the same server invocation. The two directions of the channel matter. When the response origin matches, the server must have opened the request plaintext in the client's first encrypted application event. The 32 model-digest bytes in the issued offer must also match the corresponding bytes in the client's received offer buffer. The `delivered_offer` lemma derives the latter fact from delivering that offer intact, allowing extra bytes in the caller's buffer. These are explicit session-correspondence hypotheses. The receipt-origin predicate alone covers the response direction. [Origin relation](../../tee/producer/src/client_receipt.rs)

`checkpoint_agreement` applies the concrete request-record theorem and the producer's history-independence result. The native trace may have a different cache history or workspace from another permitted success. Neither the reference answer nor equality between the loaded and selected models is an input to the reduction. [Application record](application_record.rs) · [Response uniqueness](../../tee/producer/src/lib.rs)

## Finite histories

`wrong_mass` accepts a finite weighted law whose individual draws each contain an arbitrary number of successful visits, including zero. The checkpoint is shared across the entire law. The mass of draws containing a wrong success is at most the mass of draws containing a missing origin or a witnessed checkpoint collision, and at most the sum of those two masses. For positive total weight, dividing by that common total gives the corresponding probability inequalities. The argument permits dependence between sessions and charges an overlapping bad event only once in the union bound's first inequality. It supplies a reduction without a numerical estimate for either bad-event probability.

Run the pinned Verus checker with controls to rebuild the strict inference, boundary and producer crates, then verify the rejection of each mutated article.

```sh
python proof/model-decoder/check_approved_checkpoint.py --verus /path/to/verus --controls
```

[Recorded verification](approved-checkpoint-evidence.json)
