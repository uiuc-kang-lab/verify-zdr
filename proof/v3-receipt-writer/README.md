# Writing the addressed receipt and polling its private result

The driver starts with an application seat that has published the record held under its context, attempt and socket in the V3 receipt queue. It executes any finite sequence of transfer counts and successful or failed return reports on the original receipt writer, then calls the checked private poll. Every prefix can be run separately. A positive transfer returns the exact slice of that writer's wire buffer at its prior cursor. Return reports carry the actual application's applied flag.

Both original writer operations preserve the published record and its three-part address. The loop also preserves the private port through partial progress and failures. A successful poll consumes the original game queue entry and appends exactly those bytes on the real private port. An incomplete poll retains the queued record. There is no assumption that a chosen sequence finishes a receipt. The theorem begins at publication with synchronization for that seat. Other kinds of scheduler action and the probability law for the commands remain part of the full application proof.

The checker reconstructs the registered V3 application, strengthens only proof postconditions on the upstream writer operations, then verifies the full augmented crate. Changing the transfer call to read the request writer is a rejecting control. [Private poll](../v3-receipt-completion/README.md)

```sh
source scripts/env.sh
python3 -B proof/v3-receipt-writer/check.py /graph
```
