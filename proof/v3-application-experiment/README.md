# Application witnesses for the V3 length experiment

The two executable adapters call the staged comparison application's prepare and submit operations. At prepare the proof takes the body of the protected game's private witness from the immutable record actually parked by the application. The simulator receives that record's addressed byte count. The host projection in this article disables the optional disclosure instrumentation. No application output or private delivery occurs during prepare.

At submit the proof uses the outcome of the actual application's finishing operation to select the game's publication outcome. A published dummy ciphertext has the authenticated length plus sixteen bytes, and the record queued for receipt processing is the original selected record. All other submit outcomes in this adapter leave the private receipt queue as it was. The distinction matters if the public I/O suppresses a response.

These are individual transition witnesses. Prepare requires a fresh public address. Submit requires agreement of the previously parked application and game states at the addressed seat. Constructing the full scheduler that preserves those conditions across every reachable prefix, accounts for the observations on partial writes and consumes the receipt queue remains part of the end-to-end theorem. The game uses the application's operation outcome as an abstract observation here. The proof does not identify its law with a deployment transcript.

Obtain the lower exports from the continuity graph and the modified application exports from the [V3 application checker](../v3-application-length/check_application_length.py). In the pinned environment run the following command and compare its output with the evidence file.

```sh
python3 -B proof/v3-application-experiment/check.py /graph/applications/exports /v3-exports
```
