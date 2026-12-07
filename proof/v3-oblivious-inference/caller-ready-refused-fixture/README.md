# Named refused fixture with caller-confirmed readiness

This qualification registered one refused fixture before launching the service and recipient enclaves. It is separate from the two previously registered random draws, which both selected admitted. The host used collector commit `08f66889` and the flags `--fixture refused --caller-ready --preconnect-service --native-serial-service --native-outer`. The host read the named synthetic record only after the separately enrolled caller returned its readiness acknowledgement and the opening samples were taken. [Neutral campaign](../caller-ready-random-fixture/README.md) · [Readiness protocol](../caller-ready.md)

The signing bounds use the last request byte and first response byte of the signed action. Under the enrolled origin source order, signing occurs between those cuts. The detached count includes the prepared wrapper and the caller. The 211–305 instruction subset from successful readiness to request entry is conditional on the caller’s enrolled user-mode code, single-threaded libc and documented socket grants. [Compiled caller count](../ready-caller-read.json) · [Origin order](../signed-receipt-order.md)

## Result

The refused action passed strict replay with 71 launcher task lifetimes and successful terminal statuses. The detached PMU recorded **10,460 user instructions** from opening through signing, the same observed value as both admitted trials. The combined launcher and detached interval was **656,295–2,059,689**, including 645,835–2,049,229 launcher instructions. The caller’s checked 211–305 instruction stdin subset leaves **10,155–10,249** detached instructions outside the subset. Through process-tree exit, the combined count was 140,496,989. [Full signed result](verified.json)

This is one qualification of the refused path. It used a named fixture and the admitted cohort used independently drawn fixtures. The observed equality for the detached scopes does not establish an all-input equality theorem. CIDs 523 and 524 were terminated and the host restored its empty inventory, CPU pool `1,33`, online set `0,2-32,34-63` and zero 2 MiB huge pages on node 0. Recombining the raw trace and task-group records reproduces capture SHA-256 `3f7cf596b4b71c0bbd872ac54b9e88c2a34cf32367cab693e8bd6d34fca0e88c`.

The archive contains the original public transfers, caller evidence, host and PMU records, and all prospective thread-group observations for the single registration. Run the verifier in the pinned proof environment.

```sh
python3 -B proof/v3-oblivious-inference/named_ready_trial.py \
  proof/v3-oblivious-inference/caller-ready-refused-fixture \
  /path/to/verify-private-ingress /path/to/verify-public-offer /path/to/verify-private-completion
```
