# V3 private delivery at a completed receipt

The application receives a poll naming a context, attempt and socket. The wrapper checks that address on the live session table and calls the original `Sessions::complete` on its socket. Completion requires the receipt writer to have finished. The check strengthens the original method’s postcondition to identify the published response and the flushed writer moved into its returned witness.

The matching experiment operation uses the original joint environment’s private-delivery interface. If the reached writer is done and its published record is in the addressed queue, the operation removes that entry and privately delivers the original bytes to (attempt, context). The public return is silent and the simulator keeps its existing length information. An early or misaddressed poll delivers nothing. A repeat after successful delivery cannot deliver again, even with a stale positive completion flag.

The correspondence assumes that at a finished receipt the queued record agrees with the application’s published response. The previous submit proof establishes that equality at publication. The intervening scheduler must preserve it across reads, writes, failures and interleavings until polling. The checker independently rebuilds the registered V3 application and original joint game and verifies the augmented crate.

```sh
source scripts/env.sh
python3 -B proof/v3-receipt-completion/check.py /graph
```
