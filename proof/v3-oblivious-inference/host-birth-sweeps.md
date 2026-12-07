# Interior counts for the observed host task tree

`host_task_lifecycle.py capture --count-user --birth-sweeps OUTPUT -- COMMAND ...` enables one additional observation per task birth, including root enrollment. The tracer waits for the newborn's initial ptrace stop and keeps its creator at the reported birth event. It enables a separate pinned user-mode instructions PMU for the newborn, reads every enabled per-task PMU once, then reads them all again in the same birth order. The observation instant lies after the last read of the first sweep and before the first read of the second. Both stopped tasks resume only after the second sweep. Other threads can continue running throughout.

The opt-in trace binds each pair of sweeps to the birth's serial number and adjacent counter-enable event. Replay checks both complete sets of live PMUs, ordered counts and enabled/running times across the entire lifetime, and terminal samples. An unscheduled newborn can return all zeroes. Its count must remain zero and its stopped creator's count must stay fixed across that pair of sweeps. Failures in counter coverage discard the trace after the launched process tree finishes. Historical terminal-only records keep their original schema.

For one lifetime, let `[L1,U1]` and `[L2,U2]` bracket its cumulative retired instructions at the opening and closing cuts. Monotonicity puts its interval charge in `[L2−U1,U2−L1]`. A future newborn contributes zero before enrollment because ptrace holds it before its first user instruction. A lifetime past its terminal stop contributes its final count at every later cut. This lets the replay also bound the launch prefix and teardown suffix against zero and the complete sum of terminal PMUs. Summing across the same task identities at each cut permits arbitrary interleavings between reads. The result covers the observed host tree in its enrolled user-mode PMU domain. Enclave guest instructions, kernel work and processes outside that tree require other evidence.

The exchange uses the sweeps at creation of the sole proxy thread and at creation of the first subsequent teardown subprocess. These are two tracer observation instants. Other tasks can run between the original kernel events and the tracer's reads. Interior reads and extra stops perturb execution. The measured host owns this evidence. Both signed guest completions and authenticated service offers associate the host samples with their respective fixture epochs through the existing challenge join.

To replay both signed arms in an archive with `counted-admitted` and `counted-refused` subdirectories, run the following from this directory in the pinned proof environment.

```sh
python3 host_birth_sweeps.py ARCHIVE IDENTITY "$V3_BOUND_RECIPIENT_VERIFIER" "$V3_OFFER_VERIFIER"
```

The output contains the opening and closing birth IDs, per-lifetime and aggregate inclusive bounds in each of the three intervals, and the interval arithmetic difference between the two interior observations. Such a difference describes those two exercised epochs. No host signature authenticates the counter readings and the observations do not establish a bound for every input or deployment.

The Verus proof gives each read its own position in the physical run history. The two sweeps need only enclose the chosen cut for every enrolled task. Taking each task’s lower and upper differences and summing over the recorded roster bounds the application observer’s host component. When the two bounds coincide, the host term is exact even though the reads happened at different times. Both guests’ instruction counts remain terms in the resulting application bound. [Physical sweep proof](host_sweep_bounds.rs)
