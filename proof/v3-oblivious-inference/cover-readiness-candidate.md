# Initialized cover readiness candidate

The candidate protects an initialized readiness byte and the optional response under one mutex. An empty slot carries zero. Publication samples the same monotonic clock under the lock and stores the response with its qualified-and-timely bit. At the cutoff the coordinator takes both fields and resets the slot to empty and zero. The public owner protocol still writes the cap, reads one byte, rejects a reply above the cap, and publishes only to an empty latch before the release deadline. The genuine source and previously enrolled client are preserved. [Candidate slot](cover_readiness_slot.rs) · [Cover-only staging](stage_cover_readiness.py)

In the rebuilt x86-64 ELF, the cover coordinator executes **482 user instructions** from freeze setup through successful latch return. Absent records, present ineligible records, and present eligible records follow exactly the same ordered PCs and user-memory addresses when the owner grants a valid bit in time. The machine loads the initialized readiness byte at instruction 33, writes the cap at 207, reads the owner reply at 330, and executes the atomic publication at 476. Restricting to the interval after duplicating the owner fd gives **350 instructions** in each successful case. The enrolled ELF took 354 for an absent record and 355 for a present record in the corresponding interval. [Candidate replay](check_cover_readiness_candidate.py) · [Enrolled replay](cover-latch-schedule.md)

The replay covers an uncontended unpoisoned mutex, initialized stdin, ordinary multi-thread cancellation state, a successful fd duplication, one-byte kernel grants, and the enrolled fast vDSO clock. It compares every PC and data address across records on each of four paths covering success, an over-cap owner reply, a late clock, and a failed compare-and-swap. Three clock boundaries and all four slot-byte states are exercised. Other record bytes are symbolic. The checker compares the genuine role's direct frame writer instructions against the enrolled writer, including its short-write and retry handling. Record cleanup after the joined threads is outside this interval and can still depend on whether a response exists.

The build uses the pinned container and offline dependencies in a separate directory.

```bash
p=proof/v3-oblivious-inference
"$p/build_cover_readiness.sh" "$direct_frame_build" "$new_candidate_dir"
release=output/target/x86_64-unknown-linux-gnu/release/nitro-framed-client
# Run this check in the proof environment with Triton available.
python3 -B "$p/check_cover_readiness_candidate.py" \
  "$new_candidate_dir/$release" "$enrolled_bzimage" "$direct_frame_build/$release"
```

The baseline client has SHA-256 `f9550dd6511e341c7745272b60d0467ba2779dbeb10ab2cd2663ff69d57933be`. The candidate has SHA-256 `e684dad6e6d4a07ad3f9f87b665b73504f626016eddf8dbd6722f9412fc3dc59`. The existing signed v2 guest pins the baseline. Applying the candidate result to a deployment would require a new enrollment. [Baseline enrollment](recipient-client-role.md)
