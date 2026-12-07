# First-positive deadline bounds from interval observations

This Verus article checks inclusive deadline tests on fixed weighted real and
ideal traces grouped by the complete permitted public view at decision time.
Each row retains its original weight and view. An observation gives a certain
stop, a closed interval for a guaranteed first positive read, or an earliest
possible read with no guarantee of a return. The actual elapsed time must be
consistent with that observation.

- `fixed_policy` bounds the signed score of every common view-dependent rule
  below and above using the two endpoint assignments. Each assignment preserves
  both whole-arm masses, including the weight of stopped and censored rows.
  Dividing by the same positive product of arm masses gives the corresponding
  normalized acceptance gaps.
- `robust_limits` bounds each signed optimum from above and gives one rule that
  witnesses the conservative lower score for every compatible assignment.
  Evaluate both orientations to obtain bounds on the best absolute gap. The
  optional-stop form invokes the original `deadline::adaptive_deadline`. The
  mandatory-deadline form reuses its exact vote and candidate lemmas with a
  deadline-only starting point.
- `selected_candidate` proves the chosen rules use original finite endpoints,
  deadline zero, or explicit stop when authorized. A unit shift in the internal
  time representation gives explicit stop zero ballots and preserves inclusive
  acceptance at actual deadline zero.
- `upper_attained` constructs a compatible interval completion that achieves
  the upper score. Using sharpness for a physical population requires that the
  endpoint assignments can occur jointly under its timing law.

Deployment use requires qualified original populations, decision views and
timing observations. Deadline choices that affect the reached trace require
action-conditioned timing laws. The [action-conditioned deadline article](../padded-v2-deadline-interval-support/README.md)
treats that setting separately.

After loading the Verus toolchain environment, run
`python3 -B proof/padded-v2-first-positive-interval-bound/check.py` from the
repository root. The replay checks the unchanged original deadline source and
this interval article with one worker, strict verification and compilation. It
also rejects treating a possibly absent return as guaranteed and equating
explicit stop with deadline zero. [Receipt](evidence.json)
