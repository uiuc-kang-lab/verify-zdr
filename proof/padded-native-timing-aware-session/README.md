# Timing-aware physical V2 session steps

The host selects its next action from the full authorized journal using the
same tape. Each machine step passes that fixed action to the verified repoll
driver. The original session still holds the raw state, native invocation,
pending sample bound and base journal. Its raw observer, protected input,
source authority and held-turn rules govern the delegated step.
[Driver](timing_session.rs) · [Repoll driver](../padded-native-pending-repoll/repoll.rs)

For a fresh ordinary packet or observation action, the scoped typed selector
uses the full-view choice. A pending request still requires the original
policy's independently selected receive and the native entry or repoll
authority. A held packet or licensed observation must agree with the original
held-turn or pace choice. An outer stop selects no machine command.
[Selection and stops](timing_session.rs) · [Original physical session](../padded-native-pending-scored/native_scored.rs)

A matching base append becomes one full row, preserving its original action,
public reply and private delivery. The full journal projects exactly to the
base journal. At a qualified frozen receive, the same appended packet row
carries the authorized native return observation and spends the same one
unit of fuel. The scoped timing permit and repoll sample bound still apply.
When timing is unavailable under that permit, an otherwise qualified base
reply retains its original fields. The test evaluates the full journal.
[First timed return](timing_session.rs) · [Exact return certificate](../padded-native-scored-timed-return/timed_return.rs)

The experiment constructor binds the exact driver, fuel, typed journal, host
policy and test. It starts with an empty native invocation and pending sample
slot. The one-step projection theorem covers a base step whose journal is unchanged
or appends one row for the selected action. A mismatch leaves the full
journal unchanged and blocks continuation through the coherence check. A
weighted application must certify the reached cuts, exact stop and supported
ticket laws for this driver, as well as concrete authority and worker fee
qualification. The retained work callback takes the base view and selected action.
Any additional work for the full-view policy and test needs its deployment cost
qualification. Full-history policy choices that require a different held
decision or an event outside the certified native cut remain coverage cases.

Replay with the qualified Verus toolchain and authenticated Boundary and
roster exports.

```sh
python3.11 -B proof/padded-native-timing-aware-session/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Verification receipt](evidence.json)
