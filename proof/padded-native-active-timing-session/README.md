# Active observations in the timing-aware V2 session

A host may choose an authorized observation from the full typed view while
a receive is outstanding. The wrapper gives that fixed choice to the active
native driver. Entry uses the original observation authority on the base view
and requires a healthy outstanding invocation. A qualified observation appends
one exact row in one Local step. It preserves the raw state, packet projection,
frozen invocation and most recent pending sample. The observation sends no
private delivery and uses the full journal for the stopped test. A denied
observation stops without recording a substitute reply.
[Active timing proof](active_timing.rs) · [Native observation authority](../padded-native-pending-auxiliary/active_aux.rs)

Steps outside the active observation use the original timing-aware transition
and test. In particular, a selected packet's Local return retains its exact
certified timing, original packet bytes, private projection and machine fuel.
The experiment starts with the original body and an empty physical slot. Its
fee theorem prices the actual extended driver with the same initial state,
fuel and full test in both packet orientations, subject to the existing
worker qualification.
[Timing-aware session](../padded-native-timing-aware-session/timing_session.rs) · [Worker fee](../padded-sensitive-worker-cost/sensitive.rs)

A deployment must supply independently authorized sources and the actual
reached cuts, weighted branch laws and pricing qualification. The one-step
proof connects the observation to the scored experiment used for those
obligations.

```sh
python3.11 -B proof/padded-native-active-timing-session/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Checker](check.py) · [Verification receipt](evidence.json)
