# Bind a live collector witness to the selected x86 session

The trusted observer can place a `record.Journal` around the two addressed
collector readers. It uses the original socket log's monotonic clock to sample
each successful ingress read. The prompt and local-completion calls remain
separate. The completed fixture's sidecar stays with the trusted observer.
[Collector](../padded-native-v2-live-events/README.md) · [Pipe ingress](../padded-native-v2-event-ingress/README.md)

The checker replays the original signed-policy and native-session
qualification. It binds the collector journal to that session's signed
challenge, enclave launch, replayed socket-call archive, and enrolled
address. It checks which collector, breakpoint adapter, and ingress code the
journal names. The independent observer signs the resulting protected
statement covering both the native run and the ingress evidence. The observer
attests that the hardware collector actually executed and that the original
socket log and the journal used the same clock and address registration.

A prompt remains within the socket-derived causal window, with the ingress
read as a possibly tighter upper endpoint. Local completion follows the
entry to the final response forwarding call and is bounded above by its
ingress read. A read can occur late. Service confirmation has no role in
decoding that marker. This qualification is for the existing successful
single-session fixture. Refusals, stops and unresolved events continue to
need their own deployment outcomes and probabilities.
[Native archive verification](../padded-native-v2-qualification/README.md) · [Event brackets](../padded-native-v2-event-brackets/README.md)

Use the existing native archival qualification arguments and add the enrolled
address and the sidecar obtained from `Journal.completed_fixture`. The journal
and both checker outputs contain the internal client event. Keep them in the
trusted observer's custody. The CLI creates a new owner-only file.

```sh
python3.11 -B proof/padded-native-v2-live-qualification/check.py prepare \
  "${archive_args[@]}" --address "$ADDRESS" --event-journal "$PROTECTED_JOURNAL" \
  --output "$PROTECTED_STATEMENT"
python3.11 -B proof/padded-native-v2-live-qualification/check.py verify \
  "${archive_args[@]}" --address "$ADDRESS" --event-journal "$PROTECTED_JOURNAL" \
  --observer-signature "$OBSERVER_SIGNATURE" --output "$PROTECTED_RECEIPT"
```

`python3.11 -B proof/padded-native-v2-live-qualification/test_check.py` exercises
the original hardware archive's socket cuts, actual collector publication and
ingress on Linux pipes, sidecar substitutions and an ephemeral detached
signature. The sidecar is a test input. Live x86 collection and endorsement
for the approved deployment remain outstanding.
