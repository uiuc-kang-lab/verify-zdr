# Protected notice evidence at a stopped socket cut

The protected recorder takes its clock from the original observer socket log. The log retains a copy of the returned byte slice for each committed call. At a trusted stop the recorder samples that clock, freezes the log and retires the notice readers without a final drain. The sidecar includes just the complete notices already consumed. A partial notice stays unresolved. The original observer must serialize socket-log updates, notice polls and the stop. A trusted controller can also record its one reached pending invocation, including the addressed leg, operation, demand and entry sample. [Recorder](record.py) · [Original observer](../../tee/release/observer_tcp_returns.py) · [Notice ingress](../padded-native-v2-event-ingress/README.md)

The read-only verifier reconstructs the original socket commitment and replays the padded frame boundaries, received and forwarded slices, and permitted next invocation. It checks the observed prefix of the enrolled challenge and the selected offer and receipt fields as far as the prefix reaches them. The clock, call rows and complete notices must fit before the same stop. The entry of a pending send that offers the remaining frame bounds the earliest possible delivery. Actual delivery requires its own observation. The pending record comes from the trusted controller. A stopped prefix can end before a full challenge is available.

Prompt acceptance and refusal require their explicit addressed notice. An absent prompt stays unresolved even when the original stream has returned request bytes. Local completion requires its separate trusted marker after an accepted prompt. Its presence and the observer's receipt transfer are compatible with the service still pending or later refusing. Service confirmation remains unresolved in this artifact. [Verifier](verify.py) · [Separate client and service events](../padded-client-completion-native/README.md)

The verifier consumes the exact socket-log bytes and the protected sidecar. Supply the independently trusted session address, launch ID and enrolled challenge from the original custody context. Omit the challenge for a cut before it is available in full. The CLI returns only a validation result.

```sh
python3.11 -B proof/padded-native-v2-stop-capture/verify.py \
  --socket-returns "$SOCKET_PREFIX" --journal "$PROTECTED_STOP" \
  --address "$ADDRESS" --launch-id "$LAUNCH_ID" --challenge "$CHALLENGE"
```

The local tests use the actual collector writer and notice reader, a real loopback short read followed by a stop, and cuts replayed against an independently pinned original socket archive. They cover a partial notice, an explicit refusal, a pending response send, an internal completion without a service observation, and inconsistent records. A live x86 witness still requires trusted collection at the actual stop, the original pending-call and session custody, and independent endorsement of the protected record. [Test and evidence](check.py)

```sh
python3.11 -B proof/padded-native-v2-stop-capture/check.py
```
