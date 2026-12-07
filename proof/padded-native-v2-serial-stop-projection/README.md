# Projection of a stopped serial V2 capture

The verifier takes the exact protected capture and socket archive bytes,
together with independently supplied enrollment, client, policy and source
profile pins. It checks the serial epoch and address, contiguous callback
ordinals, the terminal cutoff, and the entire committed socket prefix. Frame
and notice validation reuse the original stopped observer. Inbound frame
forwarding must have its corresponding captured custody check. The result is
a qualified capture shape. An independent observer endorsement and exclusive
socket custody are additional premises.
[Verifier](verify.py) · [Capture](../padded-native-v2-serial-capture/capture.py) · [Original observer](../padded-native-v2-stop-capture/verify.py)

When relay custody is present, the verifier checks the local TCP binding
shape and one protected sample for each reached upstream operation. A
sample must match that operation's ordinal, method, demand and original
wrapper bracket. The observer signs those sampled records in the review.
[Independent qualification](../padded-native-v2-serial-qualification/README.md)

The optional VSOCK binding identifies one sampled connected stream with
its local and peer endpoints, inode, cookie and relay aliases. The
verified shape checks that the sample's peer matches the selected CID
and guest port and that its aliases are distinct from the TCP leg.
Launch authority and the actual kernel observations remain part of
the protected signed review.

An outstanding callback requires an independently authorized exact
`{ordinal,leg,method,demand}` in that enrollment. The verifier reports the
authorization as a gate admission, with no synthesized syscall entry sample
or socket return. A committed terminal callback failure stays distinct from
a returned zero-byte receive. Successful wrapper timing and notice samples
must end by the lower endpoint of the sealing bracket. A committed gate row
without a matching eligible archive row is outside this timed projection.
The sealing bracket concerns the final frozen prefix, including when a
terminal callback had already retired the gate.
[Serial schedule](../../tee/release/serial_v2_schedule.py)

The local runtime tests cover exact matching, unlicensed and crossed admissions,
late rows, terminal failures, and frame and custody consistency. The producer
integration runs the protected capture on local sockets through complete
forwarding, a timeout, an explicitly authorized outstanding stop, protected
prompt acceptance and refusal, relay custody checks, and partial and complete
response cuts. An offer receive can remain in the qualified stopped prefix
while the response-only projector rejects its nomination. A deterministic race
test pauses an actual receive after the gate commits its bytes and before the
observer wrapper logs them. The trusted stop seals a committed row with no
outstanding call. The wrapper then logs the return after the stop bracket.
The archive and gate agree on the operation and bytes. Projection rejects
the late timing. The signature and deployment role checks belong to the
independent qualification wrapper.

```sh
python3.11 -B -m unittest discover -s proof/padded-native-v2-serial-stop-projection
```
