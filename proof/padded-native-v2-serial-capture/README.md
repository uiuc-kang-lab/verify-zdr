# Protected capture through the serial V2 sockets

The launcher uses the selected signed policy and sealed x86 client. It
checks the original traced client's identity and socket before each
inbound frame. The unchanged frame forwarder reads and writes through
the two views of one serial gate after enrollment.
[Capture](capture.py) · [Socket gate](../../tee/release/serial_v2_sockets.py)

The capture writes the original return archive and an owner-only stopped
journal. The journal keeps the exact committed byte prefixes, source
hashes, protected notices, and the stop bracket. An outstanding callback
records gate admission. Its entry into the native syscall needs its own
evidence.
[Stopped projection](../padded-native-v2-serial-stop-projection/README.md)

The optional relay custody check takes the authorized relay PID and its
kernel start tick, plus the held pidfd supplied by the trusted launcher.
It checks the selected relay executable and waits for the accepted TCP
socket and the relay's original TCP duplicate before beginning forwarding.
Each reached upstream call has a protected check of that same binding,
identified by its global callback ordinal, operation, demand and wrapper
clock bracket. A failed check seals the reached prefix before the proposed
call enters the gate. VSOCK destination, exclusive topology and the timing
effects of these checks need their own qualification.
[Relay custody guard](../padded-native-upstream-relay-custody/README.md)

Adding the authorized `--enclave-cid` selects the stronger route mode.
The collector checks the original Nitro launch record and waits for the
same pinned relay's connected VSOCK socket and its original aliases. It
checks the actual kernel peer CID and port 5000 with every sampled upstream
call. These protected samples also carry the socket inode and cookie.
The caller still supplies exclusive topology, launch custody and the
timing law for the deployed observer. [VSOCK sampler](../padded-native-vsock-peer-custody/README.md)

The default runs the successful public `hello` fixture. To capture a
protected prompt, pass `--prompt-input-fd` with a readable descriptor
already held by the trusted caller. The descriptor goes directly to the
client’s stdin, and the client reads it after the authenticated handshake.
The observer discards stdout and stderr. It records the input mode and
the original public transport observations. Prompt bytes, input path,
input length, result and rejection reason stay private. The native token
argument remains two.

A negative addressed prompt notice records its original bit and seals the
reached prefix before any request forwarding. A positive notice continues
through the usual forwarder. The protected journal records a local
completion only from its separate original marker. A protected input
capture leaves the public fixture completion flag false.

For an authorized selected-profile capture, use the entry point that
checks the operator's installation signature before opening the
forwarding path. Local tests run the completed fixture, timeout, and
stop with an outstanding receive through the real loopback path. The
deployed route still needs exclusive ownership and an independent
x86 witness.
[Authorized capture](../padded-native-v2-serial-qualification/README.md)

```sh
python3.11 -B -m unittest discover -s proof/padded-native-v2-serial-capture
```

## Stop after an exact logged response receive

The optional `--stop-after-response` input is a protected JSON file with
`address`, zero-based original `ordinal`, `leg` set to `"upstream_relay"`,
`method` set to `"recv"`, and the exact positive `demand`.
In this mode the original wrapper records its return and bytes before
the trusted observer freezes the serial gate at that ordinal. The
observer checks that the actual original prefix was at the response
receive frontier and exits before the forwarder can use the returned
bytes or start another operation. A mismatch preserves the stopped
prefix and reports failure. This mode and an asynchronous stop
controller are mutually exclusive.

Use the protected return nomination and independently supplied full
response frame for subsequent signed review. The stopped run need only
have received the selected chunk. The observer work and the deliberate
stop are part of this acquisition's actual timing. The option publishes
no new V2 event.

## Stop after the first complete response frame

`--stop-on-complete-response` follows the original socket prefix through
the checked frame cursor. It stops after the logged receive that fills
the response frame, before the original forwarder forwards it. The exact
global callback ordinal and demand come from the original return, even
when earlier reads return short. This mode is exclusive with a nominated
ordinal or an asynchronous stop controller.

The private archival directory then contains the owner-only files
`complete-response-frame.bin` and `complete-response-request.json`.
They hold the original header and ciphertext from the frozen socket
prefix and the exact addressed receive nomination. A response ending
before the frame is complete creates neither file and retains the
actual stopped prefix. The copied frame is physical capture evidence.
The existing signed review compares the same reached bytes with the
independently qualified model frame. Cursor tracking and freezing are
observer work and belong to the measured route's timing.
