# Sign and verify the serial V2 capture

Run `qualify.py installation --help` to prepare the exact installation
statement. It identifies the selected signed policy and x86 artifacts,
port on the loopback relay, authorized address and enclave launch, and
the serial gate, collector, and review sources. The operator signs
those bytes. The operator and observer keys have independently supplied
SPKI pins and distinct signing components.
[Installation and stopped review](qualify.py)

For guarded relay custody, include `--relay-pid` and
`--relay-start-ticks` when preparing the operator installation and on
all corresponding review commands. The installation binds the PID,
start tick, selected relay digest and authorized loopback port.
The `capture` command also requires `--relay-pidfd` from the original
authorized launch. The stopped review binds the protected custody records
and checks their association to the original reached socket operations.
The protected records add no field to the V2 public view.
[Sampled relay custody](../padded-native-upstream-relay-custody/README.md)

For the stronger route qualification, also include `--enclave-cid` on
the installation and corresponding capture and review commands. The
operator statement binds that CID and guest port 5000. Capture compares
the CID with the trusted Nitro launch record before opening the forwarding
path. The stopped observer endorsement binds the sampled connected VSOCK
peer to the same relay and reached upstream calls.
[VSOCK custody](../padded-native-vsock-peer-custody/README.md)

The `capture` command checks that installation signature before opening
the forwarding path. It supplies the checked client, policy, operator
key and launch snapshots to the protected collector. The collector still
requires a selected x86 client host and the already-enrolled Nitro relay.
[Serial capture](../padded-native-v2-serial-capture/README.md)

For a protected workload, add `--prompt-input-fd` to `capture` and pass
the readable descriptor from the trusted environment. The installation
selects the same client, policy and two-token limit. The descriptor
supplies stdin directly. The protected record covers the original
addressed acceptance or refusal bit, and any separately witnessed local
completion. The prompt path, plaintext, length, private result and
rejection reason stay in the trusted client boundary.

After a stop, the `prepare` command matches the committed socket and
capture bytes against the installed source profile and original frame
frontier. An outstanding callback needs the exact nominated request
authorized by the observer. The observer signs the resulting statement.
The `verify` command authenticates that signature and emits an
owner-only receipt. Each command has its own `--help`.
[Stopped projection](../padded-native-v2-serial-stop-projection/README.md)

The protected review identifies the observer's input mode with the stop.
It binds whether the run used the public fixture or the protected input
descriptor.

For the last committed upstream response receive at the cut, supply
`--authorized-return` with the exact nominated request and
`--response-frame` with the independent model frame to `prepare` and
`verify`. The signed review binds the original callback ordinal, returned
bytes, wrapper samples, and the digest of the entire supplied frame.
[Deterministic acquisition](../padded-native-v2-serial-capture/README.md#stop-after-an-exact-logged-response-receive)
can use the same nomination as `--stop-after-response` on the authorized
`capture` command. A failed or missed nomination earns no return
qualification. The resulting stopped file is reviewed through the same
signed interface.
`capture --stop-on-complete-response` instead resolves the first
complete response's original final receive from the actual socket log.
The private `complete-response-request.json` supplies
`--authorized-return`. Compare `complete-response-frame.bin` with
the independently qualified frame used for `--response-frame`.
[Complete response acquisition](../padded-native-v2-serial-capture/README.md#stop-after-the-first-complete-response-frame)
[Returned response projection](../padded-native-v2-serial-return-source/README.md)

The receipt binds a selected observation at one stop. Deployment must
establish exclusive gate ownership, trustworthy authority and actual
native timing and observation laws. Local tests use ephemeral signing
keys and controlled stopped data. A stop can race a socket return before
its clock row is committed. If the projection cannot match that capture,
the application bound keeps the trial's full original weight as
uncovered. [Uncovered-weight accounting](../padded-partial-packet-realization/README.md)

```sh
python3.11 -B proof/padded-native-v2-serial-qualification/test_qualify.py
```
