# Reserve an original signed serial V2 launch once

The optional controller reserves one signed VSOCK-guarded serial launch in a trusted owner-only directory. It verifies the original operator installation and its independent launch-file digest, checks the launch ID and CID against that installation, and confirms the original held relay pidfd and start tick. It then acquires the directory's exclusive lock and writes the active latch and permanent one-use marker before the selected capture can run. The marker is keyed by the original canonical Nitro launch ID, so signing a second installation for that launch cannot spend it again. [Controller](custody.py) · [Signed serial capture](../padded-native-v2-serial-qualification/README.md)

Use `with reserve(directory, ...)` with the same installation inputs and original held pidfd as the serial qualifier. Supply the actual launch file and its independently checked `expected_launch_sha256`. Call `lease.capture(output=..., journal=..., timeout=...)` once. The controller passes protected snapshots of the original inputs to the existing authorized capture, which retains its executable, socket, and route checks. The returned lease digest names the durable active record. A failure or owner exit leaves the latch in place.

To require pre-forwarding readiness for a capture, pass
`readiness=ReadinessEvidence(before, running, expected_before_sha256,
expected_running_sha256, statement, observer_signature)` to
`lease.capture`. The original inventories and the observer's signed
readiness statement are protected files. Under the held lease the
controller verifies them against the reserved launch, operator and
observer keys and exact active claim before invoking capture. It checks
the original relay pidfd around that verification. A concurrent capture
call is rejected during admission. An invalid endorsement leaves the
reserved lease available for a corrected attempt and preserves its
active latch and one-use marker. Existing callers may omit this option.
The observer still establishes the trusted origin and acquisition order
of the inventories. [Readiness verification](../padded-native-serial-launch-readiness/README.md)

An operator may supply `stop_after_response` for one exact original relay
response receive in the protected capture. The one-use controller passes
that nomination to the capture under the held lease. The resulting signed
cut still needs the original response frame and independent review.
When TCP fragmentation leaves the original receive index unknown before
capture, select `stop_on_complete_response=True` to stop at the logged
receive that completes the first original response frame. The protected
capture records the actual nomination and the full received frame.
[Protected serial capture](../padded-native-v2-serial-qualification/README.md)

After the capture ends and the original relay's pidfd reports exit, the independent observer supplies the actual trusted Nitro inventory acquired after that exit. `lease.retirement_statement(inventory)` checks that the original launch is absent and prepares the protected statement. The observer signs those exact bytes. `lease.retire(inventory, observer_signature)` verifies the signature under the enrolled observer key, durably records retirement and clears the active latch. Keep the inventory and signature in trusted custody. The one-use marker survives retirement.

The release witness replay can recheck the exact original claim, the
post-exit inventory and the observer signature alongside the signed
route. [Release witness replay](../padded-v2-serial-release-bound/README.md)

## Operator capture

The Linux x86-64 entry point holds the same lease and original relay
pidfd across all signing and inventory handoffs. Review and pin this
optional orchestration entry point separately before live use. It uses
the existing selected capture profile. Prepare a protected request JSON
with these three objects.

| Object | Fields |
| --- | --- |
| `enrollment` | `address`, `launch_id`, `port`, `relay_pid`, `relay_start_ticks`, `enclave_cid`, `expected_operator_spki`, `expected_observer_spki` |
| `files` | Paths for `client`, `policy`, `operator_key`, `observer_key`, `installation_signature`, `launch`, `before` and `running` |
| `sha256` | Independently selected digests for `launch`, `before` and `running` |

Relative file paths are relative to the request. Keep the detached
operator policy signature beside the policy. Start the runner with the
original held relay pidfd inherited on a separate descriptor. A trusted
Python launcher can pass that descriptor with `subprocess.Popen` and
`pass_fds`. Standard input is reserved for operator acknowledgments.
Pass a separate inherited `--prompt-input-fd` for protected client input.

```sh
python3.11 -B proof/padded-native-serial-launch-custody/operate.py \
  "$REQUEST" "$DURABLE_CONTROLLER_DIRECTORY" "$NEW_PRIVATE_OUTPUT" \
  --relay-pidfd "$INHERITED_RELAY_PIDFD" --stop-on-complete-response
```

1. The runner writes `launch-claim.json` and `readiness.json`. Obtain
   the independent observer's signature on those readiness statement
   bytes and place it at `readiness.sig`. A missing detached signature
   prompts for that file again before capture. An invalid signature,
   changed original input or lost relay custody ends the runner and
   preserves the latch.
2. The runner verifies readiness and invokes the one authorized capture.
   It uses `session/` and `serial-capture.json` for the original
   protected outputs. Coordinate relay and enclave shutdown after
   capture. The runner waits for exit on the original held relay pidfd.
3. After the exit handoff, supply the trusted post-exit
   `retirement-inventory.json`. The runner prepares `retirement.json`.
   Obtain the independent observer's signature as `retirement.sig`.
   Successful verification clears the original latch and exports
   `retirement-receipt.json`. If that export fails after retirement,
   use the identical durable receipt `retired-<launch-key>.json` in the
   controller directory.

Aborting after reservation leaves the existing active latch and one-use
marker in place. A failed capture can go through trusted retirement,
after which the runner reports the original failure. The operator and
observer supply the authorized release, actual inventories and
signatures. The runner issues no infrastructure commands. The
capture's protected observation times retain their original meaning.
A successful CLI exit records completion of the custody workflow.
The existing stopped review establishes the reached capture result,
including whether a complete response was recorded. Independent
qualification establishes its correspondence to the selected release.
The existing packager revalidates the handoff sources before exporting
the reviewed release witness.
[Stopped review](../padded-native-v2-serial-qualification/README.md)
· [Route witness packager](../padded-v2-route-witness-packager/README.md)

Cooperating controllers must use the same directory on local durable storage. Trusted deployment still needs an exclusive route, actual Nitro launch and inventory authority, an independent observer, and timing qualification. A crash before qualified retirement leaves the host fail-closed under this controller. Recovery and fresh-enclave provisioning remain operator responsibilities. The controller issues no Nitro management command.

The tests use temporary signed inputs, a harmless owned child and a substituted capture callback. They exercise cross-process lock contention, source substitution, readiness admission and retry, failure retention, original pidfd exit, observer-signed retirement, and refusal of the consumed launch. [Tests](test_custody.py)

```sh
python3.11 -B -m unittest discover -s proof/padded-native-serial-launch-custody
```
