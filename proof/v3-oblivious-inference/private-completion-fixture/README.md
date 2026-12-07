# Caller-epoch private completion

This optional enrollment returns signed evidence after the addressed recipient has accepted its slots and exited successfully. The measured origin receives the caller’s 65-byte input over authenticated Noise. Its compiled acquisition requires the credential-qualified Unix datagram from the expected framed-client PID and effective UID, both successful process waits, and completion of the guest-local relay. Only then can the origin send the slots to its addressed recipient. The completion report binds the caller’s 32-byte challenge, its fresh 32-byte transaction epoch and the digest of the challenge and exact offer seen on the internal service connection. The measured framed client authenticates that offer against its service policy.

The report contains no input, output, status bit from the worker, or digest of those values. The 129-byte encrypted request body carries the two caller fields and the record. The encrypted response body has 16,419 bytes on both successful delivery and application-level failure. Success carries a status byte, service-transcript digest, document length, certificate and zero padding. Failure carries zeros. On the framed channel these become 154 and 16,445 bytes of ciphertext, followed by the existing 32-byte ciphertext acknowledgment. Attestation offers retain their ordinary bounded variable width. Receipt and request sizes describe traffic shape; they do not bound execution time.

The caller authenticates the origin before reading stdin. It verifies the fresh completion COSE signature, AWS root, pinned PCR measurement, report-data binding, canonical padding and status. By default it writes nothing. With `--export-public-evidence` it writes only the challenge, epoch, service digest and signed COSE document. A relying party may supply its own fresh challenge using `--challenge HEX`; the caller independently samples the transaction epoch. For independent offline association, the upstream signed offer and its challenge must match the digest signed by the origin. The offline verifier checks both guest policies separately and identifies the signed Nitro module for each launch. The service signs its offer, including its endpoint key and challenge. The origin signs the later completion. The service signature alone supplies no assertion about the private model result. Which private action the caller submitted is known to that caller through its own authenticated request and fresh action fields. The public certificate intentionally omits a commitment to the private record.

## Reproduce

Run `build_private_completion.sh NEW_BUILD_DIR` to stage the separate profile from the pinned source with the pinned Rust image. The build runs its semantic controls. Package according to the private-ingress recipe using the inline response-buffer client and the new origin. Compare the resulting binary and EIF digests with `release.json` and `guest-image.json`. Run `check_private_completion_order.py ORIGIN` to verify the native successful control path and the argument offsets carrying the challenge, epoch and service digest to the signer.

For a public-fixture hardware run on the development host, use the same service EIF and extra CPU pair as the historical private-ingress capture:

```sh
p=proof/v3-oblivious-inference
sudo python3 "$p/host_task_lifecycle.py" capture --count-user --birth-sweeps TRACE.json -- \
  python3 "$p/private_completion_hardware.py" collect SERVICE.eif ORIGIN.eif CALLER OUT \
    --extra-cpus 29,61 --fixture admitted
```

Repeat with `refused` and fresh paths. Store each trace alongside its run as `host-lifecycle.json`. The signed challenge connects the private caller’s action with the traced launcher's challenge. Each trace covers the launcher and its observed descendants, including the Docker CLI. Docker daemon/container tasks and Nitro guest retirement are outside that tree. No actual private inputs or session keys are needed for qualification, and the collector accepts only the two checked-in public fixture names.

Run `private_completion_hardware.py verify INGRESS_OFFER_VERIFIER SERVICE_OFFER_VERIFIER COMPLETION_VERIFIER` in the pinned proof environment, optionally with `--archive DIRECTORY`. The verifier rechecks the COSE chains, measurements, public transcript, distinct signed module lifetimes and caller fields. Negative controls substitute a PCR, caller challenge, epoch and upstream challenge. An archive identifies the successful credential-qualified dequeue through the enrolled code path. It does not identify its kernel queue entry, syscall timestamp or instruction count at an arbitrary stop.

For the optional fixed-byte host submission path, append `--fixed-relay` to the collection command. The host records the selected profile in `host.json`. [Host scope, successful socket-call counts and replay](../private-completion-host-scope.md)

## Hardware observations

The archived admitted and refused public submissions completed on two fresh pairs of non-debug Nitro enclaves. Each pinned caller accepted its signed completion. Both requests carried 154 ciphertext bytes and both responses carried 16,445. The recipient completion quotes carry different caller challenges and epochs. Each signs the offer transcript of its own upstream guest. The archived outer Noise flights and exported public receipt material are pinned in `wire-digests.json`.

Each launcher trace counted 48 task lifetimes with zero nonzero exits. The admitted launch tree retired 94,873,898,780 user instructions and the refused tree retired 94,871,896,237. These are whole-launch measurements, including setup and teardown. Neither total includes the independently spawned caller container or either guest’s instruction retirement. This single observed pair cannot determine a conditional count distribution.
