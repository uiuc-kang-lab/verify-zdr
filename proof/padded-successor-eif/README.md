# Measured unsigned ARM64 successor

Two image builds using the retained service and the original packed BF16 model produced the same 1,213,874,632 bytes. The EIF SHA-256 is `13ce6236b320537a09692b9f157e71deb950c7c1a4a663ebb34e88c13c7e197d`. Nitro CLI and the independent streaming EIF verifier agreed on PCR0, PCR1 and PCR2. The receipt records the CRC, bootstrap and customer files, measurements and complete archive inventory. [Evidence](evidence.json)

The assembler is the historical padded assembler, with the successor deployment manifest. The kernel is the same Linux 4.14.256 image. The init program and NSM module come from the installed ARM64 package `aws-nitro-enclaves-cli-devel-1.5.3-0.amzn2023.aarch64`. Their identities and the trimmed kernel command line are pinned by the receipt. Rechecking the embedded files against the historical service or historical bootstrap fails. The release operator selects the approved service, measurements and trusted client independently. [Deployment manifest](deployment.json) · [Service identity](../padded-cancellation-successor/README.md)

To reproduce, supply the 1,192,099,840-byte BF16 file produced by the repository's Qwen preparation and embedding scripts. Its digest is checked before assembly. From the repository root with Python 3.11 and Nitro CLI available, use fresh output paths.

```sh
mkdir -p target/padded-cancellation-successor
python3 proof/padded-cancellation-successor/restore.py target/padded-cancellation-successor/nitro-service
python3.11 proof/padded-successor-eif/build.py .tools/qwen3/weights.bf16 target/padded-successor-image/service.eif > /tmp/successor-image.json
cmp /tmp/successor-image.json proof/padded-successor-eif/evidence.json
```

The builder accepts an alternative boot directory with `--boot` and an already restored service with `--service`. It checks all recorded measurements and identities before publishing the rebuilt image.

## Hardware boot result

On December 1, 2026, Nitro allocated two CPUs and 6,144 MiB to the measured image in normal mode. The enclave exited before its service accepted a connection on port 5000. A separate debug launch of the same image reported a missing `/dev` mount destination and a PID 1 panic. The measured customer archive includes no `rootfs/dev` directory.

A diagnostic variant added empty `dev`, `proc`, `sys`, `run` and `tmp` directories under `rootfs`. The init then reported that its child exited with an error. A separate diagnostic image on that same kernel ran the ARM64 Linux `close_range(3, UINT_MAX, 0)` syscall and printed `Function not implemented (os error 38)`. The service requires this syscall to succeed during hardening, before it opens the request listener. A development image for this service needs both the mount points and a kernel that supports the syscall. The diagnostic console and syscall probes used debug mode. No run returned an attestation offer or processed a request. [Service hardening](../../tee/nitro/src/bin/service.rs) · [Hardware observations](boot-observations.json)
