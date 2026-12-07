# CPU features observed inside Nitro

On December 2, 2026, a non-debug diagnostic enclave obtained one NSM-signed document containing CPU feature words from both guest vCPUs. The probe restricts its affinity to each eligible CPU in turn, checks the current CPU ID, and executes CPUID leaves 1 and 7. It executes XGETBV for XCR0 when XSAVE and OSXSAVE are present. The VSOCK peer supplies the fresh 32-byte nonce. The guest constructs the report data from its own measurements. [Probe](probe.c) · [Signed NSM response](response.cbor)

Both vCPUs reported leaf 1 ECX `fffa3203`, leaf 1 EDX `1f8bfbff`, leaf 7 EBX `f1bf27eb` and XCR0 low word `2e7`. Both therefore satisfy the measured service's ChaCha20, Poly1305, Dalek and SHA-256 accelerated-backend predicates. The signed module identifier names the same parent instance as the earlier padded service launch. The parent records assign physical CPU IDs 1 and 3 to both launches. The two EIFs have the same PCR1 and different customer ramdisks. Applying this observation to the separate service launch depends on stable guest feature exposure and OS vector-state enablement across those launches. [CPU checker](../noise_cpu_features.py) · [Dalek checker](../x25519_provider.py) · [Launch record](capture.json) · [Service launch](../session/result.json)

## Reproduce the evidence

The probe was built twice in the service build container identified in the build receipt. Each build produced the same static executable and the same diagnostic EIF. The image builder verifies the reference EIF digest, retains its bootstrap and replaces the customer ramdisk. Run the following from the repository root in that container, with a writable output directory. [Build container identity](../build-evidence.json) · [Image builder](build_image.py)

```sh
gcc -O2 -Wall -Werror -static -s -Wl,--build-id=none proof/padded-x86-nitro/cpu-witness/probe.c -o /out/probe
python3 -B proof/padded-x86-nitro/cpu-witness/build_image.py "$REFERENCE_EIF" /out/probe /out/probe.eif
```

Run the verifier with Python, cbor2, cryptography, OpenSSL and Nitro CLI. The replay pins the diagnostic EIF digest, recomputes its measurements with Nitro CLI, validates the certificate path to the repository's Nitro root at the signed time, and checks the COSE signature, nonce, signed PCRs, module ID and both feature rows. The parent process recorded CPU assignments. The signed document supplies the guest CPU numbers and feature words. [Verifier](verify.py) · [Replay receipt](evidence.json)

```sh
mkdir -p /tmp/nitro-cpu-replay-logs
NITRO_CLI_LOGS_PATH=/tmp/nitro-cpu-replay-logs python3 -B proof/padded-x86-nitro/cpu-witness/verify.py /out/probe.eif
```

A fresh hardware capture uses `capture.py IMAGE NEW_DIRECTORY` on a Nitro-enabled parent with two enclave vCPUs and 1024 MiB of available enclave memory. The collector terminates its own enclave after collecting the response. A fresh nonce, module ID and signature are expected. [Collector](capture.py)
