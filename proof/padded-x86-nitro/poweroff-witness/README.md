# ACPI boot observations on the x86 Nitro parent

Two non-debug diagnostic launches used the same parent, CPU assignments and bootstrap PCR1 as the service launch that remained listed after its client returned. The diagnostic replaces the customer ramdisk. Each guest sampled its own boot log, filesystem and credentials, then asked the Nitro Security Module to sign the observations and a fresh 32-byte challenge. The probe accepts only the challenge over VSOCK. The signed module IDs identify two distinct launches. [Guest probe](probe.c) · [Verified observations](evidence.json) · [Service launch](../shutdown-session/result.json)

Each guest reported one Linux boot banner, one message that ACPI could not find a valid root system description pointer, one message that the interpreter was disabled, and no ACPI sleep-state support banner. The captured log contained 17,144 bytes in a 2 MiB ring. The ACPI tables directory returned ENOENT on sysfs. PID 1 was the probe’s parent and the probe had effective CAP_SYS_BOOT. These credentials belong to the diagnostic process. [First signed response](boot-a.cbor) · [Second signed response](boot-b.cbor)

The measured kernel’s disabled-interpreter path prints that message and returns ENODEV before calling ACPI bus initialization. The only direct call to sleep initialization is in that bus initialization, and all three direct ACPI calls to register system-off handlers occur in sleep initialization. This excludes those registrations through the checked disabled path. Applying the diagnostic evidence to the separate service launch requires the firmware and kernel to initialize ACPI the same way. Inferring the eventual halt branch also requires the initial PID namespace, permission, and preservation of the initially empty handler state across other runtime code. [Linked kernel paths and controls](../kernel-acpi-power-evidence.json) · [Poweroff dispatch](../kernel-poweroff-evidence.json)

## Replay

Build in the image identified by the service build receipt. The following ran twice with byte-identical results. Supply the reference x86 EIF used by the original CPU diagnostic image builder. [Build identity](../build-evidence.json) · [Image builder](../cpu-witness/build_image.py)

```sh
gcc -O2 -Wall -Wextra -Werror -static -s -Wl,--build-id=none \
  proof/padded-x86-nitro/poweroff-witness/probe.c -o /out/probe
python3 -B proof/padded-x86-nitro/cpu-witness/build_image.py "$REFERENCE_EIF" /out/probe /out/probe.eif
```

Run the following on a machine with Nitro CLI, OpenSSL, Python, cbor2 and cryptography. It checks the rebuilt diagnostic image identity, the certificate chain at the signed time, the COSE signature, each nonce, guest measurements and launch identifier, and decodes the signed fields. To acquire a new independent response, use the CPU diagnostic collector with the rebuilt poweroff image, two enclave vCPUs, 1024 MiB of enclave memory and a new output directory. [Verifier](check.py) · [Collector](../cpu-witness/capture.py)

```sh
python3 -B proof/padded-x86-nitro/poweroff-witness/check.py /out/probe.eif
```
