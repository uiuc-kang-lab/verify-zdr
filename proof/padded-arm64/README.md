# Unsigned fixed-cap ARM64 application candidate

The staging script routes the existing Nitro client CLI's request function and the measured service's model-serving function through the padded session operations. Both builds use the padded configuration preimage in the authenticated offer. The client retains the AWS-root verification path, original prompt reader and private stdout release. The service retains its original artifact checks, NSM evidence provider, inference workspace, worker and enclave launch policy. The service entry point passes the actual producer into the checked request reader and receipt-confirming writer. [Client adapter](request.in) · [Service adapter](service.in)

The build uses the locked TEE workspace, the repository ARM64 musl client build and the same installed Rust toolchain to compile the service. In the qualified build environment, source `scripts/env.sh`, set `CLANG=clang-19` and run the following with an unused output directory.

```sh
python3 -B proof/padded-arm64/build.py /build/staged /opt/arm64-musl
python3 -B proof/padded-arm64/smoke.py /build/staged/target/aarch64-unknown-linux-musl/release/nitro-client
```

The smoke test runs the actual candidate client binary under QEMU on a loopback socket. It holds stdin open without providing a prompt and closes the peer's write side after reading the challenge. The expected observation is one 36-byte challenge frame, zero subsequent client bytes, zero stdout bytes and a failed client exit. This tests the startup refusal path. The production verifier still needs a fresh hardware-issued report to enter its successful application path. The functional fixture tests the joined traffic path with a local issuer. [Routed model replay](../padded-routed-replay/README.md) · [Client exchange proof](../padded-client-exchange/README.md)

The build and archive comparison record the full SHA-256 and byte size of each candidate and legacy executable. [Build identities](evidence.json) · [Legacy comparison](archive-comparison.json) · [QEMU observation](smoke.json)

These builds have new executable identities. The original ARM64 development archive remains the reference for the legacy profile. The unsigned padded candidate now has a reproducible ARM64 image, independently checked PCR0–PCR2 and a verifier for its padded offer domain. Release approval still requires the operator to select the image and client trust policy, authorize the signing and witness identities, and qualify a fresh session on the selected ARM64 Nitro host. [Image and measurements](../padded-arm64-eif/README.md) · [Padded verifier](../padded-packaged-offer/README.md) The scope here is the two named binary entry points. Additional callers of the compatibility library are outside this build claim.
