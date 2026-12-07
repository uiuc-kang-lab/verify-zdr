# Does the selected client accept a locally signed current challenge?

Both reference releases use the same trusted ARM64 client. In four executions the ordinary client connected over loopback, generated its own fresh challenge, received an offer signed only after that challenge arrived, and rejected it at its embedded AWS trust root. The peer observed EOF before the first Noise flight, stdout was empty, and the complete public prompt remained in the input pipe.

The test uses the ordinary executable, the packaged policy for each release and two QEMU CPU profiles, `cortex-a53` and `max`. Its fixture generates a local ES384 test authority and signer, a fresh responder key per attempt and a document covering the selected PCRs and challenge binding. The source verifier approves the exact same offer under the local authority at each whole UTC second from signing through observed EOF. Under the embedded AWS anchor it returns the certificate-path root error. A different challenge, the other release policy and a changed signature each fail under the local authority. A separate measurement check matches the returned evidence to the selected deployment and EIF. Wall-clock checks refer to the local host clock. These runs supply no estimate for an operator’s approval probability. [Release measurements](../measured-reference-offers/README.md)

The symbolic proof starts at the original native approval call with valid Rust descriptors and a fault-free execution. The embedded anchor is the 533-byte AWS certificate in the read-only image. For a bundle containing 1 to 16 certificates, a different first-certificate length or any first differing byte returns the original root error. Equality reaches the original certificate-profile parser. The count checks also cover empty and oversized bundles. The proof assumes a stable readable certificate, valid stack and separate result storage. Both Z3 and Bitwuzla check the transfer rules. The executable fixture took the unequal-length path in all four runs. [Native root guard](root_guard.py)

## Replay

Use the repository Cargo toolchain and the Triton, Z3 and Bitwuzla libraries pinned in the receipt. The test needs a loopback TCP socket. Supply the selected QEMU executable and client ELF.

```sh
source scripts/env.sh
python3 -B proof/native-reference-approval/check.py \
    --qemu "$QEMU_AARCH64" --client "$NITRO_CLIENT" --check
```

The optional `--run-dir` writes the public challenges, locally signed offers, observed time bounds, policies and QEMU traces to a new directory. Only the test fixture’s certificate validity interval is set to the host time in the disposable Cargo workspace. The selected client binary and its trust anchor are checked before execution. A successful session for an operator-approved release still needs authorized evidence for the actual measured enclave and the client’s current challenge. [Stable receipt](evidence.json)
