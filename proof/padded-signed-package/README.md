# Checking a supplied signed padded package

Use Python 3.11 or later. For a release in the signed packager’s format, obtain the release public key and independently approved signer, receipt and policy digests through the operator’s release channel. The offline checker verifies the signature, hashes the supplied client and package, then reads the actual EIF to recompute its PCRs and compare the command, environment, bootstrap components and application inputs with the padded reference. It reports the identity of the complete supplied EIF. [Padded package validator](validate_padded_package.py) · [EIF measurement and payload checks](../../tee/release/eif_measurements.py)

```bash
python3 -B proof/padded-signed-package/validate_padded_package.py \
  --directory "$release_directory" --verification-key "$release_public_key" \
  --trusted-client "$trusted_client" \
  --expected-release-signer-spki-sha256 "$approved_signer_digest" \
  --expected-signed-release-sha256 "$approved_receipt_digest" \
  --expected-policy-sha256 "$approved_policy_digest"
```

The signed receipt authenticates the packaged files even when the EIF format has no internal signature section. The report records the section’s presence separately. The signed packager checks its supported Nitro CLI measurement labels. The archived development description uses a different label and supplies a reference for the measured components. Operator approval, a witnessed live challenge and release-specific security bounds still require their own evidence. [Public offer and capture checker](../../tee/release/padded_qualification.py)

## Selecting the reproduced Linux 6.6.79 successor

The successor selection covers the exact EIF, native ARM64 client, native relay and canonical client policy. Its own signed statement binds these file identities, the checked deployment manifest, PCR0–PCR2, boot and application files, and the pinned reference receipts. The inspector streams the actual EIF and recomputes its CRC and measurements. This path can select the measured unsigned EIF. The operator signature endorses the deployment artifact set. The legacy build-log gate and historical binary-specific proofs retain their existing scope. [Successor inspector](successor_inputs.py) · [Release selection](successor_release.py) · [Measured image](../padded-successor-nitro/README.md)

For an authorized operator selecting this exact set, use new output paths in existing directories and an OpenSSL signing key supporting SHA-256 signatures. The matching public key and expected signer fingerprint must reach the verifier through an independent release channel. The receipt pin is the SHA-256 of the complete signed message, including its final newline.

```bash
assets=(--eif "$EIF" --client "$CLIENT" --relay "$RELAY" --policy "$POLICY")
outputs=(--receipt "$RECEIPT" --signature "$SIGNATURE")
python3.11 -B proof/padded-signed-package/successor_release.py approve "${assets[@]}" "${outputs[@]}" \
  --signing-key "$OPERATOR_SIGNING_KEY"
python3.11 -B proof/padded-signed-package/successor_release.py verify "${assets[@]}" "${outputs[@]}" \
  --verification-key "$OPERATOR_PUBLIC_KEY" --expected-signer-spki "$APPROVED_SIGNER_SPKI_SHA256" \
  --expected-receipt-sha256 "$APPROVED_RECEIPT_SHA256"
```

Verification rechecks the supplied artifacts and requires the signed bytes to equal the canonical statement reconstructed from those checks. A development test exercised the actual four artifacts using an ephemeral fixture key. The repository contains no resulting operator endorsement. [Signature and substitution tests](test_successor_release.py)

The independent observer can collect and sign a fresh client session for this selection. A same-parent development run on a non-debug enclave exercised the actual retained client, native relay, reference answer, and separate observer capture and replay commands. Both disposable fixture keys and their signed test outputs were removed. The organization selecting a production release and its independent observer supply their own authorizations and evidence. [Capture and replay commands](TRUSTED-HOST.md)

## Selecting the witnessed x86 service

Pass `--service-arch x86_64` to both release commands above. Supply the x86 EIF, the ARM64 client used in its witnessed exchange, the x86 relay and that session’s canonical policy. The verifier reads the EIF, recomputes its checksum, PCRs, payload manifest and whole-file digest, and checks the client, relay and policy against the pinned build and hardware-session evidence. The signed statement identifies this service profile and its proof references. [x86 inspector](x86_inputs.py) · [Hardware session](../padded-x86-nitro/session-evidence.json)

A local replay signed and verified the four retained x86-profile artifacts with a disposable fixture key. Verification rejected the ARM service profile, a substituted relay and a substituted policy. Operator endorsement requires the operator’s own signature and independent verification pins. The session-witness commands accept the same service architecture selection. An archival review checks the original x86 parent capture. A fresh collection runs the retained ARM64 client on a trusted Linux ARM64 observer connected to the selected x86 relay endpoint. [Profile and signature tests](test_successor_release.py)
