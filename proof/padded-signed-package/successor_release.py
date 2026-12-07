"""Endorse or verify the four retained padded Linux 6.6.79 deployment artifacts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import successor_inputs

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tee/release"))
import gate
from qualify_offer import read_bounded
from qualify_witnessed_session import public_der

SCOPE = "fv-zdr/padded-v2-successor-artifact-selection/v1"


def profile_inputs(profile):
    if profile == "arm64":
        return SCOPE, successor_inputs
    if profile == "x86_64":
        import x86_inputs
        return "fv-zdr/padded-v2-x86-service-artifact-selection/v1", x86_inputs
    raise ValueError("unknown service profile")


def statement(artifacts, signer, profile="arm64"):
    scope, inputs = profile_inputs(profile)
    return {"scope": scope, "release_signer_spki_der_sha256": signer, "artifacts": artifacts,
            "reference_sha256": inputs.REFERENCES}


def publish_new(path, data):
    """Expose only a complete file and preserve any preexisting destination."""
    with tempfile.NamedTemporaryFile(dir=path.parent) as staged:
        staged.write(data)
        staged.flush()
        os.link(staged.name, path)
        return os.fstat(staged.fileno())


def approve(eif, client, relay, policy, signing_key, receipt_path, signature_path, profile="arm64"):
    _, inputs = profile_inputs(profile)
    artifacts = inputs.inspect(eif, client, relay, policy)
    der = public_der(Path(signing_key), private=True)
    signer = hashlib.sha256(der).hexdigest()
    selected = statement(artifacts, signer, profile)
    raw = gate.canonical(selected)
    signature = subprocess.run(["openssl", "dgst", "-sha256", "-sign", signing_key],
                               input=raw, check=True, capture_output=True).stdout
    # A key path can be replaced during inspection. Verify the signature against
    # the public identity actually included in the statement before publishing.
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        pem = subprocess.run(["openssl", "pkey", "-pubin", "-inform", "DER", "-pubout"],
                             input=der, check=True, capture_output=True).stdout
        verify_bytes(folder, raw, signature, pem)
    sig = Path(signature_path)
    installed = publish_new(sig, signature)
    try:
        publish_new(Path(receipt_path), raw)
    except BaseException:
        if sig.exists() and os.path.samestat(installed, sig.lstat()):
            sig.unlink()
        raise
    return {**selected, "signed_release_sha256": hashlib.sha256(raw).hexdigest()}


def verify_bytes(folder, raw, signature, pem):
    key = folder / "key.pem"
    key.write_bytes(pem)
    receipt = folder / "selection"
    receipt.write_bytes(raw)
    (folder / "selection.sig").write_bytes(signature)
    gate.verify_signature(receipt, key)
    return hashlib.sha256(public_der(key)).hexdigest()


def verify(eif, client, relay, policy, verification_key, expected_signer_spki, expected_receipt_sha256,
           receipt_path, signature_path, profile="arm64"):
    raw = read_bounded(Path(receipt_path), 256 * 1024)
    digest = hashlib.sha256(raw).hexdigest()
    if digest != expected_receipt_sha256:
        raise ValueError("successor selection differs from the independently retained receipt digest")
    with tempfile.TemporaryDirectory() as tmp:
        signer = verify_bytes(Path(tmp), raw, read_bounded(Path(signature_path), 8192),
                              read_bounded(Path(verification_key), 65536))
    if signer != expected_signer_spki:
        raise ValueError("successor release signer differs from the independent SPKI pin")
    _, inputs = profile_inputs(profile)
    selected = statement(inputs.inspect(eif, client, relay, policy), signer, profile)
    if gate.canonical(selected) != raw:
        raise ValueError("signed selection differs from the verified successor artifacts or profile")
    return {**selected, "signed_release_sha256": digest}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    for action in ("approve", "verify"):
        cmd = sub.add_parser(action)
        cmd.add_argument("--service-arch", choices=("arm64", "x86_64"), default="arm64")
        for name in ("eif", "client", "relay", "policy", "receipt", "signature"):
            cmd.add_argument("--" + name, required=True, type=Path)
        if action == "approve":
            cmd.add_argument("--signing-key", required=True, type=Path)
        else:
            cmd.add_argument("--verification-key", required=True, type=Path)
            cmd.add_argument("--expected-signer-spki", required=True)
            cmd.add_argument("--expected-receipt-sha256", required=True)
    args = parser.parse_args()
    assets = (args.eif, args.client, args.relay, args.policy)
    try:
        if args.action == "approve":
            result = approve(*assets, args.signing_key, args.receipt, args.signature, args.service_arch)
        else:
            result = verify(*assets, args.verification_key, args.expected_signer_spki, args.expected_receipt_sha256,
                            args.receipt, args.signature, args.service_arch)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, str(error) + "\n")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
