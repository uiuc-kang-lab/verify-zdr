"""Verify the guest CPU observation against a rebuilt EIF and the pinned Nitro root."""
import argparse
import hashlib
import json
import re
import struct
import subprocess
import tempfile
from pathlib import Path

import cbor2
from cryptography import x509
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec, utils

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
ROOT_CERT = ROOT/"tee/nitro/aws-root.der"


def authenticated_report(image, capture, response, expected_image, original):
    image_digest = hashlib.sha256(image.read_bytes()).hexdigest()
    if image_digest != expected_image:
        raise ValueError("different diagnostic image")
    launch = capture["launch"]
    measured = json.loads(subprocess.check_output(["nitro-cli", "describe-eif", "--eif-path", image]))
    outer = cbor2.loads(response)
    protected, unprotected, payload, signature = cbor2.loads(outer["Attestation"]["document"])
    if protected != bytes.fromhex("a1013822") or unprotected != {} or len(signature) != 96:
        raise ValueError("unexpected COSE algorithm or envelope")
    doc = cbor2.loads(payload)
    leaf = x509.load_der_x509_certificate(doc["certificate"])
    root = ROOT_CERT.read_bytes()
    if hashlib.sha256(root).hexdigest() != "641a0321a3e244efe456463195d606317ed7cdcc3c1756e09893f3c68f79bb5b":
        raise ValueError("wrong Nitro root")
    def pem(der):
        return x509.load_der_x509_certificate(der).public_bytes(serialization.Encoding.PEM)
    with tempfile.TemporaryDirectory() as temporary:
        path = Path(temporary)
        (path/"root").write_bytes(pem(root))
        (path/"leaf").write_bytes(pem(doc["certificate"]))
        (path/"issuers").write_bytes(b"".join(pem(cert) for cert in doc["cabundle"] if cert != root))
        subprocess.run(["openssl", "verify", "-trusted", path/"root", "-untrusted", path/"issuers",
                        "-attime", str(doc["timestamp"]//1000), path/"leaf"], check=True, stdout=subprocess.PIPE)
    key = leaf.public_key()
    if not isinstance(key, ec.EllipticCurvePublicKey) or not isinstance(key.curve, ec.SECP384R1):
        raise ValueError("wrong leaf key type")
    r, s = struct.unpack(">48s48s", signature)
    key.verify(utils.encode_dss_signature(int.from_bytes(r, "big"), int.from_bytes(s, "big")),
               cbor2.dumps(["Signature1", protected, b"", payload]), ec.ECDSA(hashes.SHA384()))

    def module(identity):
        match = re.fullmatch(r"(i-[0-9a-f]+)-enc([0-9a-f]+)", identity)
        if not match:
            raise ValueError("invalid module identifier")
        return match[1], int(match[2], 16)
    if (launch["Flags"] != "NONE" or not measured["CheckCRC"] or measured["Measurements"] != launch["Measurements"]
        or module(doc["module_id"]) != module(launch["EnclaveID"])
        or module(doc["module_id"])[0] != module(original["EnclaveID"])[0]
        or launch["CPUIDs"] != original["CPUIDs"] or launch["NumberOfCPUs"] != 2
        or launch["Measurements"]["PCR1"] != original["Measurements"]["PCR1"]):
        raise ValueError("guest launch or shared bootstrap mismatch")
    nonce = bytes.fromhex(capture["nonce"])
    if len(nonce) != 32 or doc["nonce"] != nonce or doc["digest"] != "SHA384":
        raise ValueError("challenge or digest mismatch")
    for index in range(3):
        if doc["pcrs"][index].hex() != measured["Measurements"][f"PCR{index}"]:
            raise ValueError("signed guest measurement mismatch")

    return doc, image_digest


def verify(image, capture, response):
    original = json.loads((HERE.parent/"session/result.json").read_bytes())["running"][0]
    expected = "5a76e3da51f8a88a57a7100f32004902fedf8b6138dc6522abe633e7b4a37d9c"
    doc, image_digest = authenticated_report(image, capture, response, expected, original)
    rows = []
    for cpu, ecx, edx, ebx, xcr in struct.iter_unpack("<5I", doc["user_data"]):
        avx = (ecx >> 26) & 7 == 7 and bool(ebx & (1 << 5)) and xcr & 6 == 6
        sha = bool(edx & (1 << 26)) and ecx & 0x80200 == 0x80200 and bool(ebx & (1 << 29))
        if not avx or not sha:
            raise ValueError("guest does not meet the checked Noise backend predicates")
        rows.append(dict(cpu=cpu, cpuid_1_ecx=hex(ecx), cpuid_1_edx=hex(edx),
                         cpuid_7_ebx=hex(ebx), xcr0_low=hex(xcr), avx2=avx, sha=sha))
    if [row["cpu"] for row in rows] != [0, 1]:
        raise ValueError("missing guest vCPU")
    files = [HERE/name for name in ("probe.c", "build_image.py", "verify.py", "capture.py", "response.cbor", "capture.json")]
    files.extend([HERE.parent/"noise-cpu-features-evidence.json", HERE.parent/"session/result.json", ROOT_CERT])
    return {"diagnostic_eif_sha256": image_digest,
            "service_bootstrap_pcr1": original["Measurements"]["PCR1"], "guest_vcpus": rows,
            "timestamp_ms": doc["timestamp"], "signed_module_id": doc["module_id"],
            "inputs_sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("image", type=Path)
    image = cli.parse_args().image
    print(json.dumps(verify(image, json.loads((HERE/"capture.json").read_bytes()),
                            (HERE/"response.cbor").read_bytes()), indent=2))
