#!/usr/bin/env python3
"""Run the frozen production signature adapter on the public historical AWS fixture."""
import argparse
import hashlib
from pathlib import Path
import re
import struct
import subprocess
import tempfile

from cryptography import x509
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec, utils

from dispatch import CLIENT, HERE, ROOT, selected
from check_primitive_vectors import build_linked_runner

FIXTURE = ROOT / "tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin"


def historical_signatures():
    document = FIXTURE.read_bytes()
    if hashlib.sha256(document).hexdigest() != "c9f773ce17c720028abc33639bb4ba3e61077164bbfa410510e4b545d7d1ebfe":
        raise ValueError("wrong historical Nitro fixture")
    # Fixed, hash-authenticated offsets in this one published COSE_Sign1 fixture.
    # Extract the real leaf and all four DER chain entries directly.
    certs = [x509.load_der_x509_certificate(document[offset:offset+size])
             for offset, size in ((1583,533), (2119,707), (2829,792), (3624,644), (932,638))]
    if certs[0].public_bytes(serialization.Encoding.DER) != (ROOT / "tee/nitro/aws-root.der").read_bytes():
        raise ValueError("historical root differs from the client's AWS trust anchor")
    cases = []
    for i, cert in enumerate(certs):
        issuer = certs[max(0,i-1)]
        r, s = utils.decode_dss_signature(cert.signature)
        cases.append((issuer.public_key(), cert.tbs_certificate_bytes, r.to_bytes(48,"big") + s.to_bytes(48,"big")))
    protected, payload = document[2:6], document[10:4298]
    if (document[:2], document[6:10], document[4298:4300]) != (b"\x84\x44", b"\xa0\x59\x10\xc0", b"\x58\x60"):
        raise ValueError("wrong COSE_Sign1 fixture framing")
    structure = b"\x84\x6aSignature1\x44" + protected + b"\x40\x59\x10\xc0" + payload
    cases.append((certs[-1].public_key(), structure, document[4300:]))
    for key, message, raw in cases:
        if key.curve.name != "secp384r1" or len(raw) != 96:
            raise ValueError("wrong fixture curve or signature width")
        digest = hashlib.sha384(message).digest()
        signature = utils.encode_dss_signature(int.from_bytes(raw[:48],"big"), int.from_bytes(raw[48:],"big"))
        key.verify(signature, digest, ec.ECDSA(utils.Prehashed(hashes.SHA384())))
        point = key.public_bytes(serialization.Encoding.X962, serialization.PublicFormat.UncompressedPoint)
        yield point, digest, raw


def run(artifact, clang, lld, qemu):
    data, names, images = selected(artifact)
    # fixture.S repoints AT_PHDR and AT_PHNUM to the original 9 ELF headers in memory.
    if struct.unpack_from("<Q",data,32)[0] != 64 or struct.unpack_from("<HH",data,54) != (56,9):
        raise ValueError("wrong candidate program header geometry")
    if struct.unpack_from("<II6Q",data,64)[:4] != (6,4,64,0x200040):
        raise ValueError("wrong candidate PT_PHDR")
    layout = {}
    for name, key in (("verify_sig","nitro"),("libc_start","__libc_start_main")):
        pc, code = images[key]
        layout[name] = dict(symbol=names[key],pc=hex(pc),bytes=len(code),sha256=hashlib.sha256(code).hexdigest())
    with tempfile.TemporaryDirectory() as folder:
        runner = build_linked_runner(artifact,Path(folder),clang,lld,layout,(HERE/"fixture.S").read_text(),CLIENT)

        chain = [images[name][0] for name in (
            "nitro", "EC_GROUP_new_by_curve_name_ex", "EC_GROUP_new_curve_GFp", "EC_GFp_mont_method",
            "ossl_ec_key_new_method_int", "EC_KEY_set_group", "ECDSA_do_verify",
            "ossl_ecdsa_verify_sig", "ossl_ecdsa_simple_verify_sig")]
        trace = Path(folder) / "executed.log"
        def check(payload, wanted):
            args = [qemu]
            if wanted:
                # QEMU's second trace field is the guest PC, independent of host ASLR.
                args += ["-d", "exec,nochain", "-dfilter", ",".join(f"{pc:#x}+4" for pc in chain),
                         "-D", str(trace)]
            result = subprocess.run([*args,str(runner)], input=payload, capture_output=True, timeout=20)
            if result.returncode != int(wanted) or result.stdout or result.stderr:
                raise ValueError(f"signature fixture failed: exit {result.returncode}, stderr {result.stderr!r}")

            if wanted:
                visited = iter(int(pc, 16) for pc in
                               re.findall(r"\[[0-9a-f]+/([0-9a-f]+)/", trace.read_text()))
                if not all(pc in visited for pc in chain):
                    raise ValueError("missing linked constructor or ECDSA dispatch in executed fixture")
        cases = list(historical_signatures())
        for point, digest, raw in cases:
            check(point + digest + raw, True)
            check(point + bytes([digest[0]^1]) + digest[1:] + raw, False)
        point, digest, raw = cases[-1]
        check(point + digest + bytes([raw[0]^1]) + raw[1:], False)
        check(point + digest + bytes(48) + raw[48:], False)
        check(point + digest + raw[:48] + bytes(48), False)
        check(cases[0][0] + digest + raw, False)
        check(bytes(97) + digest + raw, False)
    return len(cases), len(cases)+5


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf",type=Path)
    p.add_argument("--clang",default="clang")
    p.add_argument("--lld",default="ld.lld")
    p.add_argument("--qemu",default="qemu-aarch64")
    args=p.parse_args()
    good, bad = run(args.elf,args.clang,args.lld,args.qemu)
    print(f"Frozen Nitro signature method accepted {good} authentic signatures and rejected {bad} altered inputs")
