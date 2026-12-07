"""Read-only observation of the pinned historical AWS certificate chain on two ARM CPUs."""
import argparse
from dataclasses import dataclass
import hashlib
import importlib.util
import json
from pathlib import Path
import socket
import struct
import subprocess
import sys
import tempfile
import time

from cryptography import x509
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec, utils

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PATH_VERIFY, VERIFY_LINK = 0x389894, 0x389618
HASH, SIGNATURE = 0x38F7FC, 0x38F3EC
HASH_RETURN, SIGNATURE_RETURN = 0x38978C, 0x389818
CA_RETURN, LEAF_RETURN = 0x389D1C, 0x389DBC
EMBEDDED_ROOT = 0x22DF13
CPUS = ("cortex-a53", "max")
# OpenSSL probes a CPU feature by executing one instruction under its own
# SIGILL handler during startup. Deliver the original guest signal unchanged.
PROBES = {0x41F000, *range(0x41F010, 0x41F068, 8), 0x41F144, 0x41F148}
SLICES = (("root", 1583, 533), ("ca1", 2119, 707), ("ca2", 2829, 792),
          ("ca3", 3624, 644), ("leaf", 932, 638))
ARCHIVE = ROOT / "proof/client-cose-signature"


def load_archive():
    spec = importlib.util.spec_from_file_location("certificate_link_aws_archive", ARCHIVE / "replay.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


@dataclass(frozen=True)
class Certificate:
    name: str
    offset: int
    der: bytes
    point: bytes
    tbs: bytes
    raw_signature: bytes

    def within(self, data):
        offset = self.der.find(data)
        check(offset >= 0 and self.der.find(data, offset + 1) == -1, "ambiguous public DER slice")
        return self.offset + offset


def certificates(document, root):
    result = []
    for name, offset, size in SLICES:
        der = document[offset:offset + size]
        cert = x509.load_der_x509_certificate(der)
        key = cert.public_key()
        check(isinstance(key, ec.EllipticCurvePublicKey) and isinstance(key.curve, ec.SECP384R1)
              and isinstance(cert.signature_hash_algorithm, hashes.SHA384), "unexpected certificate algorithm")
        point = key.public_bytes(serialization.Encoding.X962, serialization.PublicFormat.UncompressedPoint)
        r, s = utils.decode_dss_signature(cert.signature)
        raw = r.to_bytes(48, "big") + s.to_bytes(48, "big")
        result.append(Certificate(name, offset, der, point, cert.tbs_certificate_bytes, raw))
    check(result[0].der == root, "the first archived certificate differs from the embedded root")
    return result


def equal_public(guest, pointer, length, expected, what):
    check(pointer and length == len(expected), what + " width")
    for i in range(0, length, 512):
        chunk = expected[i:i + 512]
        check(guest.memory(pointer + i, len(chunk)) == chunk, what + " bytes")


def observe_cpu(guest, document, chain, signing_input):
    # Keep all public API entry breakpoints live until exit. An extra signature
    # check (including one on the root) would interrupt the expected sequence.
    static = (PATH_VERIFY, VERIFY_LINK, HASH, SIGNATURE, HASH_RETURN, SIGNATURE_RETURN, CA_RETURN, LEAF_RETURN)
    for pc in static:
        guest.breakpoint(pc, True)

    previous = None

    def at(pc):
        nonlocal previous
        if previous is not None:
            guest.next_pc(previous)
        reply = guest.command("c")
        forwarded = set()
        while reply.startswith("T04"):
            probe = guest.registers()[32]
            check(probe in PROBES and probe not in forwarded, f"unexpected SIGILL at {probe:#x}")
            forwarded.add(probe)
            reply = guest.command("C04")
        check(reply.startswith("T05"), f"unexpected stop before {pc:#x}: {reply}")
        registers = guest.registers()
        check(registers[32] == pc, f"expected {pc:#x}, reached {registers[32]:#x}")
        previous = pc
        return registers

    path = at(PATH_VERIFY)
    check(path[1] == EMBEDDED_ROOT and path[6] == 1680004560, "different root or historical instant")
    equal_public(guest, path[1], path[2], chain[0].der, "compiled trust anchor")
    document_at = path[3] - chain[-1].offset
    equal_public(guest, path[3], path[4], chain[-1].der, "separate leaf DER")
    capacity, bundle, count = struct.unpack("<3Q", guest.memory(path[5], 24))
    check(capacity == count == 4, "different archived bundle")
    for i, cert in enumerate(chain[:-1]):
        address, length = struct.unpack("<2Q", guest.memory(bundle + 16 * i, 16))
        check(address == document_at + cert.offset, "bundle member is not the archived borrow")
        equal_public(guest, address, length, cert.der, cert.name + " bundle DER")
    guest.breakpoint(path[30], True)

    rows = []
    for parent, child in zip(chain[:-1], chain[1:], strict=True):
        link = at(VERIFY_LINK)
        final = child is chain[-1]
        expected_return = LEAF_RETURN if final else CA_RETURN
        check(link[30] == expected_return and link[1] == document_at + parent.offset
              and link[4] == document_at + child.offset, "unexpected parent, next child, or path return")
        equal_public(guest, link[1], link[2], parent.der, "promoted parent DER")
        equal_public(guest, link[4], link[5], child.der, "child DER")
        hashed = at(HASH)
        check(hashed[30] == HASH_RETURN and hashed[1] == document_at + child.within(child.tbs),
              "child TBS is not borrowed from the current child")
        equal_public(guest, hashed[1], hashed[2], child.tbs, "hashed child TBS")
        digest = hashlib.sha384(child.tbs).digest()
        at(HASH_RETURN)
        equal_public(guest, hashed[8], 49, b"\x01" + digest, "native hash result")
        signature = at(SIGNATURE)
        check(signature[30] == SIGNATURE_RETURN and signature[1] == document_at + parent.within(parent.point)
              and signature[4] == link[6] + 0x190, "wrong parent key borrow or child signature buffer")
        equal_public(guest, signature[1], signature[2], parent.point, "parent public key")
        equal_public(guest, signature[3], 48, digest, "digest passed to verifier")
        equal_public(guest, signature[4], signature[5], child.raw_signature, "DER signature as 48-byte r and s")
        check(at(SIGNATURE_RETURN)[0] == 1 and at(expected_return)[0] == 1, "unsuccessful certificate signature or link")
        rows.append({"parent": parent.name, "child": child.name,
                     "parent_der_sha256": sha(parent.der), "child_der_sha256": sha(child.der),
                     "parent_key_sha256": sha(parent.point), "tbs_bytes": len(child.tbs),
                     "child_tbs_sha256": sha(child.tbs), "digest_sha384": digest.hex(),
                     "raw_signature_sha256": sha(child.raw_signature), "verifier_return": 1,
                     "link_return": 1, "path_return_pc": hex(expected_return)})

    at(path[30])
    pointer, width = struct.unpack("<2Q", guest.memory(path[8], 16))
    leaf = chain[-1]
    check(pointer == document_at + leaf.within(leaf.point), "path did not return a borrow of this leaf point")
    equal_public(guest, pointer, width, leaf.point, "returned leaf key")
    cose_hash = at(HASH)
    equal_public(guest, cose_hash[1], cose_hash[2], signing_input, "COSE signing input")
    cose = at(SIGNATURE)
    check(cose[1] == pointer and cose[2] == width and cose[4] == document_at + 4300,
          "COSE did not receive the returned key and original signature")
    digest = hashlib.sha384(signing_input).digest()
    equal_public(guest, cose[1], cose[2], leaf.point, "COSE leaf key")
    equal_public(guest, cose[3], 48, digest, "COSE digest")
    equal_public(guest, cose[4], cose[5], document[4300:], "COSE signature")
    guest.breakpoint(cose[30], True)
    check(at(cose[30])[0] == 1, "archived COSE signature rejected")
    guest.next_pc(cose[30])
    check(guest.command("c") == "W00", "archive did not exit successfully, or made a surplus verification call")
    return {"links": rows, "root_self_signature_calls": 0, "returned_leaf_point_sha256": sha(leaf.point),
            "cose": {"verifier_return": 1, "digest_sha384": digest.hex(), "signature_sha256": sha(document[4300:])}}


def with_guest(Guest, runner, cpu, work, qemu, document, chain, signed, emitted):
    endpoint = work / (cpu + ".sock")
    check(not endpoint.exists(), "unexpected debugger socket")
    with subprocess.Popen([qemu, "-cpu", cpu, "-U", "OPENSSL_armcap", "-g", str(endpoint), str(runner)],
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as process:
        try:
            deadline = time.monotonic() + 15
            while not endpoint.exists():
                if process.poll() is not None or time.monotonic() >= deadline:
                    raise ValueError("QEMU could not create the private Unix debugger socket")
                time.sleep(0.02)
            with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as sock:
                sock.settimeout(20)
                sock.connect(str(endpoint))
                with sock.makefile("rwb") as stream:
                    results = observe_cpu(Guest(stream), document, chain, signed)
            stdout, stderr = process.communicate(timeout=15)
            check(process.returncode == 0 and not stderr and sha(stdout) == emitted, "debugger run changed archive output")
            return results
        finally:
            if process.poll() is None:
                process.kill()


def observe(client: Path, work: Path, clang, lld, qemu) -> dict:
    """Build the pinned archive runner in an empty directory and observe its public link calls."""
    archive = load_archive()
    work = Path(work).resolve()
    work.mkdir(exist_ok=True)
    check(not any(work.iterdir()), "certificate observer requires a fresh scratch directory")
    receipt = archive.native(Path(client).resolve(), work, clang, lld, qemu)
    sys.path.insert(0, str(ROOT / "proof/nsm-issuer"))
    from wire_vectors import Guest

    document = archive.old.FIXTURE.read_bytes()
    chain = certificates(document, (ROOT / "tee/nitro/aws-root.der").read_bytes())
    signed = archive.old.signing_inputs()["cose"]
    cpus = {cpu: with_guest(Guest, work / "runner", cpu, work, qemu, document, chain, signed,
                            receipt["complete_public_output_sha256"][cpu]) for cpu in CPUS}
    check(cpus[CPUS[0]] == cpus[CPUS[1]], "public path outcomes disagree between CPU models")
    return {"schema": 1, "document_sha256": sha(document), "root_sha256": sha(chain[0].der),
            "client_sha256": archive.old.proof.CLIENT, "historical_unix_seconds": receipt["path_verification_unix_seconds"],
            "archive_output_sha256": receipt["complete_public_output_sha256"], "cpus": cpus}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    for tool in ("clang", "lld", "qemu"):
        parser.add_argument("--" + tool, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="cert-links-") as tmp:
        print(json.dumps(observe(args.client, Path(tmp), args.clang, args.lld, args.qemu), indent=2, sort_keys=True))
