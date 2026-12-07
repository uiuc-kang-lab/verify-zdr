"""Run the original client adapter on two AArch64 CPU profiles."""
from hashlib import sha256
import json
import random
import subprocess

from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from check_first_flight_client import HERE, ROOT, CLIENT
from client_open_vectors import build_linked_runner
from client_request_seal import MIN_RECORD, MAX_RECORD


def cases():
    rng = random.Random(0x5138c8)
    bounds = {255,256,257,1023,1024,1025,16383,16384,16385,16400,16401,MAX_RECORD-1,MAX_RECORD}
    for n in sorted(set(range(MIN_RECORD,193)) | bounds):
        key, plain = rng.randbytes(32), rng.randbytes(n)
        yield key, plain
        if n in (MIN_RECORD,17,63,64,65,16401,MAX_RECORD):
            yield bytes(32), bytes(n)
            yield bytes([255])*32, bytes([255])*n


def run(image, work, clang, lld, qemu):
    row = json.loads((ROOT/'experiments/static-sha256/client-writer-layout.json').read_bytes())['client_writer_seal']
    guest = build_linked_runner(image,work,clang,lld,{'client_seal':row},
                                 (HERE/'client_request_seal_fixture.S').read_text(),CLIENT)
    records = list(cases())
    request, expect = bytearray(), bytearray()
    for key, plain in records:
        request.extend(len(plain).to_bytes(8,'little') + key + plain)
        wire = ChaCha20Poly1305(key).encrypt(bytes(12),plain,b'')
        expect.extend(bytes([0x9a,0xc7]) + bytes(32) + len(wire).to_bytes(8,'little') + plain + wire)
    result = {}
    for cpu in ('max','cortex-a53'):
        observed = subprocess.run([qemu,'-cpu',cpu,guest],input=request,capture_output=True,check=True,timeout=90).stdout
        if observed != expect:
            offset = next((i for i,(a,b) in enumerate(zip(expect,observed)) if a!=b),min(len(expect),len(observed)))
            raise ValueError(f'{cpu} differs from independent RFC 8439 or memory/ABI checks at output offset {offset}')
        result[cpu] = {'cases':len(records),'output_sha256':sha256(observed).hexdigest(),
                       'lengths':sorted({len(p) for _,p in records}),'chacha_remainders':64,'poly_remainders':16}
    return result
