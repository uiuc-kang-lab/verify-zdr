"""Compare the original nonempty client method on a real ARM64 runner with RFC 8439."""
from pathlib import Path
import json
import random
import subprocess

from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from client_open_vectors import build_linked_runner

HERE=Path(__file__).resolve().parent


def cases():
    rng=random.Random(0x5137d0)
    for n in sorted({10,15,16,17,63,64,65,127,128,129,1023,1024,1025,61449,61450,*range(128,192)}):
        key=rng.randbytes(32)
        plain=rng.randbytes(n)
        wire=ChaCha20Poly1305(key).encrypt(bytes(12),plain,b'')
        yield 'accept',key,wire,plain
        for mode in ('tag','ciphertext','key','nonce','associated_data'):
            changed=bytearray(wire)
            used=key
            if mode=='key':used=bytes([key[0]^1])+key[1:]
            elif mode=='nonce':changed=ChaCha20Poly1305(key).encrypt(bytes([1])+bytes(11),plain,b'')
            elif mode=='associated_data':changed=ChaCha20Poly1305(key).encrypt(bytes(12),plain,b'wrong')
            else:changed[(rng.randrange(16)+n) if mode=='tag' else rng.randrange(n)] ^= 1
            yield mode,used,bytes(changed),bytes(changed[:-16])


def run(image,work,clang,lld,qemu,expected):
    entry=json.loads((HERE/'client-second-layout.json').read_bytes())['client_open']
    guest=build_linked_runner(image,work,clang,lld,{'client_open':entry},(HERE/'client_response_open_fixture.S').read_text(),expected)
    samples=list(cases())
    data=b''.join(len(wire).to_bytes(8,'little')+key+wire for _,key,wire,_ in samples)
    records={}
    for cpu in ('max','cortex-a53'):
        out=subprocess.run([qemu,'-cpu',cpu,guest],input=data,capture_output=True,check=True,timeout=90).stdout
        off=0
        counts={}
        for kind,_,_,want in samples:
            meta=out[off:off+43]
            off+=43
            ok=(kind=='accept')
            if (meta[:35]!=bytes([ok,0x9a,0xc7])+bytes(32) or (ok and int.from_bytes(meta[35:],'little')!=len(want))
                    or out[off:off+len(want)]!=want):
                raise ValueError(f'wrong {cpu} native {kind} result for {len(want)}-byte body')
            off+=len(want)
            counts[kind]=counts.get(kind,0)+1
        if off!=len(out):
            raise ValueError('unexpected native output')
        records[cpu]=counts
    return records
