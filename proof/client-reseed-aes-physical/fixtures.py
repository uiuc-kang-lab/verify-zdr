"""Public FIPS-197 and SP 800-38A AES-256 known-answer vectors."""
import hashlib
import struct
import subprocess
from functools import reduce
from operator import xor
from check_primitive_vectors import build_linked_runner
from execution import require
from fips import schedule,double

CASES = (
    ("FIPS 197 AES-256",bytes(range(32)),bytes.fromhex("00112233445566778899aabbccddeeff"),
     bytes.fromhex("8ea2b7ca516745bfeafc49904b496089")),
    ("SP 800-38A F.1.5",bytes.fromhex("603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4"),
     bytes.fromhex("6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e5130c81c46a35ce411e5fbc1191a0a52ef"),
     bytes.fromhex("f3eed1bdb5d2a03c064b5a7e3db181f8591ccb10d410ed26dc5ba74a31362870b6ed21b99ca6f4f9f153e7b1beafed1d")),
)


def multiply(a,b):
    out=0
    for _ in range(8):
        if b&1:out ^= a
        a=double(a);b>>=1
    return out


class Numeric:
    literal=staticmethod(int)
    add=staticmethod(lambda *items: reduce(xor,items,0))

    @staticmethod
    def sub(x):
        y=next((j for j in range(1,256) if multiply(x,j)==1),0)
        return y ^ reduce(xor,(((y<<i)|(y>>(8-i)))&255 for i in range(1,5)),0x63)


def run(args,work,here,linked,client):
    where=work/"kat";where.mkdir()
    def entry(name):
        item=linked[name]
        return dict(symbol=name,aliases=[],**item)
    runner=build_linked_runner(args.elf,where,args.clang,args.lld,
        {"expand":entry("aes_v8_set_encrypt_key"),"ecb":entry("aes_v8_ecb_encrypt")},(here/"kat.S").read_text(),client)
    result={}
    for cpu in ("cortex-a53","max"):
        rows=[]
        for name,key,msg,expected in CASES:
            roundkeys=bytes(schedule(Numeric(),list(key)))+struct.pack("<I",14)
            for alias in (False,True):
                wire=key+msg.ljust(48,b"\x00")+bytes([len(msg),int(alias)])
                p=subprocess.run([args.qemu,"-cpu",cpu,runner],input=wire,capture_output=True,timeout=30)
                require((p.returncode,p.stdout,p.stderr)==(0,roundkeys+expected,b""),"failed published AES vector "+name)
                rows.append(dict(vector=name,in_place=alias,round_keys_and_count=hashlib.sha256(roundkeys).hexdigest(),
                                 ciphertext=expected.hex()))
        result[cpu]=rows
    return result
