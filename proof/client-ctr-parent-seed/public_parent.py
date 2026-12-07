"""Independent full-state AES calculation, including forced low-word boundaries."""
from hashlib import sha256
import subprocess
from cryptography.hazmat.primitives.ciphers import Cipher,algorithms,modes
from check_primitive_vectors import build_linked_runner
from public_vectors import expected as child_expected,block,xor
from instance import DEFAULT
from execution import require
from blocks import CLASSES


def encode(n):return (n%(1<<128)).to_bytes(16,"big")


def calculate(key,case):
    addr=(0x64000000).to_bytes(8,"little")
    chunks=[(8).to_bytes(4,"big")+(48).to_bytes(4,"big")+addr,b"\x80"+bytes(15)]
    fixed=bytes(range(32))
    def compress(j):
        b=block(fixed,j.to_bytes(4,"big")+bytes(12))
        for chunk in chunks:b=block(fixed,xor(b,chunk))
        return b
    t=compress(0)+compress(1);b=compress(2);df=b""
    for _ in range(3):
        b=block(t,b);df+=b
    # Select a public previous V through AES decryption to realize a particular
    # low-word boundary after the first update. This constructs a known state.
    working_v=(0xabe3<<32)|(CLASSES[case]-1)
    d=Cipher(algorithms.AES(key),modes.ECB()).decryptor()
    third=d.update(xor(encode(working_v),df[32:]))+d.finalize()
    v=(int.from_bytes(third,"big")-3)%(1<<128)
    old=b"".join(block(key,encode(v+j)) for j in (1,2,3))
    working=xor(old,df)
    require(working[32:]==encode(working_v),"fixture IV selection")
    six=b"".join(block(working[:32],encode(working_v+j)) for j in range(1,7))
    issued=six[:48];successor=xor(six[48:],df)
    require(len({issued[i:i+16] for i in (0,16,32)})==3,"public seed support")
    return key+encode(v),issued+successor+child_expected(issued,DEFAULT)[:48]


def run(args,root,here,work,linked,client):
    names={"libc_start":"__libc_start_main","new_evp":"EVP_CIPHER_CTX_new","aes_ecb":"EVP_aes_256_ecb",
           "aes_ctr":"EVP_aes_256_ctr","evp_init":"EVP_CipherInit_ex","instantiate":"drbg_ctr_instantiate",
           "generate":"drbg_ctr_generate","get_seed":"ossl_drbg_get_seed","fork_id":"openssl_get_fork_id"}
    src=(root/"proof/client-p384/fixture.S").read_text().partition("run_case:\n")[0]+(here/"public.S").read_text()
    directory=work/"public";directory.mkdir()
    runner=build_linked_runner(args.elf,directory,args.clang,args.lld,{k:linked[v] for k,v in names.items()},src,client)
    result={}
    for cpu in ("cortex-a53","max"):
        rows=[]
        for case in CLASSES:
            arg,expected=calculate(bytes(range(32,64)),case)
            p=subprocess.run([args.qemu,"-cpu",cpu,runner],input=arg,capture_output=True,timeout=45)
            require((p.returncode,p.stdout,p.stderr)==(0,expected,b""),"original provider/child vector "+case)
            rows.append(dict(case=case,input_sha256=sha256(arg).hexdigest(),issued=expected[:48].hex(),
                             parent_successor=expected[48:96].hex(),initial_child=expected[96:].hex()))
        result[cpu]=rows
    return result
