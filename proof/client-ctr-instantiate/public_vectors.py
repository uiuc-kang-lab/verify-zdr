"""Reproduce the complete returned initial state, first output and first successor."""
from hashlib import sha256
from subprocess import run as process
from cryptography.hazmat.primitives.ciphers import Cipher,algorithms,modes
from check_primitive_vectors import build_linked_runner
from execution import require
from instance import DEFAULT


def block(key,msg):
    enc=Cipher(algorithms.AES(key),modes.ECB()).encryptor()
    return enc.update(msg)+enc.finalize()


def xor(a,b):
    require(len(a)==len(b),"public reference width")
    return bytes(x^y for x,y in zip(a,b))


def expected(seed,pers):
    data=(len(seed)+len(pers)).to_bytes(4,"big")+(48).to_bytes(4,"big")+seed+pers+b"\x80"
    data+=bytes(-len(data)%16)
    def compress(lane):
        v=block(bytes(range(32)),lane.to_bytes(4,"big")+bytes(12))
        for i in range(0,len(data),16):v=block(bytes(range(32)),xor(v,data[i:i+16]))
        return v
    key=compress(0)+compress(1)
    v=compress(2);expanded=b""
    for _ in range(3):
        v=block(key,v);expanded+=v
    def blocks(k,start,n):
        return b"".join(block(k,((start+i+1)%(1<<128)).to_bytes(16,"big")) for i in range(n))
    state=xor(expanded,blocks(bytes(32),0,3))
    return state+blocks(state[:32],int.from_bytes(state[32:],"big"),6)


def check(args,root,here,work,linked,client):
    names={"libc_start":"__libc_start_main","new_evp":"EVP_CIPHER_CTX_new","aes_ecb":"EVP_aes_256_ecb",
           "aes_ctr":"EVP_aes_256_ctr","evp_init":"EVP_CipherInit_ex","instantiate":"drbg_ctr_instantiate",
           "generate":"drbg_ctr_generate"}
    where=work/"public-inputs";where.mkdir()
    prelude=(root/"proof/client-p384/fixture.S").read_text().partition("run_case:\n")[0]
    runner=build_linked_runner(args.elf,where,args.clang,args.lld,{k:linked[v] for k,v in names.items()},
                               prelude+(here/"public.S").read_text(),client)
    cases=[("zero/default",bytes(48),DEFAULT),("ramp/default",bytes(range(48)),DEFAULT),
           ("ramp/ramp",bytes(range(48)),bytes(range(29))),
           ("ramp/changed last personalization byte",bytes(range(48)),DEFAULT[:-1]+b"\x01")]
    out={}
    for cpu in ("cortex-a53","max"):
        result=[]
        for name,seed,pers in cases:
            want=expected(seed,pers);wire=seed+pers
            p=process([args.qemu,"-cpu",cpu,runner],input=wire,capture_output=True,timeout=30)
            require((p.returncode,p.stdout,p.stderr)==(0,want,b""),"original init + first draw fixture "+name)
            result.append(dict(name=name,input_sha256=sha256(wire).hexdigest(),initial=want[:48].hex(),
                               output=want[48:96].hex(),successor=want[96:].hex()))
        out[cpu]=result
    return out
