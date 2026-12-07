"""Public state's real EVP operations, and non-secret controls on archived callback identities."""
import hashlib
import importlib.util
import subprocess

from cryptography.hazmat.primitives.ciphers import Cipher,algorithms,modes
from execution import require
from import_replay import trace_rows


def drbg(key,v):
    blocks=b"".join(((v+i)%(1<<128)).to_bytes(16,"big") for i in range(1,7))
    cipher=Cipher(algorithms.AES(key),modes.ECB()).encryptor()
    encrypted=cipher.update(blocks)+cipher.finalize()
    return encrypted[:48],encrypted[48:80],int.from_bytes(encrypted[80:],"big")


def archive(qemu,cpu,runner,wire,trace):
    pcs=(0x444fc0,0x445004,0x4ef724,0x4ef73c,0x4f1fa8,0x4f240c,0x4f24a0,0x4f2c48,
         0x4f2c68,0x4ef740,0x4ef754,0x445008)
    process=subprocess.run([qemu,"-cpu",cpu,"-one-insn-per-tb","-d","cpu,nochain",
                            "-dfilter",",".join(f"{pc:#x}+4" for pc in pcs),"-D",trace,runner],
                           input=wire,capture_output=True,timeout=120)
    require((process.returncode,process.stdout,process.stderr)==(1,b"",b""),"original archive signature verdict")
    # Other parent-seed DRBG calls also reach this function. Select only the
    # actual dispatch for this EVP buffer (x0 identifies its private context).
    phase=0;completed=0;private=None
    for pc,r in trace_rows(trace):
        if phase==0:
            if pc==pcs[0] and r[8]==0x4f0db4:phase=1;private=r[0]
        elif phase==1:
            if pc==pcs[1] and r[0]==private and r[9]==0x4f0d20 and r[2]==48:
                buf=r[1];phase=2
        elif phase==2:
            if pc==pcs[2] and r[19]==private:phase=3
        elif phase==3:
            require(pc==pcs[3] and r[8]==0x4f1fa8 and tuple(r[j] for j in range(5))==(private,buf,48,0,0),"actual 48-byte algorithm callback")
            phase+=1
        elif phase==4:
            require(pc==pcs[4] and r[30]==0x4ef740,"selected original CTR generate");phase+=1
        elif phase==5:
            require(pc==pcs[5] and r[0]==private and all(r[j]==0 for j in range(1,7)),"no-input internal update");phase+=1
        elif phase==6:
            require(pc==pcs[6] and r[6]==32,"selected private AES-256 key width");phase+=1
        elif phase in (7,8):
            require(pc==pcs[phase],"original provider rekeys");phase+=1
        elif phase==9:
            require(pc==pcs[phase] and r[0]==1,"original algorithm returned success");phase+=1
        elif phase==10:
            require(pc==pcs[phase] and r[0]==1,"original provider counted success");phase+=1
        else:
            require(pc==pcs[phase] and r[0]==1,"same EVP call completed");phase=0;completed+=1
    require(phase==0 and completed==1,"archived routed call count")
    return dict(input_sha256=hashlib.sha256(wire).hexdigest(),reached_48_byte_callback=completed,
                key_width_bytes=32,additional_input_bytes=0,rekeys=["ECB","CTR"])


def verify(args,root,here,work,data,entries):
    from dispatch import integration
    from check_primitive_vectors import build_linked_runner
    def link(name,symbols,text):
        folder=work/name;folder.mkdir()
        return build_linked_runner(args.elf,folder,args.clang,args.lld,symbols,text,hashlib.sha256(data).hexdigest())
    orig=(root/"proof/client-p384/fixture.S").read_text()
    header,separator,_=orig.partition("run_case:\n")
    require(separator=="run_case:\n","musl initialization fixture boundary")
    run=link("public",{k:entries[n] for k,n in dict(libc_start="__libc_start_main",new_ctx="EVP_CIPHER_CTX_new",
          free_ctx="EVP_CIPHER_CTX_free",aes_ecb="EVP_aes_256_ecb",aes_ctr="EVP_aes_256_ctr",
          enc_init="EVP_EncryptInit_ex",generate="drbg_ctr_generate").items()}, header+(here/"public.S").read_text())
    from dispatch import selected
    _,names,_=selected(args.elf)
    signed=link("archive",dict(libc_start=entries["__libc_start_main"],verify_sig=entries[names["nitro"]]),orig)
    spec=importlib.util.spec_from_file_location("public_signatures",root/"proof/client-p384/vectors.py")
    vec=importlib.util.module_from_spec(spec);spec.loader.exec_module(vec)
    results={}
    for cpu in ("max","cortex-a53"):
        cases={}
        for label,v in (("zero",0),("arbitrary",0x123456789abcdef00112233445566778),("ends_at_boundary",0x19fffffffc),
                        ("cross_after_two",0x19fffffffd),("cross_after_one",0x19fffffffe),
                        ("full_wrap",(1<<128)-1),("upper_carry",(1<<128)-3)):
            key=hashlib.sha256(("public DRBG fixture: "+label).encode()).digest()
            process=subprocess.run([args.qemu,"-cpu",cpu,run],input=key+v.to_bytes(16,"big"),capture_output=True,timeout=30)
            require(process.returncode==0 and len(process.stdout)==192 and not process.stderr,"real public two-return fixture "+label)
            expected=b""
            for _ in range(2):
                out,key,v=drbg(key,v)
                expected+=out+key+v.to_bytes(16,"big")
            require(process.stdout==expected,"selected original output or next state disagrees with AES reference: "+label)
            cases[label]=hashlib.sha256(process.stdout).hexdigest()
        checked=[archive(args.qemu,cpu,signed,k+d+s,work/"archive.trace") for k,d,s in vec.historical_signatures()]
        results[cpu]=dict(public_two_call_sha256=cases,archives=checked)
    return results
