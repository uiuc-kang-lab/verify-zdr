"""Original ELF, independent public scalar-to-point reference and projective-Z checks."""
import hashlib
from pathlib import Path
import subprocess
import tempfile
from cryptography.hazmat.primitives.asymmetric import ec
from dispatch import N, P, CLIENT
from check_primitive_vectors import build_linked_runner

HERE=Path(__file__).resolve().parent


def affine(scalar):
    if scalar%N==0:return 0,0
    pt=ec.derive_private_key(scalar%N,ec.SECP384R1()).public_key().public_numbers()
    return pt.x,pt.y


def enc(v):return v.to_bytes(48,"big")


def projective(s,z):
    x,y=affine(s)
    return (x*pow(z,2,P)%P,y*pow(z,3,P)%P,z if s else 0)


def run(elf,sym,clang,lld,qemu,names):
    entries={("libc_start" if n=="__libc_start_main" else n):{"symbol":n,"pc":hex(sym[n][0]),
             "bytes":len(sym[n][1]),"sha256":hashlib.sha256(sym[n][1]).hexdigest()} for n in names}
    corpus=[("left_infinity",0,5,0,17,0),("right_infinity",3,0,2,0,0),
            ("both_infinity",0,0,0,0,0),("identical",7,7,17,17,1),
            ("identical_infinity",0,0,0,0,1),("equal_rescaled",5,5,2,17,0),
            ("opposite_rescaled",17,-17,P-1,19,0)]
    for i,(a,b,z,w) in enumerate(((1,2,1,1),(1,2,1,17),(2,3,11,1),(2,5,3,11),(3,-5,P-1,27))):
        corpus.append((f"generic_{i}",a,b,z,w,0))
    with tempfile.TemporaryDirectory() as name:
        work=Path(name);asm=work/"fixture.s"
        subprocess.run([clang,"-target","aarch64-linux","-ffreestanding","-Os","-fno-stack-protector",
                        "-fno-asynchronous-unwind-tables","-S",HERE/"public.c","-o",asm],check=True)
        bootstrap=(HERE.parent/"client-p384/fixture.S").read_text().split("run_case:\n")[0]
        runner=build_linked_runner(elf,work,clang,lld,entries,bootstrap+asm.read_text(),CLIENT)
        outcomes={};parities=set()
        for cpu in ("cortex-a53","max"):
            trace=hashlib.sha256(); count=0
            for tag,a,b,z,w,ident in corpus:
                left=projective(a,z);right=projective(b,w)
                for alias in range(3):
                    packet=bytes([int(a==0),int(b==0),ident,alias])+b"".join(enc(x) for x in (*left,*right))
                    answer=subprocess.run([qemu,"-cpu",cpu,runner],input=packet,capture_output=True,check=True,timeout=20)
                    data=answer.stdout
                    x,y=affine(a+b)
                    if answer.stderr or len(data)!=146 or data[0]!=int((a+b)%N==0) or data[2:98]!=enc(x)+enc(y):
                        raise ValueError("public point addition mismatch "+tag)
                    zout=int.from_bytes(data[98:],"big")
                    if not (a+b)%N and (zout or data[1]):
                        raise ValueError("noncanonical infinity flag or coordinate")
                    if tag.startswith("generic"):
                        xa,ya,_=left;xb,yb,_=right
                        u,v=xa*w*w%P,xb*z*z%P;s,t=ya*w**3%P,yb*z**3%P
                        h=(u-v)%P;d=(s-t)%P
                        n=(u+v)*h*h%P;xx=(d*d-n)%P
                        raw=(d*(n-2*xx)-(s+t)*h**3)%P
                        parities.add((raw*(1<<384)%P)%2)
                        if data[1]!=0 or zout!=z*w*h%P:raise ValueError("wrong exact generic projective Z")
                    trace.update(packet+data);count+=1
            outcomes[cpu]={"cases":count,"public_io_sha256":trace.hexdigest()}
    if parities!={0,1} or outcomes["cortex-a53"]!=outcomes["max"]:
        raise ValueError("public corpus misses a parity or CPU results differ")
    return {"cpus":outcomes,"generic_encoded_y_numerator_parities":sorted(parities)}
