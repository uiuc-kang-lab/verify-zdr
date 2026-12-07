"""Replay the original ELF's BN_nnmod on public field elements and curve coordinates."""
from pathlib import Path
import hashlib
import random
import subprocess
import tempfile

from proof import B, CLIENT, GX, HERE, MASK, N, P
from dispatch import B as CURVE_B
from check_primitive_vectors import build_linked_runner


def samples():
    xs={0,1,GX,P-1,N-1,N,N+1}
    # Exercise the native estimate==1, borrow==1 add-back below n, and quotient==1.
    for pivot in [N,P, *(B**j for j in range(6)),
                  (B-(1<<32))*B**5,MASK*B**5,MASK*B**5+MASK*B**4]:
        xs.update(v for off in (-2,-1,0,1,2) if 0<=(v:=pivot+off)<P)
    for j in range(6):
        xs.update(v for sign in (-1,1) if 0<=(v:=N+sign*B**j)<P)
    rng=random.Random(384715)
    for _ in range(40):
        xs.add(rng.randrange(P))
        xs.add(rng.randrange(N,P))
    # Actual affine x coordinates near the n boundary, via P-384's public curve equation.
    def on_curve(x):
        rhs=(x*x*x-3*x+CURVE_B)%P
        return pow(rhs,(P+1)//4,P)**2%P==rhs
    near=[x for x in range(N-24,N+25) if on_curve(x)]
    assert on_curve(GX) and min(near)<N<=max(near)
    xs.update(near)
    return sorted(xs),near


def run(artifact,entries,clang,lld,qemu,tmpdir):
    names=("EC_GROUP_new_by_curve_name","EC_GROUP_get0_order","EC_GROUP_free",
           "BN_CTX_new","BN_CTX_free","BN_bin2bn","BN_free","BN_nnmod",
           "BN_bn2binpad","BN_is_negative","write","read","__libc_start_main")
    selected={("libc_start" if n=="__libc_start_main" else n):entries[n] for n in names}
    with tempfile.TemporaryDirectory(dir=tmpdir) as temp:
        p=Path(temp)
        asm=p/"native.s"
        subprocess.run([clang,"-target","aarch64-linux","-ffreestanding","-Os","-fno-stack-protector",
                        "-fno-asynchronous-unwind-tables","-S",str(HERE/"native.c"),"-o",str(asm)],check=True)
        startup=(HERE.parent/"client-p384/fixture.S").read_text().split("run_case:\n")
        if len(startup)!=2:
            raise ValueError("unexpected musl startup")
        runner=build_linked_runner(artifact,p,clang,lld,selected,startup[0]+asm.read_text(),CLIENT)
        xs,near=samples()
        encoded=b"".join(x.to_bytes(48,"big") for x in xs)
        expected=b"".join((x%N).to_bytes(48,"big")*2 for x in xs)
        result=subprocess.run([qemu,str(runner)],input=encoded,capture_output=True,check=True,timeout=90)
        if result.stdout!=expected or result.stderr:
            raise ValueError(f"native in-place remainder disagrees with public reference: {result.stderr!r}")
        return {"field_inputs":len(xs),"native_reductions":2*len(xs),"affine_inputs_within_24_of_order":len(near),
                "input_sha256":hashlib.sha256(encoded).hexdigest(),
                "output_sha256":hashlib.sha256(expected).hexdigest()}
