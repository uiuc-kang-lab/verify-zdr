"""Exercise the shared original BN_div on wide public integers and true products."""
import hashlib
from pathlib import Path
import random
import subprocess
import tempfile

from kernel import HERE,B,MASK,N
from proof import CLIENT
from check_primitive_vectors import build_linked_runner


def inputs():
    cap=1<<768
    values={0,1,N-1,N,N+1,cap-1,(B**6-1)**2}
    for t in range(1,13):
        u=B**t
        values.update(i for i in (u-1,u,u+1) if i<cap)
    for d in (2,(1<<32)-1,1<<32,MASK-1,MASK,B,B+1,B**6):
        for off in (-1,0,1):
            if 0<=d*N+off<cap:values.add(d*N+off)
    rng=random.Random(38412)
    products={rng.randrange(B**6)*rng.randrange(N) for _ in range(48)}
    values|=products
    for t in range(1,13):
        for _ in range(4):values.add(rng.randrange(B**(t-1),B**t))
    return sorted(values),len(products)


def run(artifact,entries,args):
    names=("EC_GROUP_new_by_curve_name","EC_GROUP_get0_order","EC_GROUP_free","BN_CTX_new",
           "BN_CTX_free","BN_bin2bn","BN_bn2binpad","BN_free","BN_is_negative","BN_div","read","write","__libc_start_main")
    selected={("libc_start" if name=="__libc_start_main" else name):entries[name] for name in names}
    with tempfile.TemporaryDirectory(dir=args.tmpdir) as temp:
        p=Path(temp)
        asm=p/"wide.s"
        subprocess.run([args.clang,"-target","aarch64-linux","-ffreestanding","-Os","-fno-stack-protector",
            "-fno-asynchronous-unwind-tables","-S",str(HERE/"wide.c"),"-o",str(asm)],check=True)
        start=(HERE.parent/"client-p384/fixture.S").read_text().split("run_case:\n")
        if len(start)!=2:raise ValueError("musl entry changed")
        runner=build_linked_runner(artifact,p,args.clang,args.lld,selected,start[0]+asm.read_text(),CLIENT)
        xs,num_products=inputs()
        data=b"".join(x.to_bytes(96,"big") for x in xs)
        expect=b"".join((x%N).to_bytes(48,"big")*2+(x//N).to_bytes(56,"big") for x in xs)
        result=subprocess.run([args.qemu,str(runner)],input=data,capture_output=True,check=True,timeout=90)
        if result.stdout!=expect or result.stderr:raise ValueError("native reduction differs from divmod")
        return {"inputs":len(xs),"original_BN_div_calls":2*len(xs),"independent_factor_products":num_products,
                "input_sha256":hashlib.sha256(data).hexdigest(),"output_sha256":hashlib.sha256(expect).hexdigest()}
