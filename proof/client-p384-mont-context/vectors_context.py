"""Independent execution of public context observations, using the unchanged ELF segments."""
import hashlib
from pathlib import Path
import struct
import subprocess
import tempfile

from linked_context import HERE,CLIENT,P,N,R,expected
from dispatch import B as CURVE_B
from check_primitive_vectors import build_linked_runner


def native(image,args):
    names=("EC_GROUP_new_by_curve_name","EC_GROUP_dup","EC_GROUP_free","EC_KEY_new","EC_KEY_set_group",
           "EC_KEY_get0_group","EC_KEY_free","BN_bn2binpad","write","__libc_start_main")
    rows=image.symbols
    entries={}
    for name in names:
        row=image.by_name[name];pc=row["address"];n=row["size"];image.instruction(pc)
        entries["libc_start" if name=="__libc_start_main" else name]=dict(
            symbol=name,pc=hex(pc),bytes=n,sha256=image.text[image.names[pc]][2],
            aliases=[r["symbol"] for r in rows if r["address"]==pc and r["symbol"]!=name])
    out={}
    with tempfile.TemporaryDirectory(dir=args.tmpdir) as temp:
        p=Path(temp);asm=p/"context.s"
        subprocess.run([args.clang,"-target","aarch64-linux","-ffreestanding","-Os","-fno-stack-protector",
            "-fno-asynchronous-unwind-tables","-S",str(HERE/"public.c"),"-o",str(asm)],check=True)
        start=(HERE.parent/"client-p384/fixture.S").read_text().split("run_case:\n")
        if len(start)!=2:raise ValueError("changed musl startup")
        runner=build_linked_runner(args.elf,p,args.clang,args.lld,entries,start[0]+asm.read_text(),CLIENT)
        for cpu in ("max","cortex-a53"):
            r=subprocess.run([args.qemu,"-cpu",cpu,str(runner)],capture_output=True,check=True,timeout=80)
            raw=r.stdout;offset=0;caps=[]
            def check_bn(v,physical=None):
                nonlocal offset
                top,cap,neg=struct.unpack_from("<III",raw,offset);offset+=12
                num=int.from_bytes(raw[offset:offset+48],"big");offset+=48
                if num!=v or neg or top!=(physical if physical is not None else (v.bit_length()+63)//64) or cap<top:
                    raise ValueError("incorrect native BIGNUM snapshot")
                caps.append(cap)
            for _ in range(3):
                for mod in (P,N):
                    e=expected(mod);check_bn(e["rr"],6);check_bn(mod,6)
                    n0,nhi,ri=struct.unpack_from("<QQI",raw,offset);offset+=20
                    if (n0,nhi,ri)!=(e["n0"],0,384):raise ValueError("incorrect native Montgomery fields")
                check_bn(R%P);check_bn(P);check_bn(N)
                check_bn((P-3)*R%P);check_bn(CURVE_B*R%P)
                if struct.unpack_from("<I",raw,offset)!=(1,):raise ValueError("wrong a_is_minus3 flag")
                offset+=4
                if struct.unpack_from("<I",raw,offset)!=(0,):raise ValueError("wrong precomputation tag")
                offset+=4
            if offset!=len(raw) or r.stderr:raise ValueError("unexpected native observation output")
            out[cpu]={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"observed_capacities":caps}
    return out
