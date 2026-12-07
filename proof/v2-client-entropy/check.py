"""Rebind the checked Snow RNG read and consumer contracts to the revised ARM64 client."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
from unittest.mock import patch

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
OLD=ROOT/"proof/client-entropy"
sys.path.insert(0,str(OLD))
import check_rng as rng
import check_sampling as sample
import vectors

STOCK=rng.CLIENT
REVISED="bd93ed4e2708748e61ffcb55ec767df8a203c7a731226e7c3b6e0ca2abd061fa"
GETRANDOM="_RNvNtNtCsfYUMVmCqfG4_9getrandom8backends27linux_android_with_fallback12GETRANDOM_FN"
FILE_FD="_RNvNtNtCsfYUMVmCqfG4_9getrandom8backends8use_file2FD"
BRANCHES={0x517740:"read",0x517768:"__errno_location",0x5177e8:"getrandom",0x5177f0:"__errno_location",
          0x5179c4:"__errno_location",0x389f88:"memcpy",0x389ff0:"_RNvNtCsiLzxPnDmzu0_5alloc7raw_vec12handle_error",
          0x385198:"memcpy",0x3851f4:"memcpy",0x385260:"memcpy"}
ADDRESSES={0x51770c:FILE_FD,0x517820:GETRANDOM,0x517834:"getrandom",0x51783c:GETRANDOM}


def require(value,reason):
    if not value:raise ValueError(reason)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def names(path):
    rows={}
    for line in subprocess.check_output(["nm","-nS",path],text=True).splitlines():
        f=line.split(maxsplit=3)
        if len(f)==4:rows[f[3]]=(int(f[0],16),int(f[1],16))
    return rows


def table(data,pc,n):
    return struct.unpack("<"+"Q"*n,rng.integration.native.elf._linked_data(data,pc,8*n,6,relro=True))


def branches(img,pc,symbol,lookup):
    rng.bl(img,pc,lookup[symbol][0])


def rebind(stock,revised):
    require(sha(stock)==STOCK and sha(revised)==REVISED,"different ARM64 client")
    old=json.loads((OLD/"layout.json").read_text())
    paths=(stock,revised);data=[p.read_bytes() for p in paths];symbols=[names(p) for p in paths]
    sets=[{},{}];fresh={}
    cutpoints={}
    with tempfile.TemporaryDirectory() as folder:
        rng.integration.bind_code(stock,Path(folder),STOCK,old)
        for name,item in old.items():
            for index in range(2):
                addr,n=symbols[index][item["symbol"]]
                require(n==item["bytes"],"different linked size for "+name)
                raw=rng.integration.native.elf._linked_data(data[index],addr,n,5)
                sets[index][name]=(addr,raw)
            addr,raw=sets[1][name]
            fresh[name]={**item,"pc":hex(addr),"sha256":hashlib.sha256(raw).hexdigest()}
        rng.integration.bind_code(revised,Path(folder),REVISED,fresh)
    rng.bindings(data[0],sets[0])
    for name,item in old.items():
        (base,raw),(pc2,other)=[s[name] for s in sets]
        changed=[base+i for i in range(0,len(raw),4) if raw[i:i+4]!=other[i:i+4]]
        for pc in changed:
            if pc in BRANCHES:
                for i,actual in enumerate((pc,pc2+pc-base)):
                    branches(sets[i][name],actual,BRANCHES[pc],symbols[i])
            elif pc in ADDRESSES:
                for i,actual in enumerate((pc,pc2+pc-base)):
                    reg=0 if pc==0x517834 else 8
                    require(rng.adr(sets[i][name],actual,reg)==symbols[i][ADDRESSES[pc]][0],"relocated ADR target")
            elif pc not in (0x389e6c,0x513f28,0x515858):
                raise ValueError(f"unqualified changed instruction in {name} at {pc:#x}")
        cutpoints[name]={"original_pc":hex(base),"revised_pc":hex(pc2),"bytes":len(raw),"sha256":fresh[name]["sha256"],
                         "changed_instructions":list(map(hex,changed))}
    expected=set(BRANCHES)|set(ADDRESSES)|{0x389e6c,0x513f28,0x515858}
    require(expected=={int(pc,16) for row in cutpoints.values() for pc in row["changed_instructions"]},"relocation coverage changed")

    registrations=[]
    for data_i,s,syms in zip(data,sets,symbols):
        def word(name,pc):return rng.word(s[name],pc)
        # RELRO resolver and RNG descriptors are {null drop, zero size, alignment 1, method}.
        add=word("connect",0x389e6c)
        require(add & ~(0xfff<<10)==0x91000021,"resolver ADD registers")
        resolver_table=rng.adr(s["connect"],0x389e68,1,page=True)+((add>>10)&4095)
        rng_table=rng.adr(s["resolver"],0x515858,1)
        require(table(data_i,resolver_table,4)==(0,0,1,s["resolver"][0]),"resolver method table")
        require(table(data_i,rng_table,4)==(0,0,1,s["osrng"][0]),"RNG method table")
        load=word("osrng",0x513f28)
        require(load & ~(0xfff<<10)==0xf9400108,"cache GOT load registers and width")
        got=rng.adr(s["osrng"],0x513f1c,8,page=True)+8*((load>>10)&4095)
        cache,cache_size=syms[GETRANDOM]
        require(table(data_i,got,1)==(cache,) and cache_size==8,"cache GOT pointer")
        require(syms[FILE_FD][1]==4,"file cache width")
        for name,offset in (("libc_getrandom",40),("libc_read",40)):
            branches(s[name],s[name][0]+offset,"__syscall_cp",syms)
        registrations.append({"resolver":hex(resolver_table),"rng":hex(rng_table),"cache":hex(cache),"fd":hex(syms[FILE_FD][0])})
    rng.verify_consumers(sets[1]["challenge"],sets[1]["secret"])
    return sets[1],fresh,cutpoints,registrations


def verify(stock,revised,solver,clang,lld,qemu):
    old=json.loads((OLD/"evidence.json").read_text());sampling=json.loads((OLD/"sampling-evidence.json").read_text())
    for k,v in old["inputs"].items():
        require(sha(OLD/k)==v,"changed reference dependency "+k)
    require(sampling["native_provider"]["elf_sha256"]==STOCK and sha(solver)==sampling["solver_sha256"],"different reference provider or solver")
    for k,v in sampling["inputs"].items():
        require(sha(ROOT/k)==v,"changed source sampling dependency "+k)
    release=json.loads((ROOT/"proof/v2-arm64/request-seal.json").read_bytes())
    require(release["revised_client_sha256"]==REVISED and release["stock_client_sha256"]==STOCK,
            "different revised application identity")
    images,layout,code,registrations=rebind(stock,revised)
    text=(OLD/"sampling.rs").read_text()
    rules=sample.machine_predicates(text)
    for name in ("osrng","file_fill"):
        rng.solver_check(solver,rng.loop_vcs(images[name],name=="file_fill",*rules))
    negative=[]
    for label,oldrule,wrong in (("retry_EIO","c.errno == 4","c.errno == 5"),("reject_one_byte","0 < c.returned <= need","1 < c.returned <= need")):
        badrules=sample.machine_predicates(sample.replace_one(text,oldrule,wrong))
        for name in ("osrng","file_fill"):
            try:rng.solver_check(solver,rng.loop_vcs(images[name],name=="file_fill",*badrules))
            except ValueError as exc:
                if str(exc)!="native transition admits a counterexample: sat":raise
            else:raise ValueError("wrong classifier passed on "+name)
            negative.append(label+"_"+name)
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp);(d/"layout.json").write_text(json.dumps(layout))
        asm=(OLD/"vectors.S").read_text()
        for key in ("cache","resolver","rng"):
            oldaddr,newaddr=[r[key] for r in registrations]
            require(asm.count(oldaddr)==1,"ambiguous fixture address "+key)
            asm=asm.replace(oldaddr,newaddr)
        (d/"vectors.S").write_text(asm)
        with patch.object(vectors,"HERE",d),patch.object(vectors,"CLIENT",REVISED):
            cases=vectors.run(revised,clang,lld,qemu)
        require(cases==147,"different replay inventory")
    refs=[Path(__file__),OLD/"evidence.json",OLD/"sampling-evidence.json",OLD/"sampling.rs",ROOT/"proof/v2-arm64/request-seal.json"]
    return {"schema":"v2-revised-client-entropy/v1","original_elf_sha256":STOCK,"revised_elf_sha256":REVISED,
            "symbols":code,"resolved_slots":registrations,"sampling_predicate_checks_unsat":2,
            "symbolic_consumer_paths":4,"qemu_linked_cases":cases,"rejected_classifiers":negative,
            "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in refs},"solver_sha256":sha(solver)}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",type=Path,default=ROOT/"target/original-first-release/unsigned-inputs/nitro-client")
    p.add_argument("--revised",type=Path,default=ROOT/"target/v2-arm64/cargo/aarch64-unknown-linux-musl/release/nitro-client")
    p.add_argument("--solver",type=Path,default=ROOT/".tools/verus/verus-x86-linux/z3")
    p.add_argument("--clang",default="clang");p.add_argument("--lld",default="ld.lld");p.add_argument("--qemu",default="qemu-aarch64")
    a=p.parse_args();print(json.dumps(verify(a.stock,a.revised,a.solver,a.clang,a.lld,a.qemu),indent=2,sort_keys=True))
