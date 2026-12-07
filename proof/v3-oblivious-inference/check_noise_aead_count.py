"""Replay canonical Snow ChaChaPoly calls directly on the enrolled service and client."""
import argparse
import json
from pathlib import Path
import sys
import tempfile
import subprocess

from addressed_reference import digest
from check_chacha_payload_count import pins
from check_detached_aead_count import check_enrolled as check_detached, musl_calls
from check_poly1305_count import Executable
from check_poly1305_schedule import Symbols, PRIOR


def execute(image,table,opening,match,aad_size,n,sp_offset,output_residue=0):
    from chacha_block import Machine,STACK,STATE,OUTPUT
    from decrypt_decision import step
    from triton import MemoryAccess
    def address(test):
        found={pc for pc,names in table.exact.items() if any(test(name) for name in names)}
        pc,=found
        return pc
    def ends(suffix):
        return address(lambda name:name.endswith(suffix))
    provider=ends("as snow::types::Cipher>::"+("decrypt" if opening else "encrypt"))
    init=address(lambda name:"StreamCipherCoreWrapper" in name and "ChaChaCore" in name and name.endswith("as crypto_common::KeyIvInit>::new"))
    seek=ends("as cipher::stream::StreamCipherSeek>::seek::<u64>")
    poly=address(lambda name:"Poly1305 as crypto_common::KeyInit>::new" in name)
    stream=address(lambda name:"ChaChaCore" in name and name.endswith("as cipher::stream::StreamCipher>::apply_keystream"))
    detached=ends("::"+("decrypt" if opening else "encrypt")+"_in_place_detached")
    cache=ends("chacha20::avx2_cpuid::STORAGE")
    singletons={}
    for primitive,resolver in (("memcpy","__new_memcpy_ifunc"),("memset","memset_ifunc")):
        for pc,aliases in table.exact.items():
            if primitive in aliases or resolver in aliases:
                singletons[pc]=primitive

    m=Machine(Executable(image))
    for slot,target in {**image.relative,**image.irelative}.items():
        m.put(slot,8,target)
    m.put(cache,1,1)
    code={}
    known_refs=set()
    for routine in (provider,init,seek):
        for pc,raw,asm in image.code(routine,routine+image.sizes[routine]):
            code[pc]=asm
            if "rip" in asm and "#" in asm:
                target=int(asm.split("#")[1].split()[0],16)
                # Resolve only the constant tables in the enrolled read-only segment.
                try:
                    value=image.load(target,32,4)
                except ValueError:
                    if (target in image.relative or target in image.irelative or target==cache
                            or asm.startswith("lea ")):
                        known_refs.add(pc)
                    continue
                known_refs.add(pc)
                m.cpu.setConcreteMemoryAreaValue(target,value)
    sp=STACK+sp_offset
    key=STATE
    aad=OUTPUT+0x10000
    src=OUTPUT
    dest=OUTPUT+0x20000+output_residue
    result=OUTPUT+0x30000
    end=0x60000000
    for r in ("rax","rbx","rcx","rdx","rbp","rsi","rdi",*(f"r{i}" for i in range(8,16))):
        m.cpu.symbolizeRegister(getattr(m.r,r))
    for base,size in ((sp-2048,2048),(key,32),(aad,aad_size),(src,n+16),(dest,n+16),(result,16)):
        for i in range(size):
            m.arbitrary(base+i)
    m.setreg("rsp",sp)
    m.put(sp,8,end)
    m.setreg("df",0)
    if opening:
        args=(result,key,0,aad,aad_size,src)
        saved=(n+16,dest,n)
    else:
        args=(key,0,aad,aad_size,src,n)
        saved=(dest,n+16)
    for name,value in zip(("rdi","rsi","rdx","rcx","r8","r9"),args):
        m.setreg(name,value)
    m.cpu.symbolizeRegister(m.r.rdx if opening else m.r.rsi)  # arbitrary nonce
    for i,value in enumerate(saved):
        m.put(sp+8*(i+1),8,value)
    spans=((sp-2048,sp),(dest,dest+n+16),(result,result+16))
    pc=provider
    count=0
    ledger=[]
    calls=[]
    while pc!=end:
        if count>2000:
            raise ValueError("provider exceeded its instruction bound")
        if pc in singletons:
            label=singletons[pc]
            dst,arg,size=[m.get(r) for r in ("rdi","rsi","rdx")]
            if size>1081 or not any(lo<=dst<=hi-size for lo,hi in spans):
                raise ValueError("unexpected Snow libc destination")
            if label=="memset" and arg!=0:
                raise ValueError("unexpected Snow fill")
            if label=="memcpy" and not any(lo<=arg<=hi-size for lo,hi in (*spans,(src,src+n+16),(key,key+32))):
                raise ValueError("unexpected Snow copy source")
            for i in range(size):
                if label=="memcpy":
                    m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(m.mem(arg+i)),MemoryAccess(dst+i,1))
                else:
                    m.put(dst+i,1,0)
            ledger.append([label,size,dst%8])
            pc=m.ret()
            m.setreg("rax",dst)
        elif pc==stream:
            dst,buf,width=[m.get(r) for r in ("rdi","rsi","rdx")]
            if width!=32 or not sp-2048<=buf<=sp-32 or not sp-2048<=dst<=sp-132:
                raise ValueError("different authentication-key stream")
            for i in range(32):
                m.arbitrary(buf+i)
            m.put(dst+48,4,1)
            m.put(dst+128,1,32)
            calls.append("auth_key")
            pc=m.ret()
        elif pc==poly:
            dst,buf=[m.get(r) for r in ("rdi","rsi")]
            if not sp-2048<=buf<=sp-32 or not sp-2048<=dst<=sp-576:
                raise ValueError("different Poly1305 initialization")
            for i in range(0,576,8):
                m.cpu.symbolizeMemory(MemoryAccess(dst+i,8))
            m.put(dst,1,0)
            m.put(dst+0x220,8,0)
            m.put(dst+0x228,1,0)
            ledger.append(["memcpy",520,(dst+56)%8])
            calls.append("poly_init")
            pc=m.ret()
            m.setreg("rax",dst)
        elif pc==detached:
            if opening:
                if tuple(m.get(r) for r in ("rsi","rdx","rcx","r8","r9"))!=(aad,aad_size,dest,n,src+n):
                    raise ValueError("different detached open arguments")
                pc=m.ret()
                m.setreg("al",int(not match))
            else:
                if tuple(m.get(r) for r in ("rdx","rcx","r8","r9"))!=(aad,aad_size,dest,n):
                    raise ValueError("different detached seal arguments")
                out=m.get("rdi")
                if not sp-2048<=out<=sp-17:
                    raise ValueError("different detached seal result")
                m.put(out,1,0)
                for i in range(16):
                    m.arbitrary(out+1+i)
                pc=m.ret()
                m.setreg("rax",out)
            if not opening or match:
                for i in range(n):
                    m.arbitrary(dest+i)
            ledger.append(["detached"])
            calls.append("detached")
        else:
            if pc not in code:
                raise ValueError(f"uncovered Snow provider PC {pc:x}")
            if "rip" in code[pc] and "#" in code[pc] and pc not in known_refs:
                raise ValueError("unresolved provider data reference")
            pc=step(m,pc,spans)
            count+=1
    if opening:
        if m.fixed(m.mem(result,1))!=int(not match) or (match and m.fixed(m.mem(result+8,8))!=n):
            raise ValueError("different provider open result")
    elif m.get("rax")!=n+16:
        raise ValueError("different provider seal length")
    if calls!=["auth_key","poly_init","detached"]:
        raise ValueError("different AEAD call sequence")
    return dict(adapter_instructions=count,libc=ledger)


def trace_provider(baseline,cases):
    from native_poly1305 import Image
    ref=json.loads((PRIOR/"native-poly1305-evidence.json").read_bytes())
    if digest(baseline)!=ref["service_sha256"]:
        raise ValueError("different native regression baseline")
    source=Path(__file__).with_name("poly1305_backend_trace.c")
    with tempfile.TemporaryDirectory() as work:
        program=Path(work)/"trace"
        slots=Path(work)/"slots"
        slots.write_text("".join(f"{pc:x} {target:x}\n" for pc,target in Image(baseline).relative.items()))
        subprocess.run(["cc","-O2","-std=c11","-Wall","-Wextra","-Werror",source,"-o",program],check=True)
        rows=subprocess.check_output([program,baseline,slots,"provider"],text=True).splitlines()
    expected=[]
    for k,name in enumerate(("handshake","request","response")):
        for alignment in range(8):
            for mode,op in enumerate(("seal","match","mismatch")):
                item=cases[name][op]
                total=item["including_musl_by_output_mod_8"][alignment]["instructions"]
                expected.append(f'{k} {alignment} {mode} {item["total_excluding_libc"]} {total}')
    if rows!=expected*2:
        raise ValueError("native Snow profile differs from enrolled instruction costs")


def check(baseline,service,client):
    sys.path.append(str(PRIOR))
    from native_poly1305 import Image
    here=Path(__file__).resolve().parent
    detached=json.loads((here/"detached-aead-count-evidence.json").read_bytes())
    stream=json.loads((here/"chacha-payload-count-evidence.json").read_bytes())
    backend=json.loads((here/"poly1305-schedule-evidence.json").read_bytes())
    out={}
    for role,path in (("service",service),("client",client)):
        check_detached(path,role)
        image=Image(path)
        globals_table=Symbols(path)
        cases={}
        for name in ("handshake","request","response"):
            spec=backend["backend"]["first" if name=="handshake" else name]
            forms={}
            for op,opening,match in (("seal",False,True),("match",True,True),("mismatch",True,False)):
                row=execute(image,globals_table,opening,match,spec["aad_bytes"],spec["plaintext_bytes"],0)
                if row!=execute(image,globals_table,opening,match,spec["aad_bytes"],spec["plaintext_bytes"],16):
                    raise ValueError("different adapter trace for the two ABI stack alignments")
                core=detached["widths"][name]["open" if opening else "seal"]
                row["total_excluding_libc"]=(row["adapter_instructions"]+stream["costs"]["auth_key"]["user_instructions"]
                    +spec["constructor"]+core[op+"_excluding_libc"])
                i=row["libc"].index(["detached"])
                row["libc"][i:i+1]=core["libc"]
                if role=="service":
                    # The caller-provided output slice may begin at any byte
                    # alignment. Other public scratch is aligned by the ABI.
                    sizes={tuple(item[:2]) for item in row["libc"]}
                    table=musl_calls(image,sizes)
                    totals=[]
                    for align in range(8):
                        sample=execute(image,globals_table,opening,match,spec["aad_bytes"],spec["plaintext_bytes"],0,align)
                        marker=sample["libc"].index(["detached"])
                        sample["libc"][marker:marker+1]=core["libc"]
                        if sample["adapter_instructions"]!=row["adapter_instructions"] or (
                                [item[:2] for item in sample["libc"]]!=[item[:2] for item in row["libc"]]):
                            raise ValueError("different provider schedule at alternate output alignment")
                        ticks,reps=row["total_excluding_libc"],0
                        for fn,size,alignment in sample["libc"]:
                            unit=table[f"{fn}_{size}"]
                            if fn=="memcpy":
                                unit=unit["by_destination_mod_8"][alignment]
                                reps+=unit["rep_qwords"]
                            ticks+=unit["instructions"]
                        totals.append({"instructions":ticks,"rep_qwords":reps})
                    row["including_musl_by_output_mod_8"]=totals
                forms[op]=row
            cases[name]=forms
        entry,=[pc for pc,names in globals_table.exact.items() if any(name.endswith(
            "as snow::types::Cipher>::encrypt") for name in names)]
        site,=[pc for pc,raw,_ in image.code(entry,entry+image.sizes[entry]) if raw==bytes.fromhex("4883c310")]
        with tempfile.TemporaryDirectory() as work:
            altered=Path(work)/"provider"
            data=bytearray(image.data)
            data[image.offset(site,4,5)+3]=15
            altered.write_bytes(data)
            try:
                execute(Image(altered),globals_table,False,True,0,30,0)
            except ValueError as error:
                if str(error)!="different provider seal length":
                    raise
            else:
                raise ValueError("accepted a shortened authentication tag")
        out[role]={"sha256":pins()[role],"widths":cases}
    trace_provider(baseline,out["service"]["widths"])
    out["inputs_sha256"]=inputs()
    return out


def inputs():
    here=Path(__file__).resolve().parent
    names=("poly1305-count-evidence.json","poly1305_backend_trace.c","check_noise_aead_count.py","check_detached_aead_count.py","check_poly1305_count.py",
           "check_poly1305_schedule.py","detached-aead-count-evidence.json",
           "chacha-payload-count-evidence.json","poly1305-schedule-evidence.json")
    return {str(p.relative_to(here.parent)):digest(p) for p in (
        *(here/n for n in names),PRIOR/"decrypt_decision.py",PRIOR/"entropy.py",PRIOR/"native_poly1305.py")}


def check_enrolled(path,role,receipt_pin):
    receipt=Path(__file__).with_name("noise-aead-count-evidence.json")
    if digest(receipt)!=receipt_pin:
        raise ValueError("different replayed provider cost receipt")
    evidence=json.loads(receipt.read_bytes())
    if (evidence["inputs_sha256"]!=inputs() or digest(path)!=pins()[role]
            or evidence[role]["sha256"]!=pins()[role]):
        raise ValueError("different Snow AEAD provider evidence")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("baseline",type=Path)
    p.add_argument("service",type=Path)
    p.add_argument("client",type=Path)
    print(json.dumps(check(**vars(p.parse_args())),indent=2))
