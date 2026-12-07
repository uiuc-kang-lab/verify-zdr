"""Count the detached AEAD caller on canonical widths with explicit public libc calls."""
import argparse
import json
from pathlib import Path
import sys
import subprocess
import tempfile

from addressed_reference import digest
from check_chacha_payload_count import pins
from check_poly1305_schedule import PRIOR, compare_schedule


def execute(raw, code, relocs, opening, aad_bytes, body_bytes, stack_offset=0):
    from chacha_block import Machine, STACK, STATE, OUTPUT
    from decrypt_decision import step
    from triton import MemoryAccess
    STACK+=stack_offset
    aad,tag,end=OUTPUT+0x10000,OUTPUT+0x20000,0x60000000
    m=Machine(raw)
    for slot,target in relocs.items():
        m.put(slot,8,target)
    m.put(0x9b2029,1,1)
    for name in ("rax","rbx","rbp","rcx","rdx","rsi","rdi",*(f"r{i}" for i in range(8,16))):
        m.cpu.symbolizeRegister(getattr(m.r,name))
    # Every secret, initial scratch byte and stored tag is independent here.
    for base,size in ((STACK-2048,2048),(STATE,0x2c1),(OUTPUT,body_bytes),(aad,aad_bytes),(tag,17)):
        for off in range(size):
            m.arbitrary(base+off)
    args=(STATE,aad,aad_bytes,OUTPUT,body_bytes,tag) if opening else (tag,STATE,aad,aad_bytes,OUTPUT,body_bytes)
    for name,value in zip(("rdi","rsi","rdx","rcx","r8","r9"),args):
        m.setreg(name,value)
    m.put(STATE+0x220,8,0)
    m.put(STATE+0x228,1,0)
    m.put(STATE,1,0)
    m.setreg("rsp",STACK)
    m.put(STACK,8,end)
    stores=((STACK-2048,STACK),(STATE,STATE+0x2c1),(tag,tag+17),(OUTPUT,OUTPUT+body_bytes))
    pc=0x53980 if opening else 0x54370
    stop=0x53f11 if opening else end
    counts={"group_calls":0,"single_calls":0,"finalizers":0,"stream_calls":0}
    libc=[]
    count=0
    while pc!=stop:
        if count>10000:
            raise ValueError("detached caller did not terminate")
        if pc in (0xa8023,0xa807a):
            dest,arg,n=(m.get(r) for r in ("rdi","rsi","rdx"))
            if n>576 or not any(lo<=dest<=hi-n for lo,hi in stores):
                raise ValueError("unexpected detached libc destination or extent")
            memcpy=pc==0xa8023
            if memcpy and not any(lo<=arg<=hi-n for lo,hi in (*stores,(aad,aad+aad_bytes))):
                raise ValueError("unexpected detached copy source")
            if not memcpy and arg!=0:
                raise ValueError("unexpected padding fill")
            for i in range(n):
                if memcpy:
                    expr=m.cpu.newSymbolicExpression(m.mem(arg+i,1))
                    m.cpu.assignSymbolicExpressionToMemory(expr,MemoryAccess(dest+i,1))
                else:
                    m.put(dest+i,1,0)
            libc.append(["memcpy" if memcpy else "memset",n,dest%8])
            pc=m.ret()
            m.setreg("rax",dest)
        elif pc in (0x551e0,0x55790):
            if m.get("rdi")!=STATE or (pc==0x551e0 and m.get("edx")!=0):
                raise ValueError("different Poly1305 input")
            parallel=pc==0x55790
            if parallel and counts["single_calls"]%4:
                raise ValueError("parallel block after buffered input")
            # The backend may rewrite private limbs. Preserve only its proved
            # public cursor/flags across this summarized call.
            for off in range(0,0x240,8):
                m.cpu.symbolizeMemory(MemoryAccess(STATE+off,8))
            counts["group_calls" if parallel else "single_calls"]+=1
            m.put(STATE+0x228,1,0)
            m.put(STATE+0x220,8,counts["single_calls"]%4)
            m.put(STATE,1,int(counts["group_calls"]+counts["single_calls"]//4>0))
            pc=m.ret()
        elif pc==0x55cf0:
            dest=m.get("rdi")
            if not any(lo<=dest<=hi-16 for lo,hi in stores):
                raise ValueError(f"invalid tag destination {dest:x}")
            for i in range(16):
                m.arbitrary(dest+i)
            counts["finalizers"]+=1
            pc=m.ret()
            m.setreg("rax",dest)
        elif pc==0x54c80:
            if opening or (m.get("rdi"),m.get("rsi"),m.get("rdx"))!=(STATE+0x240,OUTPUT,body_bytes):
                raise ValueError("unexpected sealing stream operands")
            counts["stream_calls"]+=1
            for i in range(body_bytes):
                m.arbitrary(OUTPUT+i)
            pc=m.ret()
        else:
            if pc not in code:
                raise ValueError(f"detached caller outside transferred code at {pc:x}")
            pc=step(m,pc,stores)
            count+=1
    return dict(caller_instructions=count,libc=libc,**counts)


def musl_calls(image,functions):
    # REP is one ISA instruction. Report its iteration count separately.
    # Each argument is public here: source/destination layout, width and fill.
    from compare_stack_wipe import symbols
    names=symbols(image.path)
    copy,=[pc for pc,name in names.items() if name=="memcpy"]
    fill,=[pc for pc,name in names.items() if name=="memset"]
    def raw_at(pc,size):
        return image.load(pc,size,5)
    copy_bytes=bytes.fromhex(
        "4889f84883fa087214f7c707000000740ca448ffcaf7c70700000075f4"
        "4889d148c1e903f348a583e2077405a4ffca75fbc3")
    if raw_at(copy,len(copy_bytes))!=copy_bytes:
        raise ValueError("different musl AEAD copy")
    # Each successful short zero padding returns from the same load-free prefix.
    shape=[asm.split(" <")[0] for _,_,asm in image.code(fill,fill+0x43)]
    def normalize(asm):
        words=asm.split()
        if words[0].startswith("j"):
            return f"{words[0]} +{int(words[1],16)-fill:x}"
        return " ".join(words)
    expected=["movzx rax,sil","movabs r8,0x101010101010101","imul rax,r8","cmp rdx,0x7e","ja +90",
              "test edx,edx","je +8c","mov BYTE PTR [rdi],sil","mov BYTE PTR [rdi+rdx*1-0x1],sil",
              "cmp edx,0x2","jbe +8c","mov WORD PTR [rdi+0x1],ax","mov WORD PTR [rdi+rdx*1-0x3],ax",
              "cmp edx,0x6","jbe +8c","mov DWORD PTR [rdi+0x3],eax","mov DWORD PTR [rdi+rdx*1-0x7],eax",
              "cmp edx,0xe","jbe +8c"]
    if [normalize(x) for x in shape]!=expected or raw_at(fill+0x8c,4)!=bytes.fromhex("4889f8c3"):
        raise ValueError("different musl AEAD short fill")
    table={}
    for fn,n in sorted(functions):
        if fn=="memset":
            if n not in (2,7):
                raise ValueError("unreviewed fill width")
            table[f"memset_{n}"]={"instructions":(11 if n==2 else 19)+2}
        elif fn=="memcpy":
            rows=[]
            for address in range(8):
                prefix=(-address)%8 if n>=8 else 0
                whole,tail=divmod(n-prefix,8)
                # Initial destination test runs only for lengths of at least eight.
                count=3+2*(n>=8)+4*prefix+5+3*tail+1
                rows.append([count,whole])
            table[f"memcpy_{n}"]={"by_destination_mod_8":[{"instructions":ins,"rep_qwords":rep} for ins,rep in rows]}
        else:
            raise ValueError("unknown libc primitive")
    return table

def native_trace(old,expected):
    # Compile and run the local baseline image with userspace single stepping.
    source=Path(__file__).with_name("poly1305_backend_trace.c")
    with tempfile.TemporaryDirectory() as directory:
        dest=Path(directory)
        slots=dest/"slots"
        slots.write_text("".join(f"{pc:x} {target:x}\n" for pc,target in old.relative.items()))
        exe=dest/"trace"
        subprocess.run(["cc","-std=c11","-O2","-Wall","-Wextra","-Werror",source,"-o",exe],check=True)
        rows=subprocess.check_output([exe,old.path,slots],text=True).splitlines()
    counts=[]
    for case in ("handshake","request","response"):
        item=expected[case]
        counts.extend((item["seal"]["seal_excluding_libc"],item["open"]["match_excluding_libc"],
                       item["open"]["mismatch_excluding_libc"]))
    if list(map(int,rows))!=counts*2:
        raise ValueError("native detached instruction trace differs")


def inputs():
    local=Path(__file__).resolve()
    sources=[local,*(local.with_name(n) for n in ("poly1305_backend_trace.c","check_poly1305_schedule.py",
              "check_chacha_payload_count.py","check_tokenizer_libc.py","poly1305-schedule-evidence.json","chacha-payload-count-evidence.json")),
             *(PRIOR/n for n in ("decrypt_decision.py","entropy.py","native_poly1305.py"))]
    return {str(p.relative_to(PRIOR.parent)):digest(p) for p in sources}


def check_enrolled(path,role):
    evidence=json.loads(Path(__file__).with_name("detached-aead-count-evidence.json").read_bytes())
    if (evidence["inputs_sha256"]!=inputs() or digest(path)!=pins()[role]
            or evidence[role]["sha256"]!=pins()[role]):
        raise ValueError("different detached AEAD instruction evidence")

def check(old_service,old_client,service,client):
    sys.path.append(str(PRIOR))
    from native_poly1305 import Image,REGIONS
    from check_poly1305_schedule import check_enrolled as check_backend
    from check_chacha_payload_count import check_enrolled as check_stream
    here=Path(__file__).resolve().parent
    backend=json.loads((here/"poly1305-schedule-evidence.json").read_bytes())
    stream=json.loads((here/"chacha-payload-count-evidence.json").read_bytes())
    baseline=json.loads((PRIOR/"native-poly1305-evidence.json").read_bytes())
    if digest(old_service)!=baseline["service_sha256"] or digest(old_client)!=baseline["client_sha256"]:
        raise ValueError("different baseline detached binary")
    regions=(*REGIONS,(0x54987,0x54c55,0x460c17))
    result={}
    for role,before,path,ranges,external in (
            ("service",old_service,service,[(a,b) for a,b,_ in regions],{0x54c80,0x56ed0,0xa8023,0xa807a}),
            ("client",old_client,client,[(c,c+b-a) for a,b,c in regions],{0x460f10,0x4637d0,0x5040c0,0x504a60})):
        check_backend(path,role)
        check_stream(path,role)
        summary,pcs=compare_schedule(Image(before),Image(path),ranges,external)
        if role=="service":
            code=pcs
        result[role]=dict(sha256=pins()[role],regions=summary["regions"])
    old=Image(old_service)
    result["widths"]={}
    for name in ("first","request","response"):
        spec=backend["backend"][name]
        payload="handshake" if name=="first" else name
        row={}
        for opening in (True,False):
            observed=execute(old.data,code,old.relative,opening,spec["aad_bytes"],spec["plaintext_bytes"])
            alternate=execute(old.data,code,old.relative,opening,spec["aad_bytes"],spec["plaintext_bytes"],16)
            if observed!=alternate:
                raise ValueError("detached caller changed at the other ABI stack alignment")
            if (any(observed[k]!=spec[k] for k in ("single_calls","group_calls"))
                    or observed["finalizers"]!=1 or observed["stream_calls"]!=int(not opening)):
                raise ValueError("different dispatch to accounted kernels")
            # The constructor was accounted before the detached method's entry.
            cost=observed["caller_instructions"]+spec["updates"]+spec["finalizer"]
            if opening:
                continuation=stream["service"]["detached_open_after_auth_branch"]
                observed["match_excluding_libc"]=cost+177+continuation["match"][payload]
                observed["mismatch_excluding_libc"]=cost+177+continuation["mismatch"]
            else:
                observed["seal_excluding_libc"]=cost+stream["costs"][payload]["user_instructions"]
            row["open" if opening else "seal"]=observed
        result["widths"][payload]=row
    native_trace(old,result["widths"])
    functions={tuple(call[:2]) for item in result["widths"].values() for arm in item.values() for call in arm["libc"]}
    functions.add(("memcpy",520))  # constructor before detached entry
    result["service"]["libc_cost"]=musl_calls(Image(service),functions)
    for item in result["widths"].values():
        for arm in item.values():
            instructions,repetitions=0,0
            for fn,n,alignment in arm["libc"]:
                costs=result["service"]["libc_cost"][f"{fn}_{n}"]
                if fn=="memcpy":
                    costs=costs["by_destination_mod_8"][alignment]
                    repetitions+=costs["rep_qwords"]
                instructions+=costs["instructions"]
            arm["service_rep_qwords"]=repetitions
            for k in tuple(arm):
                if k.endswith("_excluding_libc"):
                    arm[k.removesuffix("_excluding_libc")+"_including_service_libc"]=arm[k]+instructions
    from compare_response_decoder import Image as Enrolled
    from check_tokenizer_libc import check as check_libc
    copy_routes,fill_routes=check_libc(Enrolled(client,pins()["client"]))
    result["client"]["content_independent_libc_routes"]={"memcpy":copy_routes,"memset":fill_routes}
    altered=bytearray(old.data)
    if altered[0x539b1:0x539b3]!=bytes.fromhex("0f86"):
        raise ValueError("unexpected detached length guard")
    altered[0x539b2]=0x87
    try:
        execute(bytes(altered),code,old.relative,True,0,30)
    except ValueError as error:
        if not str(error).startswith("detached caller outside transferred code"):
            raise
    else:
        raise ValueError("accepted a reversed authentication input guard")
    result["inputs_sha256"]=inputs()
    return result


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("old_service","old_client","service","client"):
        p.add_argument(name,type=Path)
    print(json.dumps(check(**vars(p.parse_args())),indent=2))
