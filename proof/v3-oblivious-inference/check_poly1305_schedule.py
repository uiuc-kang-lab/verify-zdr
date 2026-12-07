"""Transfer the prior AVX2 setup, accumulation, finalization and AEAD schedule to the enrolled ELFs."""
import argparse
from bisect import bisect_right
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile
import sys

from addressed_reference import digest
from canonical_candidate_profile import DIRECT_FRAME_RECIPIENT, supervised_evidence
from check_genuine_frame import DIRECT_CLIENT

PRIOR=Path(__file__).resolve().parent.parent/"padded-x86-nitro"


class Symbols:
    def __init__(self,path):
        self.entries={}
        self.addresses={}
        for row in subprocess.check_output(["nm","-SnC",path],text=True).splitlines():
            m=re.match(r"^([\da-f]+) ([\da-f]+) [tTidDbB] (.+)$",row)
            if m:
                pc,size,name=int(m[1],16),int(m[2],16),m[3]
                self.entries[pc]=size,name
                self.addresses.setdefault(name,set()).add(pc)
        self.exact={}
        for row in subprocess.check_output(["nm","-nC",path],text=True).splitlines():
            m=re.match(r"^([\da-f]+) [tTiIdDbB] (.+)$",row)
            if m:
                pc,name=int(m[1],16),m[2]
                self.exact.setdefault(pc,set()).add(name)
                self.addresses.setdefault(name,set()).add(pc)
        self.starts=sorted(self.entries)

    def counterpart(self,pc,other):
        matches={n for name in self.exact.get(pc,()) for n in other.addresses.get(name,())}
        if len(matches)==1:
            return matches.pop()
        start=self.starts[bisect_right(self.starts,pc)-1]
        size,name=self.entries[start]
        if not start<=pc<start+size:
            raise ValueError(f"unidentified code/data address {pc:x}")
        destinations=other.addresses.get(name,set())
        if len(destinations)!=1:
            raise ValueError(f"ambiguous mapping {pc:x}: {name}")
        return next(iter(destinations))+pc-start


def compare_schedule(old,new,regions,external):
    a,b=Symbols(old.path),Symbols(new.path)
    pending=list(regions)
    covered=set()
    tables=set()
    contracts=set()
    bindings={}
    def mapped(pc):
        return bindings[pc] if pc in bindings else a.counterpart(pc,b)

    def visit(target,dest):
        if target not in bindings and a.exact.get(target,set()) & b.exact.get(dest,set()):
            bindings[target]=dest
        if mapped(target)!=dest:
            raise ValueError(f"different Poly1305 target at {target:x}")
        if target in external:
            contracts.add(target)
        elif not any(lo<=target<hi for lo,hi in regions):
            width=old.sizes[target]
            if width!=new.sizes[dest]:
                raise ValueError(f"different helper width at {target:x}")
            pending.append((target,target+width))

    def displacement(pc,raw,asm):
        op,target=asm.split("#")
        target=int(target.split()[0],16)
        disp=struct.pack("<i",target-pc-len(raw))
        if raw.count(disp)!=1:
            raise ValueError("unexpected RIP displacement")
        return op.strip(),target,raw.replace(disp,b"\0"*4)

    total=0
    program={}
    while pending:
        lo,hi=pending.pop()
        if (lo,hi) in covered:
            continue
        covered.add((lo,hi))
        dest=mapped(lo)
        left,right=old.code(lo,hi),new.code(dest,dest+hi-lo)
        if len(left)!=len(right):
            raise ValueError(f"different Poly1305 routine shape {lo:x}")
        total+=len(left)
        for (pc,raw,asm),(q,actual,other) in zip(left,right):
            program[pc]=(pc+len(raw),asm)
            if pc-lo!=q-dest or len(raw)!=len(actual):
                raise ValueError(f"different instruction boundary at {pc:x}")
            if "rip" in asm:
                op,target,first=displacement(pc,raw,asm)
                _,address,second=displacement(q,actual,other)
                if first!=second:
                    raise ValueError(f"different RIP instruction at {pc:x}")
                if target in old.relative or target in old.irelative:
                    reloc,paired=(old.relative,new.relative) if target in old.relative else (old.irelative,new.irelative)
                    target,destination=reloc[target],paired[address]
                    if raw[:2]==b"\xff\x15" or target in old.sizes:
                        visit(target,destination)
                    elif mapped(target)!=destination:
                        raise ValueError("different relocated CPU flag")
                elif op.startswith("lea "):
                    if target in old.sizes:
                        visit(target,address)
                    elif mapped(target)!=address:
                        raise ValueError("different directly addressed CPU flag")
                else:
                    width=re.search(r"\b(YMMWORD|XMMWORD|QWORD|DWORD) PTR \[rip",op)
                    if not width or not op.startswith("v"):
                        raise ValueError(f"unexpected Poly1305 literal at {pc:x}")
                    size={"YMMWORD":32,"XMMWORD":16,"QWORD":8,"DWORD":4}[width[1]]
                    if old.load(target,size,4)!=new.load(address,size,4) or ("vmovdqa" in op and target%size!=address%size):
                        raise ValueError("different Poly1305 constant or alignment")
                    tables.add((target,size))
            elif re.match(r"^(?:j\w+|call)\s+[0-9a-f]+\s",asm):
                target=int(asm.split()[1],16)
                alt=int(other.split()[1],16)
                if asm.startswith("call"):
                    visit(target,alt)
                if asm.split()[0]!=other.split()[0] or alt!=(dest+target-lo if lo<=target<hi else mapped(target)):
                    raise ValueError(f"different Poly1305 control transfer at {pc:x}")
                width=1 if len(raw)==2 else 4
                if raw[:-width]!=actual[:-width]:
                    raise ValueError("different branch encoding")
            elif raw!=actual:
                raise ValueError(f"different Poly1305 instruction at {pc:x}")
    return dict(regions=len(covered),instructions=total,literal_operands=len(tables),external_calls=len(contracts)),program


def backend_count(program,entry,*,prior=False,buffered=0):
    # These are the public dispatch and buffer invariants proved by the
    # baseline key preparation, group induction and finalizer-tail proofs.
    # AEAD padding uses a full zero-padded block, never a partial marker.
    pc,stack,steps,copy_sizes=entry,[],0,[]
    while steps<10_000:
        nxt,asm=program[pc]
        op,*parts=asm.split()
        steps+=1
        if op=="ret":
            if not stack:
                return steps,copy_sizes
            nxt=stack.pop()
        elif op=="call":
            if parts[0]=="r15":
                target=0x57a90
            elif parts[0]=="r12":
                target=0x578d0
            elif parts[0]=="QWORD":
                if pc==0x57676:
                    # The static baseline and GNU client use different libc
                    # implementations. Count the call, retain its public extent.
                    if program[0x57671]!=(pc,"mov    edx,0x208"):
                        raise ValueError("different constructor copy extent")
                    copy_sizes.append(520)
                    pc=nxt
                    continue
                if pc!=0x56ffc:
                    raise ValueError(f"unexpected indirect backend call {pc:x}")
                target=0x57a90
            else:
                target=int(parts[0],16)
            stack.append(nxt)
            nxt=target
        elif op=="jmp":
            nxt=int(parts[0],16)
        elif op.startswith("j"):
            # Finalization subtracts two full slots after absorbing a pair.
            # The single-full branch later consumes exactly the leftover slot.
            conditions={
                0x56f0f:True,                           # cached AVX2 constructor
                0x551f6:True, 0x55228:buffered>=4, 0x5524a:buffered>=3,
                0x552ec:not prior,                      # buffered group
                0x557ab:False, 0x557b9:buffered!=0, 0x5583e:not prior,
                0x55d11:buffered>=4, 0x55d4d:not prior, 0x55f73:buffered<=1,
                0x55fe9:buffered<2, 0x562d5:buffered!=1, 0x5631c:buffered!=1,
                0x56360:not prior, 0x56509:False, 0x56517:True,
                0x568d7:True, 0x5691d:prior,
            }
            if pc not in conditions:
                raise ValueError(f"unclassified backend branch {pc:x}")
            if conditions[pc]:
                nxt=int(parts[0],16)
        elif pc==0x562c6:
            if asm!="add    rax,0xfffffffffffffffe" or buffered<2:
                raise ValueError("invalid buffered pair reduction")
            buffered-=2
        pc=nxt
    raise ValueError("Poly1305 backend trace exceeded its bound")


def backend_schedule(program):
    from replay_session import NAMES, WIDTHS
    widths=dict(zip(NAMES,WIDTHS))
    def record(aad,body):
        setup,copies=backend_count(program,0x56ee0)
        prior,buffered=False,0
        updates=0
        groups,singles=0,0
        def single():
            nonlocal prior,buffered,updates,singles
            cost,extra=backend_count(program,0x551e0,prior=prior,buffered=buffered)
            if extra:
                raise ValueError("unexpected copy during block update")
            updates+=cost
            singles+=1
            buffered+=1
            if buffered==4:
                prior,buffered=True,0
        for n in (aad,body):
            for _ in range(n//64):
                if buffered:
                    for _ in range(4):
                        single()
                else:
                    cost,extra=backend_count(program,0x55790,prior=prior)
                    if extra:
                        raise ValueError("unexpected copy during parallel block update")
                    groups+=1
                    updates+=cost
                    prior=True
            for _ in range((n%64+15)//16):
                single()
        single()  # little-endian associated-data and body lengths
        final,extra=backend_count(program,0x55cf0,prior=prior,buffered=buffered)
        if extra:
            raise ValueError("unexpected copy during finalization")
        return dict(aad_bytes=aad,plaintext_bytes=body,constructor=setup,group_calls=groups,
                    single_calls=singles,updates=updates,finalizer=final,backend_user_instructions=setup+updates+final,
                    external_constructor_copy_bytes=copies)
    cases={}
    for name in ("first","second","request","response"):
        lo,hi=widths[name]
        if lo!=hi:
            raise ValueError("variable Noise record width")
        cases[name]=record(32,lo-32-16) if name in ("first","second") else record(0,lo-16)
    return cases

def continuation(image):
    symbols=Symbols(image.path)
    starts=[pc for pc,(_,name) in symbols.entries.items() if name.endswith("::decrypt_in_place_detached")]
    start,=starts
    if image.load(start+0x758,2,5)!=bytes.fromhex("741c"):
        raise ValueError("different authentication branch")
    good=start+0x75a
    join=start+0x776
    rows=image.code(good,join)
    # The authenticated path applies the stream to exactly the saved buffer
    # and public length, then rejoins the same operand-independent cleanup.
    normalized=[re.sub(r"\s+"," ",asm.split(" <")[0]) for _,_,asm in rows]
    if (normalized[:4]!=["lea rdi,[rbx+0x240]","mov rsi,QWORD PTR [rsp+0x20]",
                         "mov rdx,QWORD PTR [rsp+0x28]","mov r14d,eax"]
            or len(rows)!=6 or not normalized[4].startswith("call ") or normalized[5]!="mov eax,r14d"):
        raise ValueError("different authenticated stream continuation")
    target=int(normalized[4].split()[1],16)
    if not any(name.endswith("as cipher::stream::StreamCipher>::apply_keystream")
               for name in symbols.exact[target]):
        raise ValueError("different authenticated stream target")
    body=image.code(join,start+image.sizes[start])
    epilogue=["lea rsp,[rbp-0x28]","pop rbx","pop r12","pop r13","pop r14","pop r15","pop rbp","ret"]
    wiped=set()
    for _,_,asm in body[:-len(epilogue)]:
        m=re.fullmatch(r"mov\s+(BYTE|DWORD) PTR \[rbx\+0x(\w+)\],0x0",asm)
        if not m:
            raise ValueError("unexpected authentication cleanup")
        offset=int(m[2],16)
        wiped.update(range(offset,offset+(1 if m[1]=="BYTE" else 4)))
    if [re.sub(r"\s+"," ",asm) for _,_,asm in body[-len(epilogue):]]!=epilogue or not wiped:
        raise ValueError("different authentication return")
    return dict(after_mismatch=len(body),after_match_excluding_stream_callee=len(rows)+len(body),
                zeroed_bytes=len(wiped))


def trace_backend(baseline,expected):
    source=Path(__file__).with_name("poly1305_backend_trace.c")
    with tempfile.TemporaryDirectory() as directory:
        program=Path(directory)/"trace"
        subprocess.run(["cc","-O2","-Wall","-Wextra","-Werror",source,"-o",program],check=True)
        inputs="".join(f'{row["group_calls"]} {row["single_calls"]}\n' for row in expected.values())+"0 0\n"
        observed=subprocess.check_output([program,baseline],input=inputs*2,text=True).splitlines()
        paths=[f'{row["constructor"]} {row["updates"]} {row["finalizer"]}' for row in expected.values()]
        if observed!=2*paths:
            raise ValueError("native steps differ from public backend schedule")


def inputs():
    local=Path(__file__).resolve()
    prior=PRIOR/"native-poly1305-evidence.json"
    measured=json.loads(prior.read_bytes())
    receipts=[PRIOR/name for name in ("native_poly1305.py","native_client_session.py","native_request_seal.py")]
    for kind in measured["service_receipts_sha256"]:
        receipt=PRIOR/("aead-inputs-evidence.json" if kind=="aead-inputs" else f"poly1305-{kind}-evidence.json")
        receipts.append(receipt)
        receipts.extend(PRIOR/src for src in json.loads(receipt.read_bytes())["inputs_sha256"])
    return {str(p.relative_to(local.parent.parent)):digest(p) for p in
            (local,local.with_name("poly1305_backend_trace.c"),prior,*receipts)}


def check_enrolled(path,role):
    evidence=json.loads(Path(__file__).with_name("poly1305-schedule-evidence.json").read_bytes())
    pin={"client":DIRECT_CLIENT,"service":supervised_evidence(DIRECT_FRAME_RECIPIENT)["service"]["sha256"]}[role]
    if (evidence["inputs_sha256"]!=inputs() or digest(path)!=pin or evidence[role]["sha256"]!=pin
            or evidence[role]["regions"]!=50 or evidence[role]["instructions"]!=2536):
        raise ValueError("different enrolled Poly1305 schedule")

def check(baseline_service,baseline_client,service,client):
    sys.path.append(str(PRIOR))
    from native_poly1305 import Image, REGIONS, main as verify_prior_client
    prior=json.loads((PRIOR/"native-poly1305-evidence.json").read_bytes())
    if digest(service)!=supervised_evidence(DIRECT_FRAME_RECIPIENT)["service"]["sha256"] or digest(client)!=DIRECT_CLIENT:
        raise ValueError("different enrolled AEAD binary")
    if verify_prior_client(baseline_service,baseline_client)!=prior:
        raise ValueError("different baseline Poly1305 proof")
    result={}
    for role,old,path,regions,external in (
            ("service",baseline_service,service,[(a,b) for a,b,_ in REGIONS],{0x54c80,0x56ed0,0xa8023,0xa807a}),
            ("client",baseline_client,client,[(c,c+b-a) for a,b,c in REGIONS],{0x460f10,0x4637d0,0x5040c0,0x504a60})):
        result[role],program=compare_schedule(Image(old),Image(path),regions,external)
        result[role]["sha256"]=digest(path)
        result[role]["authentication_continuation"]=continuation(Image(path))
        if role=="service":
            service_program=program
        # Mutate a backend branch after both outer ELF identities were checked.
        addr=Symbols(old).counterpart(0x5524a if role=="service" else 0x461aea,Symbols(path))
        native=Image(path)
        with tempfile.TemporaryDirectory() as temp:
            at=native.offset(addr,1,5)
            changed=bytearray(native.data)
            if changed[at]!=0x73:
                raise ValueError("unexpected buffered-group branch")
            changed[at]=0x72
            mutant=Path(temp)/"elf"
            mutant.write_bytes(changed)
            try:
                compare_schedule(Image(old),Image(mutant),regions,external)
            except ValueError as exc:
                if "control transfer" not in str(exc):
                    raise
            else:
                raise ValueError("accepted wrong buffered-group branch")
    result["backend"]=backend_schedule(service_program)
    trace_backend(baseline_service,result["backend"])
    result["inputs_sha256"]=inputs()
    return result


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("baseline_service","baseline_client","service","client"):
        p.add_argument(name,type=Path)
    args=p.parse_args()
    print(json.dumps(check(**vars(args)),indent=2))
