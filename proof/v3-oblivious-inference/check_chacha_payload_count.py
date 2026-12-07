"""Count the enrolled AVX2 payload stream, including the successful authentication continuation."""
import argparse
import json
from pathlib import Path
import sys

from addressed_reference import digest
from canonical_candidate_profile import DIRECT_FRAME_RECIPIENT, supervised_evidence
from check_genuine_frame import DIRECT_CLIENT
from check_poly1305_schedule import compare_schedule, PRIOR
from check_chacha_count import check as check_kernels, VECTOR
from compare_response_decoder import Image as Enrolled


def selected_ranges(image,pcs,entries):
    regions=[]
    for start,dest in entries.items():
        if start not in (0x54c80,0x52da0,0x52c40,0x53550,0x53760):
            continue
        for pc,raw,_ in image.code(start,start+image.sizes[start]):
            if pc in pcs:
                point=dest+pc-start
                if regions and regions[-1][1]==point:
                    regions[-1]=(regions[-1][0],point+len(raw))
                else:
                    regions.append((point,point+len(raw)))
    return regions


def core_cost(raw,program,single,nblocks):
    # The existing native audit exhausts the scalar instruction stream and
    # excludes vector flags and indexed accesses. Replay the scalar projection,
    # introducing fresh arbitrary bits for the sole SIMD-to-GPR transfer.
    from chacha_block import Machine,STACK,STATE,OUTPUT
    m=Machine(raw)
    for name in ("rax","rbx","rbp","rcx","rdx","rsi","rdi",*(f"r{i}" for i in range(8,16))):
        m.cpu.symbolizeRegister(getattr(m.r,name))
    end,desc=0x60000000,0x61000000
    m.setreg("rsp",STACK)
    m.put(STACK,8,end)
    m.setreg("rdi",STATE)
    m.setreg("rsi",OUTPUT if single else desc)
    for off,v in ((0,OUTPUT),(8,OUTPUT),(16,nblocks)):
        m.put(desc+off,8,v)
    pc=0x52c40 if single else 0x52da0
    for count in range(1,20000):
        nxt,asm=program[pc]
        op=asm.split()[0]
        if op in VECTOR:
            if op=="vmovd" and asm.split()[1].startswith("eax,"):
                m.cpu.symbolizeRegister(m.r.rax)
            pc=nxt
        else:
            pc=m.step(pc)
        if pc==end:
            return count
    raise ValueError("nonterminating AVX2 scalar trace")


def pins():
    return {"service":supervised_evidence(DIRECT_FRAME_RECIPIENT)["service"]["sha256"],"client":DIRECT_CLIENT}


def inputs():
    local=Path(__file__).resolve()
    files=[local,local.with_name("check_poly1305_schedule.py"),local.with_name("check_chacha_count.py"),
           local.with_name("poly1305-schedule-evidence.json")]
    for name in ("native_chacha.py","native_poly1305.py","chacha_block.py","chacha_bulk.py",
                 "chacha_payload.py","entropy.py","native-chacha-evidence.json"):
        files.append(PRIOR/name)
    return {str(p.relative_to(PRIOR.parent)):digest(p) for p in files}


def check(old_service,old_client,service,client):
    sys.path.append(str(PRIOR))
    from native_poly1305 import Image
    from native_chacha import ENTRIES,proof_fetches,compare
    from chacha_payload import wrapper
    prior=json.loads((PRIOR/"native-chacha-evidence.json").read_bytes())
    if (digest(old_service)!=prior["service_sha256"] or digest(old_client)!=prior["client_sha256"]
            or digest(PRIOR/"native_chacha.py")!=prior["checker_sha256"]):
        raise ValueError("different prior stream proof")
    old=Image(old_service)
    fetch=proof_fetches(old)
    equal=compare(old,Image(old_client),fetch)
    if any(prior[k]!=v for k,v in equal.items()):
        raise ValueError("different baseline stream checker result")
    result={}
    for role,before,path,entries in (("service",old_service,service,{a:a for a in ENTRIES}),
                                     ("client",old_client,client,ENTRIES)):
        check_kernels(Enrolled(path,pins()[role]))
        regions=selected_ranges(old,fetch,entries)
        result[role],program=compare_schedule(Image(before),Image(path),regions,set())
        if role=="service":
            service_program=program
        result[role]["sha256"]=pins()[role]
    widths={"handshake":(0,1),"request":(1065,1),"response":(30,1),"auth_key":(32,0)}
    from replay_session import WIDTHS,NAMES
    packets=dict(zip(NAMES,WIDTHS))
    for name in ("request","response"):
        if packets[name]!=(widths[name][0]+16,)*2:
            raise ValueError("different public transport width")
    costs={}
    for name,(n,counter) in widths.items():
        blocks,tail=divmod(n,64)
        shell=wrapper(old.data,tail,counter)
        bulk=core_cost(old.data,service_program,False,blocks)
        partial=core_cost(old.data,service_program,True,1) if tail else 0
        costs[name]=dict(bytes=n,stream_wrapper=shell,full_block_kernel=bulk,
                         last_block_kernel=partial,user_instructions=shell+bulk+partial)
    from check_poly1305_schedule import check_enrolled as check_backend
    backend=json.loads(Path(__file__).with_name("poly1305-schedule-evidence.json").read_bytes())
    for role,path in (("service",service),("client",client)):
        check_backend(path,role)
        restore=backend[role]["authentication_continuation"]
        result[role]["detached_open_after_auth_branch"]={
            "mismatch":restore["after_mismatch"],
            "match":{name:costs[name]["user_instructions"]+restore["after_match_excluding_stream_callee"]
                     for name in ("handshake","request","response")}}
    result.update(costs=costs,inputs_sha256=inputs())
    return result


def check_enrolled(path,role):
    evidence=json.loads(Path(__file__).with_name("chacha-payload-count-evidence.json").read_bytes())
    if (digest(path)!=pins()[role] or evidence[role]["sha256"]!=pins()[role]
            or evidence["inputs_sha256"]!=inputs() or evidence[role]["instructions"]!=565):
        raise ValueError("different enrolled ChaCha stream evidence")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("old_service","old_client","service","client"):
        p.add_argument(name,type=Path)
    print(json.dumps(check(**vars(p.parse_args())),indent=2))
