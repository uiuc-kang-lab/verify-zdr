"""Exclusive genuine_request PC sequences after a truncated stdin record and normal cleanup."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct

from check_genuine_request_count import ENTRY, FRAME, CALLS, arbitrary, require
from check_genuine_frame import DIRECT_CLIENT
from check_genuine_request_count import qualify as success_replay, certificate as success_certificate
from check_genuine_eof_table import table, READ, AFTER_READ
from check_preloaded_read_count import program, trace, Image as Client
from check_recipient_slot_count import END, Image, OUTPUT, STACK, STATE, machine, prove, step, substitute

EOF_VALUE = 0xe39d68
VTABLE = 0xe399c0
COMMON = {
    **{off:target for off,(_,target) in CALLS.items() if off<=0x118},
    0x133:0xde8840, 0x13e:0xa7ed70, 0x552:0xde8840, 0x598:0xa77e70, 0x59f:0xde8840,
}
CERTIFICATES = {
    False: (1916,"54392f3d83d97174fcb9d05e26aa6d07dd662f730ce648393ba1f8d9ed7de74a"),
    True: (1927,"ab47e78bc30aa58b88c3d63e8905d21d59706704a095854c661f24ce68024eaa"),
}
BOX = 0xa84690
ALLOC_SHIM = 0xa846ad


def caller(image,wait_failed):
    m = machine(image,ENTRY,ENTRY+image.sizes[ENTRY])
    box_site, shim_site = (0x321,0x311) if wait_failed else (0x158,0x148)
    calls = {**COMMON,box_site:BOX,shim_site:ALLOC_SHIM}
    for slot,target in {**image.relative,**image.irelative}.items():
        if target in calls.values():
            m.put(slot,8,target)
    for reg,value in zip(("rdi","rsi","rdx","rcx","r8"),(STATE,9,STATE+0x100,0,0)):
        m.setreg(reg,value)
    # Permit every nonzero wait-error representation, including heap errors.
    raw = m.a.variable(m.cpu.newSymbolicVariable(64))
    error = m.a.ite(raw==m.a.bv(0,64),m.a.bv(1,64),raw)
    tagged = error if wait_failed else m.a.bv(EOF_VALUE,64)
    allowed = ((FRAME-8,STACK),(OUTPUT,OUTPUT+8))
    ptr = FRAME+0x138
    seq, seen = [], []
    pc = ENTRY
    while pc!=END:
        require(ENTRY<=pc<ENTRY+image.sizes[ENTRY] and len(seq)<5000,"escaped EOF path")
        off = pc-ENTRY
        seq.append(pc)
        pc = step(m,pc,allowed)
        if off not in calls:
            continue
        require(pc==calls[off],"changed EOF callee")
        seen.append(off)
        if off==0x32:
            require((m.get("rdi"),m.get("rsi"),m.get("rdx"))==(FRAME+0x54c,0,1052),"wrong initial fill")
            m.cpu.setConcreteMemoryAreaValue(FRAME+0x54c,bytes(1052))
        elif off in (0x40,0xd8):
            dest = ptr if off==0x40 else FRAME+0x30
            require(m.get("rdi")==dest,"wrong descriptor result")
            m.put(dest,4,0)
            m.put(dest+4,4,42 if off==0x40 else 43)
        elif off==0x118:
            require(m.get("rdi")==ptr and m.get("rsi")==FRAME+0x14,"wrong input call")
            # Overapproximate *all* remaining result bytes, including bytes
            # that could contain earlier stack contents from before the read.
            arbitrary(m,ptr,72)
            m.put(ptr,1,1)
            m.put(ptr+8,8,EOF_VALUE)
        elif off in (0x133,0x552,0x59f):
            require(m.get("rdi")=={0x133:43,0x552:42,0x59f:9}[off],"wrong fd close")
        elif off==0x13e:
            require(m.get("rdi")==FRAME+0x20,"wrong release wait")
        elif off==box_site:
            require(m.get("rdi")==8 and m.get("rsi")==8,"different error allocation")
        elif off==0x598:
            require(m.get("rdi")==STATE+0x100,"different session drop")
        pc = m.ret()
        if off==0x13e:
            if wait_failed:
                m.cpu.assignSymbolicExpressionToRegister(m.cpu.newSymbolicExpression(error),m.r.rax)
            else:
                m.setreg("rax",0)
        elif off==box_site:
            m.setreg("rax",OUTPUT)
    require(seen==[0x32,0x40,0xc0,0xd8,0x118,0x133,0x13e,shim_site,box_site,0x552,0x598,0x59f]
            and seq.count(ENTRY+0x560)==263 and m.get("rax")==OUTPUT and m.get("rdx")==VTABLE
            and m.get("rsp")==STACK+8,"different EOF cleanup or boxed return")
    prove(m,m.mem(OUTPUT,8),tagged)
    return seq


def reader_error(image):
    reader, drop = 0xa77b30, 0xa7e190
    m = machine(image,reader,drop+image.sizes[drop])
    m.setreg("rdi",OUTPUT)
    m.setreg("rsi",STATE)
    arbitrary(m,OUTPUT,72)
    seen, pc = [], reader
    while pc!=END:
        require((reader<=pc<reader+image.sizes[reader] or drop<=pc<drop+image.sizes[drop])
                and len(seen)<200,"escaped input error path")
        seen.append(pc)
        dest = step(m,pc,((STACK-128,STACK),(OUTPUT,OUTPUT+72)))
        if pc==0xa77b61:
            require(dest==0xa82990 and m.get("rdx")==65,"wrong read_exact demand")
            record = m.get("rsi")
            arbitrary(m,record,65)
            dest = m.ret()
            m.setreg("rax",EOF_VALUE)
        pc = dest
    require(seen.count(drop)==1 and m.fixed(m.mem(OUTPUT,1))==1 and
            m.fixed(m.mem(OUTPUT+8,8))==EOF_VALUE,"incorrect published EOF variant")
    require(all(m.fixed(m.mem(record+i))==0 for i in range(65)),"truncated input survived its drop")


def certificate(seq, failed):
    digest = sha256(b"".join(struct.pack("<Q",pc) for pc in seq)).hexdigest()
    require((len(seq),digest)==CERTIFICATES[failed],"different ordered EOF caller path")
    return {"exclusive_count":len(seq),"pc_sha256":digest}


def compose(caller_pcs,reader_frames,drop_pcs):
    require(caller_pcs.count(READ)==1 and caller_pcs[AFTER_READ-1]==READ
            and caller_pcs[AFTER_READ]==0xa7938d,"different caller continuation")
    require(reader_frames[0]==(0xa77b30,0xa7938d) and reader_frames[-1]==(0xa77b80,0xa7938d),
            "reader does not return to the calling site")
    frames = [(pc,END) for pc in caller_pcs]
    frames[AFTER_READ:AFTER_READ] = reader_frames
    selected = [(pc,ret) for pc,ret in frames if 0xa7e190<=pc<0xa7e294]
    require(selected==[(pc,0xa77b77) for pc in drop_pcs],"different reader drop ownership")
    require(not any(pc==0xa79568 or (pc in drop_pcs and ret==0xa7956d)
                    for pc,ret in frames),"caller performed record drop after EOF")
    return frames


def composed_costs(client,code,schedules):
    drop_pcs = sorted(pc for pc in code if 0xa7e190<=pc<0xa7e294)
    require(len(drop_pcs)==66 and code[drop_pcs[-1]][1]=="ret","different drop extent")
    def reader(chunks):
        frames = []
        outcomes = [(size,"Single",False) for size in [*chunks,0]]
        count = trace(client,code,outcomes,frames=frames,caller_return=0xa7938d)
        require(count==len(frames) and sum(pc==0xdb4ec5 for pc,_ in frames)==len(outcomes),
                "read attempts do not match syscall retirements")
        return frames
    for k in range(65):
        frames = reader([1]*k)
        if k:
            # Largest possible truncated record at the same number of
            # transfers. Its positive-width return cursors differ.
            require(reader([1]*(k-1)+[65-k])==frames,"different equal-chunk-count reader PCs")
        for failed,pcs in enumerate(schedules):
            joined = compose(pcs,frames,drop_pcs)
            require(len(joined)==(2096 if failed else 2085)+61*k,
                    "different composed truncated-read cost")
    # Change only the return owner of the first destructor instruction.
    # PCs, counts, and the other 65 destructor observations stay identical.
    altered = reader([])
    first = altered.index((drop_pcs[0],0xa77b77))
    altered[first] = (drop_pcs[0],0xa7956d)
    try:
        compose(schedules[0],altered,drop_pcs)
    except ValueError as exc:
        require("ownership" in str(exc),"wrong failed owner control")
    else:
        raise ValueError("accepted a reader drop attributed to the caller")
    return {"short_transfers_checked":[0,64],"reader_drop_instructions":len(drop_pcs),
            "immediate_eof_wait_ok":2085,"immediate_eof_wait_failed":2096,"per_short_transfer":61}


def check(path, write_table=None):
    image = Image(path)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different client ELF")
    client = Client(path,DIRECT_CLIENT)
    code = program(client)
    # Zero returned by File::read while a nonempty suffix remains selects
    # the static UnexpectedEof rather than dynamic OS-error processing.
    require(code[0xa82a33][1]=="je a82a9b" and
            code[0xa82a9b]==(0xa82aa2,"lea 0x3b72c6(%rip),%rdx") and
            0xa82aa2+0x3b72c6==EOF_VALUE,"different EOF representation")
    eof = (0,"Single",False)
    require(trace(client,code,[eof])==169 and all(trace(client,code,[(n,"Single",False),eof])==230
            for n in range(1,65)),"different truncated input fee")
    reader_error(image)
    schedules = [caller(image,failed) for failed in (False,True)]
    report = {"wait_ok":certificate(schedules[0],False),"wait_failed":certificate(schedules[1],True)}
    report["caller_plus_reader"] = composed_costs(client,code,schedules)
    success,_ = success_replay(image)
    success_certificate(success)
    generated = table(success,schedules)
    if write_table is None:
        require(generated==Path(__file__).with_name("genuine_eof_table.rs").read_text(),
                "Verus EOF table differs from native replay")
    # Changing a pre-read PC at equal cost must fail the cross-route join.
    altered = schedules[1].copy()
    altered[0],altered[1] = altered[1],altered[0]
    try:
        table(success,[schedules[0],altered])
    except ValueError:
        pass
    else:
        raise ValueError("accepted a changed native pre-read prefix")
    for site,before,after,verify in [
        (0xa77b6b,"48894308","48894310",reader_error),            # misplace EOF error word
        (0xa7938d,"80bc243801000001","80bc243901000001",lambda i:certificate(caller(i,False),False)),
        (0xa793da,"4c8938","4c8930",lambda i:certificate(caller(i,False),False)),  # box session instead of EOF
        (0xa793b6,"75b1","74b1",lambda i:certificate(caller(i,True),True)),    # discard release failure
    ]:
        changed = substitute(image,site,bytes.fromhex(before),bytes.fromhex(after))
        try:
            verify(changed)
        except ValueError:
            continue
        raise ValueError(f"accepted changed EOF path at {site:#x}")
    if write_table is not None:
        write_table.write_text(generated)
    return report


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client",type=Path)
    parser.add_argument("--write-table",type=Path,help="emit the verified Verus table for review")
    args=parser.parse_args()
    print(json.dumps(check(args.client,args.write_table),indent=2))
