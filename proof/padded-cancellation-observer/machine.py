"""Exercise the linked ARM64 poll callback and audit its actual Linux ppoll calls."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import select
import socket
import struct
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
LEGACY=HERE.parent/"model-decoder"
BUILD=HERE.parent/"padded-arm64"
FIXTURE=LEGACY/"cancellation_poll.S"
LAYOUT=LEGACY/"generation-emission-layout.json"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def loads(data):
    phoff=struct.unpack_from("<Q",data,32)[0]
    width,count=struct.unpack_from("<HH",data,54)
    for index in range(count):
        kind,flags,offset,addr,_,size,mem,_=struct.unpack_from("<II6Q",data,phoff+index*width)
        if kind==1:
            yield addr,(flags,data[offset:offset+size],mem)


def symbols(elf):
    found={}
    for line in subprocess.check_output(["nm","-S","-C",elf],text=True).splitlines():
        p=line.split(maxsplit=3)
        if len(p)==4 and p[2].lower()=="t":
            found[p[3]]=(int(p[0],16),int(p[1],16))
    return found


def callback(elf,data):
    syms=symbols(elf)
    name,=[s for s in syms if "nitro_service::run::{closure#" in s and "FnMut<()>>::call_mut" in s]
    pc,width=syms[name]
    layout=json.loads(LAYOUT.read_bytes())["poll_cancel"]
    require(width==layout["bytes"]==80,"callback size")
    start,(flags,blob,_)=next((a,v) for a,v in loads(data) if v[0]==5 and a<=pc<pc+width<=a+len(v[1]))
    body=blob[pc-start:pc-start+width]
    branch=struct.unpack_from("<I",body,44)[0]
    displacement=((branch&0x03ffffff)^0x02000000)-0x02000000
    require(branch>>26==0b100101 and pc+44+4*displacement==syms["poll"][0],"callback call target")
    # Relocate just the BL immediate back into the independently qualified original layout.
    verified=bytearray(body)
    old_call=int(layout["pc"],16)+44
    struct.pack_into("<I",verified,44,0x94000000|((0xb89f0c-old_call)//4))
    require(sha(verified)==layout["sha256"],"callback differs outside the proved call relocation")
    return pc,{"callback_pc":hex(pc),"callback_sha256":sha(body),"linked_poll_pc":hex(syms["poll"][0]),
               "relocated_prior_callback_sha256":sha(verified)}


def runner(work,data,pc):
    # Keep each original load segment at its linked address; only the harness supplies a new entry.
    src=FIXTURE.read_text()
    segments=dict(loads(data));headers=[];sections=[]
    for i,(addr,(flags,blob,mem)) in enumerate(segments.items()):
        name=f"segment{i}";(work/name).write_bytes(blob)
        perm={4:"a",5:"ax",6:"aw"}[flags]
        src+=f'\n.section .{name},"{perm}"\n.incbin "{name}"\n'
        if mem>len(blob):
            src+=f".space {mem-len(blob)}\n"
        headers.append(f"{name} PT_LOAD FLAGS({flags});")
        sections.append(f".{name} {addr:#x} : {{ *(.{name}) }} :{name}")
    (work/"main.S").write_text(src)
    (work/"main.ld").write_text("ENTRY(_start)\npoll_cancel = "+hex(pc)+";\nPHDRS {\n"+"\n".join(headers)+
        "\nrunner PT_LOAD FLAGS(5);\n}\nSECTIONS {\n"+"\n".join(sections)+"\n.runner 0xe00000 : { *(.text) } :runner\n}")
    subprocess.run(["as","-o","main.o","main.S"],cwd=work,check=True)
    subprocess.run(["ld.bfd","-T","main.ld","-o","runner","main.o"],cwd=work,check=True)
    exe=work/"runner";images=dict(loads(exe.read_bytes()))
    for addr,(flags,blob,mem) in segments.items():
        require(images[addr]==(flags,blob.ljust(mem,b"\0"),mem),"linked segment changed")
    return exe


def exercise(exe,work,direct):
    cases=["idle","readable","half_closed","closed","ignored","invalid"]
    answers=[]
    trace=work/("direct.trace" if direct else "checked.trace")
    left,right=socket.socketpair()
    right_fd=right.fileno()
    with left,right,subprocess.Popen(["strace","-qq","-e","trace=ppoll","-o",trace,exe],stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,stderr=subprocess.PIPE,pass_fds=(right.fileno(),)) as proc:
        try:
            proc.stdin.write(bytes([direct]))
            for index,label in enumerate(cases):
                if label=="readable":left.sendall(b"x")
                if label=="half_closed":left.shutdown(socket.SHUT_WR)
                if label=="closed":left.close()
                fd={"ignored":-1,"invalid":0x7fffffff}.get(label,right.fileno())
                proc.stdin.write(struct.pack("<i",fd));proc.stdin.flush()
                require(select.select([proc.stdout],[],[],10)[0],"runner timeout")
                result=proc.stdout.read(1);require(len(result)==1,"runner terminated early")
                answers.append(result[0])
            out,err=proc.communicate(timeout=10)
            require(proc.returncode==0 and not out,"runner failure "+err.decode(errors="replace"))
        finally:
            if proc.poll() is None:proc.kill();proc.wait()
    require(answers==[0,0,1,1,0,1],"callback verdicts")
    lines=trace.read_text().splitlines()
    require(len(lines)==6,"unexpected poll count")
    rows=[]
    for j,(label,line) in enumerate(zip(cases,lines)):
        m=re.fullmatch(r"ppoll\(\[\{fd=(-?\d+)(?:, events=POLLRDHUP)?\}\], 1, \{tv_sec=0, tv_nsec=0\}, NULL, 8\)\s+= ([01]) (.*)",line)
        require(m is not None,"unexpected ppoll ABI or return: "+line)
        fd,rc,detail=int(m[1]),int(m[2]),m[3]
        require(rc==[0,0,1,1,0,1][j],"unexpected readiness class")
        expected_fd={"ignored":-1,"invalid":0x7fffffff}.get(label,right_fd)
        require(fd==expected_fd,"poll on wrong descriptor")
        mask=0
        for name,bit in [("POLLRDHUP",0x2000),("POLLHUP",0x10),("POLLERR",8),("POLLNVAL",32)]:
            if name in detail:mask|=bit
        require(bool(mask)==bool(answers[j]),"kernel revents and actual callback disagree")
        rows.append({"ordinal":j,"case":label,"class":"zero" if rc==0 else "ready","cancel":bool(answers[j]),"revents_mask":mask})
    return rows


def inspect(elf,selected):
    data=elf.read_bytes();identity={"bytes":len(data),"sha256":sha(data)}
    reference=json.loads((BUILD/"evidence.json").read_bytes())["artifacts"]["nitro-service"]
    if selected:require(identity==reference,"ELF differs from selected unsigned padded service")
    require(data[:6]==b"\x7fELF\x02\x01" and struct.unpack_from("<HH",data,16)==(2,183),"expected fixed-address AArch64 ELF")
    pc,linked=callback(elf,data)
    with tempfile.TemporaryDirectory() as t:
        work=Path(t);exe=runner(work,data,pc)
        cases={mode:exercise(exe,work,mode=="direct") for mode in ["checked","direct"]}
    paths=[HERE/"machine.py",FIXTURE,LAYOUT,LEGACY/"check_cancellation_poll.py",LEGACY/"cancellation_poll_evidence.json",BUILD/"evidence.json"]
    return {"observed_elf":identity,"matches_selected_reference":identity==reference,"selected_reference":reference,
            "linked":linked,"cases":cases,"inputs_sha256":{str(p.relative_to(ROOT)):sha(p.read_bytes()) for p in paths}}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("elf",type=Path)
    args=cli.parse_args();print(json.dumps(inspect(args.elf,True),sort_keys=True,indent=2))
