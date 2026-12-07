"""Follow the private ingress origin's validated notification through the two process waits."""
import argparse
from hashlib import sha256
from pathlib import Path
from check_child_start import native_row
from check_private_ingress_abi import ORIGIN
from check_recipient_completion_order import output,require
from check_recipient_slot_count import Image,Machine,substitute
from check_worker_response_return import store

START,STAGE,ERROR=0x1a7664,0x1a5c40,0x1a76ea
STACK=0x60004000
CLOCK,POLL,REAP=0x61000000,0x61000010,0x49d2f0
CUTOFF=213_000_000_000
OBSERVED=CUTOFF+100_000_000
LIMIT=243_000_000_000


def replay(image,marker=None,mismatch=False,clock_step=1000,revents=1):
    m=Machine(b"")
    m.setreg("rsp",STACK)
    m.setreg("r12",LIMIT)
    m.setreg("r14",0x62000100)
    wr=[(STACK-0x1000,STACK+0x400)]
    rd=list(wr)
    for slot,target in ((0x53c7c0,CLOCK),(0x53c8f8,POLL),(0x53c898,REAP)):
        m.put(slot,8,target)
        rd.append((slot,slot+8))
    m.put(STACK+0x28,8,3_000_000_000)
    m.put(STACK+0xe8,8,CUTOFF)
    m.put(STACK+0x18,8,0x62000200)
    m.put(STACK+0x10,4,18)
    m.put(STACK+0x290,1,0)
    bit=(m.arbitrary(STACK+0x291)&m.a.bv(1,8)) if marker is None else m.a.bv(marker,8)
    m.assign(STACK+0x291,bit)
    for off,pidfd in ((0x90,15),(0x70,16)):
        m.put(STACK+off+0x1c,4,pidfd)
    rows=[]
    waits=[]
    ready=[]
    ticks=[]
    pc=START
    while pc not in (STAGE,ERROR):
        require(len(rows)<512,"unexpected post-notice control")
        rows.append(native_row(m,image.load(pc,15,5),pc,rd,wr))
        pc=m.get("rip")
        if pc==CLOCK:
            dest=m.get("rsi")
            require(m.get("edi")==1 and STACK-0x1000<=dest<=STACK-16,"different monotonic clock")
            stamp=OBSERVED+len(ticks)*clock_step
            ticks.append(stamp)
            m.put(dest,8,stamp//10**9);m.put(dest+8,8,stamp%10**9)
            result=0
        elif pc==POLL:
            fd,t=m.get("rdi"),m.get("rdx")
            require(m.get("esi")==1 and m.get("rcx")==0 and m.fixed(m.mem(fd+4,4))==1
                    and m.fixed(m.mem(t,8))*10**9+m.fixed(m.mem(t+8,8))==LIMIT-ticks[-1],"different pidfd poll")
            ready.append(m.fixed(m.mem(fd,4)))
            m.put(fd+6,2,revents)
            result=1
        elif pc==REAP:
            out,child=m.get("rdi"),m.get("rsi")
            require(out==STACK+0x290 and len(waits)<2
                    and child==STACK+(0x90,0x70)[len(waits)],"different child reaped")
            waits.append(child)
            status=m.a.bv(0,32)
            if len(waits)==2:
                matching=m.a.ite(bit==m.a.bv(1,8),m.a.bv(0,32),m.a.bv(65<<8,32))
                status=matching ^ m.a.bv((65<<8) if mismatch else 0,32)
            m.put(out,4,0);store(m,out+4,status)
            result=out
        else:
            continue
        pc=m.ret()
        for r in ("rdi","rsi","rdx","rcx","r8","r9","r10","r11","cf","of","zf","sf","af","pf"):
            m.cpu.symbolizeRegister(getattr(m.r,r))
        m.setreg("rax",result)
    require(len(waits)==2 and ready==[15,16],"different reaped endpoint")
    if mismatch:
        require(pc==ERROR,"accepted discordant gate status")
    else:
        require(pc==STAGE and len(ticks)==4,"did not reach slot stage")
        m.require(m.cpu.getRegisterAst(m.r.r8d)==m.a.zx(24,bit),"different marker at slot stage")
        require([m.get(r) for r in ("rdi","rsi","rdx","ecx","r9")]==
                [STACK+0x290,0x62000100,0x62000200,18,CUTOFF],"different slot stage arguments")
        sp=m.get("rsp")
        require(m.fixed(m.mem(sp+8,8))==OBSERVED and m.fixed(m.mem(sp+16,8))==LIMIT,
                "different observation or cutoff limit")
    return rows


def ordinal_table(rows):
    from check_worker_transport_table import ordinal_lines
    visits,lines=ordinal_lines(rows,Path(__file__).name)
    lines[0]="//! Native ordinals from both accepted private-origin notice markers."
    require(visits[0x1a77d7]==[256] and len(visits[0x1a6119])==2,"different staging or poll sites")
    lines+=["        _=>Seq::empty(),","    }","}","pub proof fn boundaries()",
            "    ensures sites(0x1a77d7)==seq![256int],","{}","}",""]
    return "\n".join(lines)


def check(path):
    image=Image(path)
    require(sha256(image.data).hexdigest()==ORIGIN and image.relative[0x53c898]==REAP,"wrong origin or child wait")
    imports=output("objdump","-R",path)
    for expected in ("000000000053c7c0 R_X86_64_GLOB_DAT  clock_gettime@","000000000053c8f8 R_X86_64_GLOB_DAT  ppoll@"):
        require(expected in imports,"different imported clock or poll")
    rows=replay(image)
    require(ordinal_table(rows)==Path(__file__).with_name("private_notice_pcs.rs").read_text(),
            "different post-notice ordinal table")
    require(rows==replay(image,0)==replay(image,1),"notification changed instructions or memory accesses")
    require(rows==replay(image,clock_step=1_000_000,revents=17),"clock or pidfd hangup changed stage path")
    rejected=replay(image,mismatch=True)
    require((len(rows),len(rejected))==(256,212),"different post-notice stage counts")
    print("accepted",len(rows),"mismatched gate",len(rejected),flush=True)
    altered=substitute(image,0x1a778a,bytes.fromhex("0f44d1"),bytes.fromhex("0f45d1"))
    try:
        replay(altered,1)
    except ValueError as err:
        require(str(err)=="did not reach slot stage","unexpected gate control failure")
    else:
        raise ValueError("altered gate comparison accepted")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("origin",type=Path)
    check(cli.parse_args().origin)
