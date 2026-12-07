"""Check the x86 service's pre-fork core-dump, signal and descriptor boundaries."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

from stream_route import BASE, HERE, STOP, SYSCALL, Machine, reach, reg, set_expr, variable
from worker_lifetime import SAVED, check_branch

SLOTS = {
    0x9b1930: 0xa4976, 0x9b1be0: 0xa291f, 0x9b1900: 0xa545f,
    0x9b1eb0: 0xa5381, 0x9b1d30: 0xa49fb, 0x9b1668: 0xa2733,
    0x9b1358: 0xa8b88, 0x9b1a40: 0xa8b2d, 0x9b1c40: 0xa24e3,
    0x9b1c58: 0x11890,
}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def syscall(m, pc, number):
    need(m.raw[pc:pc+2]==b'\x0f\x05' and m.get('rax')==number,
         'different syscall at '+hex(pc))


def return_any(m, frame, preserved):
    # Independently check all ABI return values at the caller after inspecting
    # the callee. This permits a call to fail regardless of the common route.
    for name,value in zip(SAVED,preserved):
        set_expr(m,name,value)
    m.setreg('rsp',frame)
    return m.ret()


def args(m, names, values, reason):
    need([m.get(r) for r in names.split()]==values,reason)


def exercise(raw, failure=None, spare=True, initialized=True, fallback=False):
    m=Machine(raw)
    for slot,target in SLOTS.items():
        m.put(slot,8,target)
    entry=BASE-8
    m.setreg('rsp',entry)
    m.put(entry,8,STOP)
    m.put(0x9b2b78,8,0x9ac2b8 if initialized else 0)
    saved=[variable(m,name,i+1) for i,name in enumerate(SAVED)]
    for i in range(176):
        m.arbitrary(entry-184+i)
    reach(m,0x14f00,0xa4976)
    call_frame=m.get('rsp')
    preserved=[reg(m,name) for name in SAVED]
    reach(m,0xa4976,0xa498f)
    syscall(m,0xa498f,302)
    args(m,'rdi rsi r10',[0,4,0],'different core-limit request')
    need(m.fixed(m.mem(m.get('rdx'),16))==0,'nonzero core limit')
    if fallback:
        m.setreg('rax',(1<<64)-38)
        reach(m,0xa4991,0xa87e5)
        callback=m.get('rdi')
        need(callback==0xa495b,'different legacy setrlimit callback')
        m.setreg('rdi',m.get('rsi'))
        reach(m,callback,0xa496e)
        syscall(m,0xa496e,160)
        need(m.get('rdi')==4 and m.fixed(m.mem(m.get('rsi'),16))==0,'different legacy core limit')

    def decision(pc, branch, bad, good, width=32, negative=False, inverted=False):
        reach(m,pc,branch)
        value=reg(m,'rax' if width==64 else 'eax')
        refused=m.a.bvslt(value,m.a.bv(0,width)) if negative else value!=0
        if inverted:
            check_branch(m,branch,m.a.lnot(refused),good,bad)
        else:
            check_branch(m,branch,refused,bad,good)
        return bad if failure==branch else good

    pc=decision(return_any(m,call_frame,preserved),0x14f1f,0x14fc8,0x14f25)
    if pc!=0x14fc8:
        reach(m,pc,0xa291f)
        reach(m,0xa291f,0xa296b)
        syscall(m,0xa296b,157)
        args(m,'rdi rsi rdx r10 r8',[4,0,0,0,0],'different dumpability request')
        pc=decision(return_any(m,call_frame,preserved),0x14f3d,0x14fc8,0x14f43)
    if pc!=0x14fc8:
        reach(m,pc,0xa545f)
        reach(m,0xa545f,0x14f94)
        reach(m,0x14f94,0xa5325)
        syscall(m,0xa5325,13)
        args(m,'rdi rdx r10',[17,0,8],'different child signal request')
        sa=m.get('rsi')
        need([m.fixed(m.mem(sa+i,8)) for i in (0,8,16,24)]==[0,0x4000000,0xa54c2,0],
             'different default SIGCHLD action')
        pc=decision(return_any(m,call_frame,preserved),0x14fa8,0x14fc8,0x14faa)
    if pc!=0x14fc8:
        reach(m,pc,0xa4a54)
        syscall(m,0xa4a54,436)
        args(m,'rdi rsi rdx',[3,0xffffffff,0],'different inherited descriptor range')
        pc=decision(return_any(m,call_frame,preserved),0x14fc6,0x14fc8,0x14ff3,64,inverted=True)
    if pc!=0x14fc8:
        reach(m,pc,SYSCALL)
        syscall(m,SYSCALL,2)
        path=m.get('rdi')
        need(raw[path:path+10]==b'/dev/null\0' and m.get('rsi')==0x88002,
             'different standard stream destination')
        pc=return_any(m,call_frame,preserved)
        fd=reg(m,'eax')
        pc=decision(pc,0x15009,0x14fc8,0x1500b,negative=True)
    if pc==0x14fc8:
        reach(m,pc,0xa24e3)
        pc=m.ret()
        if not initialized:
            reach(m,pc,0x11890)
            pc=m.ret()
    else:
        for target,branch,good in ((0,0x15019,0x1501b),(1,0x1502a,0x1502c),(2,0x1503b,0x1503d)):
            reach(m,pc,0xa8b88)
            preserved=[reg(m,name) for name in SAVED]
            reach(m,0xa8b88,0xa8b9b)
            syscall(m,0xa8b9b,33)
            m.require(reg(m,'rdi')==m.a.sx(32,fd),'duplicate used different open descriptor')
            need(m.get('rsi')==target,'different standard descriptor')
            # EBUSY retries the same dup2 with both original operands.
            m.cpu.symbolizeRegister(m.r.rax)
            result=reg(m,'eax')
            reach(m,0xa8b9d,0xa8ba0)
            check_branch(m,0xa8ba0,result==m.a.bv(0xfffffff0,32),0xa8b98,0xa8ba2)
            reach(m,0xa8b98,0xa8b9b)
            syscall(m,0xa8b9b,33)
            m.require(reg(m,'rdi')==m.a.sx(32,fd),'retry changed source descriptor')
            need(m.get('rsi')==target,'retry changed standard descriptor')
            pc=decision(return_any(m,call_frame,preserved),branch,0x15055,good,negative=True)
            if pc==0x15055:
                break
        if pc==0x15055:
            reach(m,pc,0xa24e3)
            pc=m.ret()
            if not initialized:
                reach(m,pc,0x11890)
                pc=m.ret()
            branch=0x15074 if initialized else 0x150b5
            reach(m,pc,branch)
            check_branch(m,branch,m.a.bvult(fd,m.a.bv(3,32)),0x14fe8,
                         0x1507a if initialized else 0x150bb)
            pc=0x1507a if spare else 0x14fe8
        else:
            reach(m,pc,0x15040)
            check_branch(m,0x15040,m.a.bvule(fd,m.a.bv(2,32)),0x1504a,0x15042)
            pc=0x15042 if spare else 0x1504a
        if spare:
            reach(m,pc,SYSCALL)
            syscall(m,SYSCALL,3)
            m.require(reg(m,'rdi')==m.a.sx(32,fd),'closed a different descriptor')
            pc=return_any(m,call_frame,preserved)
    reach(m,pc,STOP)
    need(m.get('al')==int(failure is None) and m.get('rsp')==entry+8,'different hardening outcome')
    for name,old in zip(SAVED,saved):
        m.require(reg(m,name)==old,'hardening corrupted caller state')


def check(path):
    raw=path.read_bytes()
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    lifetime=json.loads((HERE/'worker-lifetime-evidence.json').read_bytes())
    need(lifetime['service_sha256']==sha(path) and lifetime['inputs_sha256']['worker_lifetime.py']
         ==sha(HERE/'worker_lifetime.py'),'different qualified service')
    relocs=subprocess.check_output(['readelf','-rW',path],text=True)
    for slot,target in SLOTS.items():
        need(re.search(rf'^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$',relocs,re.M),
             'different hardening relocation')
    paths=0
    for failure in (None,0x14f1f,0x14f3d,0x14fa8,0x14fc6,0x15009,0x15019,0x1502a,0x1503b):
        for spare in ((True,False) if failure is None or failure>=0x15019 else (False,)):
            for initialized in ((True,False) if failure else (True,)):
                exercise(raw,failure,spare,initialized)
                paths+=1
    exercise(raw,fallback=True)
    controls=[]
    for addr,old,new,reason in (
        (0x14f13,4,3,'different core-limit request'),
        (0x14f26,4,3,'different dumpability request'),
        (0x14f9a,17,18,'different child signal request'),
        (0x14fb0,3,4,'different inherited descriptor range'),
        (0x1502f,2,1,'different standard descriptor'),
        (0x1504b,1,0,'different hardening outcome'),
    ):
        need(raw[addr]==old,'different mutation origin')
        try:
            exercise(raw[:addr]+bytes([new])+raw[addr+1:])
        except ValueError as exc:
            if str(exc)!=reason:
                raise
        else:
            raise ValueError('accepted mutation at '+hex(addr))
        controls.append(reason)
    files=(Path(__file__).resolve(),HERE/'worker-lifetime-evidence.json',HERE/'worker_lifetime.py',
           HERE/'entropy.py',HERE/'stream_route.py')
    return dict(service_sha256=sha(path),controller_paths=paths,legacy_core_limit_callback=True,
                rejected_changes=controls,inputs_sha256={p.name:sha(p) for p in files})


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('service',type=Path)
    print(json.dumps(check(cli.parse_args().service),indent=2,sort_keys=True))
