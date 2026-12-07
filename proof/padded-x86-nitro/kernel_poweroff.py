"""Trace the measured x86 supervisor's POWER_OFF command through the guest kernel."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import zlib

from kernel_core import BASE, BUFFER, HERE, PERCPU, STOP, TASK, TEXT, Machine, Text, enter, need, reach, word
from worker_lifetime import check_branch

COMMAND = 0x4321fedc
INIT_NS = TEXT + 0x1249d20
CHAIN = TEXT + 0x1c9fa00
LEGACY = TEXT + 0x1c6d030


def pointer_decisions(code):
    m = Machine(code)
    allowed = m.a.variable(m.cpu.symbolizeRegister(m.r.rax))
    reach(m, TEXT+0xb85d5, TEXT+0xb85d7)
    check_branch(m, TEXT+0xb85d7, m.a.extract(7,0,allowed)==m.a.bv(0,8),
                 TEXT+0xb878f, TEXT+0xb85dd)
    # The empty-list helper returns a C boolean in AL. Kernel tests only AL.
    for site, yes, no in ((0xb872f, 0xb873b, 0xb8731), (0xb759d, 0xb75aa, 0xb759f)):
        m = Machine(code)
        enter(m)
        m.put(BASE, 8, TEXT + (0xb8726 if site == 0xb872f else 0xb7594))
        m.setreg('rdi', CHAIN)
        head = word(m, CHAIN + 8)
        reach(m, TEXT + 0xb5d90, TEXT + site)
        check_branch(m, TEXT + site, head != m.a.bv(0, 64), TEXT + yes, TEXT + no)
    m = Machine(code)
    pointer = word(m, LEGACY)
    reach(m, TEXT + 0xb8731, TEXT + 0xb8739)
    check_branch(m, TEXT + 0xb8739, pointer == m.a.bv(0, 64), TEXT + 0xb874c, TEXT + 0xb873b)


def syscall(code, capable, initial, chain, legacy):
    m = Machine(code)
    enter(m)
    m.setreg('gs', PERCPU)
    word(m, PERCPU+0x28)
    m.put(PERCPU+0x23940, 8, TASK)
    m.setreg('rdi', BUFFER)
    m.setreg('rsi', 169)
    for offset, value in ((0x70, 0xfee1dead), (0x68, 0x28121969), (0x60, COMMAND), (0x38, 0)):
        m.put(BUFFER+offset, 8, value)
    pid = BUFFER+0x2000
    ns = INIT_NS if initial else BUFFER+0x4000
    user_ns = BUFFER+0x6000
    m.put(TASK+0x4d8, 8, pid)
    m.put(pid+4, 4, 0 if initial else 1)
    m.put(pid+(0x68 if initial else 0x78), 8, ns)
    m.put(ns+0x58, 8, user_ns)
    m.put(CHAIN+8, 8, chain)
    m.put(LEGACY, 8, legacy)
    reach(m, TEXT+0x1de0, TEXT+0x8f800)
    need((m.get('rdi'),m.get('esi')) == (user_ns,22), 'incorrect CAP_SYS_BOOT query')
    pc = m.ret()
    m.setreg('rax', int(capable))
    if not capable:
        reach(m, pc, STOP)
        need(m.get('rax') == 2**64-1 and m.get('rsp') == BASE+8, 'incorrect permission refusal')
        return 'EPERM'
    reach(m, pc, TEXT+0x169340)
    need((m.get('rdi'),m.get('esi')) == (ns,COMMAND), 'invalid namespace dispatch')
    if not initial:
        reach(m, TEXT+0x169340, TEXT+0xa38b90)
        need(m.fixed(m.mem(ns+0x68,4)) == 2, 'missing nested namespace exit code')
        m.put(ns+0x30,8,TASK)
        reach(m,m.ret(),TEXT+0x95ed0)
        need((m.get('edi'),m.get('rsi'),m.get('edx')) == (9,TASK,1), 'wrong namespace reaper signal')
        reach(m,m.ret(),TEXT+0xa38880)
        reach(m,m.ret(),TEXT+0x88800)
        need(m.get('rdi') == 0,'wrong nested namespace exit status')
        return 'namespace_exit'
    reach(m,TEXT+0x169340,TEXT+0xb5d90)
    need(m.get('rdi') == CHAIN,'wrong poweroff notifier list')
    reach(m,TEXT+0xb5d90,TEXT+0xa34090)
    need(m.get('rdi') == TEXT+0x124a5a0, 'wrong reboot mutex')
    power = bool(chain or legacy)
    entry = 0xb84f0 if power else 0xb8480
    reach(m,m.ret(),TEXT+entry)
    reach(m,TEXT+entry,TEXT+0xb5a50)
    need((m.get('rdi'),m.get('esi'),m.get('rdx')) ==
         (TEXT+0x1249f20,3 if power else 2,0),'wrong reboot notification')
    reach(m,m.ret(),TEXT+0xa2420)
    need(m.fixed(m.mem(TEXT+0x19b0f44,4)) == (5 if power else 4), 'incorrect system state')
    reach(m,m.ret(),TEXT+0x6c1900)
    pc=m.ret()
    if power:
        reach(m,pc,TEXT+0xb5a50)
        need((m.get('rdi'),m.get('esi'),m.get('rdx'))==(TEXT+0x124a5c0,0,0),'wrong poweroff preparation')
        pc=m.ret()
    for helper in (0xb8280,0x6c5d50,0xf73a0,0xfb8d0,0x530a0 if power else 0x53160):
        reach(m,pc,TEXT+helper)
        pc=m.ret()
    reach(m,pc,TEXT+0x88800)
    need(m.get('rdi')==0, 'returning machine hook did not lead to do_exit(0)')
    return 'machine_power_off' if power else 'machine_halt'


def machine_path(code, chain, legacy, force, cpu=0, ext=False, flush=False):
    m=Machine(code)
    enter(m)
    # Use the measured machine operations table at its linked address.
    table=TEXT+0x10ef8c8
    halt,power,shutdown=struct.unpack('<3Q',code[table:table+24])
    need((halt,power,shutdown)==(TEXT+0x52e10,TEXT+0x52ea0,TEXT+0x52dc0),'changed machine operations')
    for i,value in enumerate((halt,power,shutdown)):
        m.put(table+8*i,8,value)
    m.put(CHAIN+8,8,chain)
    m.put(LEGACY,8,legacy)
    m.put(TEXT+0x1c9f988,4,int(force))
    if not chain and not legacy:
        reach(m,TEXT+0x53160,shutdown)
        reach(m,m.ret(),TEXT+0x3c800)
        need(m.get('rdi')==0,'wrong CPU stop argument')
        m.setreg('gs',PERCPU)
        m.put(PERCPU+0x2394c,4,cpu)
        m.put(PERCPU+0x151c8,8,BUFFER)
        m.put(BUFFER+0x150a0+0x24,4,0x8000001f if ext else 0x80000008)
        reach(m,TEXT+0x3c800,TEXT+0x86220)
        need((m.get('edi'),m.get('esi'))==(cpu,0),'wrong offline CPU')
        reach(m,m.ret(),TEXT+0x57ae0)
        pending=word(m,TEXT+0x1c69ad0)
        pc=m.ret()
        if ext:
            reach(m,pc,TEXT+0x3c842)
            need((m.get('eax'),m.get('ecx'))==(0x8000001f,0) and code[TEXT+0x3c842:TEXT+0x3c844]==b'\x0f\xa2',
                 'incorrect extended CPUID query')
            m.setreg('eax',int(flush))
            pc=TEXT+0x3c844
            if flush:
                reach(m,pc,TEXT+0x3c860)
                need(code[TEXT+0x3c860:TEXT+0x3c862]==b'\x0f\x09','missing WBINVD')
                pc=TEXT+0x3c862
        reach(m,pc,TEXT+0x3c85d)
        m.require(m.mem(TEXT+0x1c69ad0,8)==(pending & m.a.bv((2**64-1) ^ (1<<cpu),64)),
                  'CPU stop mask lost another CPU')
        need(code[TEXT+0x3c85d:TEXT+0x3c85e]==b'\xf4','missing HLT')
        reach(m,TEXT+0x3c85e,TEXT+0x3c85d)
        return
    reach(m,TEXT+0x530a0,power)
    reach(m,power,TEXT+0xb5d90)
    need(m.get('rdi')==CHAIN,'wrong native eligibility check')
    pc=TEXT+0xb5d90
    if not force:
        reach(m,pc,shutdown)
        pc=m.ret()
    reach(m,pc,TEXT+0xb88b0)
    pc=TEXT+0xb88b0
    if legacy:
        reach(m,pc,TEXT+0xb7cb0)
        need((m.get('edi'),m.get('esi'),m.get('rdx'),m.get('rcx'))==(1,0,TEXT+0xb7350,0),
             'incorrect legacy registration')
        pc=m.ret()
        handle=m.cpu.getRegisterAst(m.r.rax)
    reach(m,pc,TEXT+0xb5640)
    need((m.get('rdi'),m.get('rsi'),m.get('rdx'))==(CHAIN,0,0),'wrong final poweroff notifier')
    reach(m,m.ret(),TEXT+0xb7b80)
    if legacy:
        m.require(m.cpu.getRegisterAst(m.r.rdi)==handle,'wrong legacy unregistration')
    else:
        need(m.get('rdi')==0,'unexpected legacy unregistration')
    reach(m,m.ret(),STOP)


def check(kernel):
    digest=lambda raw:hashlib.sha256(raw).hexdigest()
    core=json.loads((HERE/'kernel-core-evidence.json').read_bytes())
    life=json.loads((HERE/'worker-lifetime-evidence.json').read_bytes())
    raw=kernel.read_bytes()
    need(digest(raw)==core['kernel_sha256'] and core['service_sha256']==life['service_sha256'],
         'kernel or supervisor differs from measured selection')
    start=((raw[0x1f1] or 4)+1)*512
    offset,size=struct.unpack_from('<II',raw,0x248)
    elf=zlib.decompress(raw[start+offset:start+offset+size],31)
    need(digest(elf)==core['elf_sha256'],'different kernel ELF')
    code=Text(elf)
    pointer_decisions(code)
    cases=[]
    for capable,initial in ((False,True),(True,False),(True,True)):
        for chain,legacy in ((0,0),(0,1),(1,0),(1,1)) if capable and initial else ((0,0),):
            outcome=syscall(code,capable,initial,chain,legacy)
            cases.append(dict(capable=capable,initial_pid_namespace=initial,nonempty_chain=bool(chain),
                              legacy_hook=bool(legacy),outcome=outcome))
    for cpu in (0,1):
        for ext,flush in ((False,False),(True,False),(True,True)):
            machine_path(code,0,0,False,cpu,ext,flush)
    for chain,legacy in ((1,0),(0,1),(1,1)):
        for force in (False,True):
            machine_path(code,chain,legacy,force)
    # If the handler disappears during preparation, native_machine_power_off
    # checks eligibility again and can return before dispatching a notifier.
    m=Machine(code)
    enter(m)
    m.put(CHAIN+8,8,0)
    m.put(LEGACY,8,0)
    reach(m,TEXT+0x52ea0,STOP)
    controls=[]
    for offset,original,replacement,label,run in (
        (0xb8739,0x74,0x75,'invert_missing_legacy_hook',lambda: pointer_decisions(code)),
        (0x3c85d,0xf4,0x90,'drop_cpu_halt',lambda: machine_path(code,0,0,False)),
        (0xb88d1,0x01,0x02,'register_legacy_for_wrong_operation',lambda: machine_path(code,0,1,True)),
    ):
        old=code.data
        need(old[offset]==original,'different mutation site')
        code.data=old[:offset]+bytes([replacement])+old[offset+1:]
        try:
            run()
        except ValueError:
            controls.append(label)
        else:
            raise ValueError('accepted mutation '+label)
        finally:
            code.data=old
    paths=('kernel_poweroff.py','kernel_core.py','worker_lifetime.py','entropy.py','hardening.py',
           'stream_route.py','kernel-core-evidence.json','worker-lifetime-evidence.json')
    return dict(kernel_sha256=digest(raw),elf_sha256=digest(elf),service_sha256=core['service_sha256'],
                native_poweroff_combinations=6,native_halt_cpus=[0,1],halt_feature_paths_per_cpu=3,controls=controls,cases=cases,inputs_sha256={name:digest((HERE/name).read_bytes()) for name in paths})


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kernel',type=Path)
    print(json.dumps(check(parser.parse_args().kernel),indent=2,sort_keys=True))
