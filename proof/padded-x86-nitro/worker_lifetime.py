"""Prove the child, supervisor wait and permanent park paths of the linked x86 controller."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess

from stream_route import BASE, BUFFER, HERE, Machine, reach, reg, variable

SLOTS = {
    0x9b1960: 0x1189b, 0x9b1450: 0xa8c42, 0x9b1548: 0xa4f57, 0x9b18a0: 0x21f60,
    0x9b1c58: 0x11890, 0x9b16e0: 0xa51b2, 0x9b17f8: 0xa297a,
    0x9b1be0: 0xa291f, 0x9b1810: 0xa8c4a, 0x9b1748: 0x845c0, 0x9b1558: 0x84970,
}
PARK = 0x84e70
SAVED = ('rbx', 'rbp', 'r12', 'r13', 'r14', 'r15')


def same(m, actual, expected, reason):
    m.require(actual == expected, reason)


def check_branch(m, pc, predicate, yes, no):
    m.step(pc, False)
    same(m, reg(m, 'rip'), m.a.ite(predicate, m.a.bv(yes, 64), m.a.bv(no, 64)),
         'different lifecycle decision at ' + hex(pc))


def result(m):
    return m.a.extract(31, 0, reg(m, 'rax'))


def platform(raw):
    m = Machine(raw)
    for slot, addr in SLOTS.items():
        m.put(slot, 8, addr)
    m.setreg('rsp', BASE+32)
    reach(m, 0x14e60, 0x84970)
    reach(m, m.ret(), 0x1b730)
    platform_ptr = m.get('rdi')
    if m.get('rsp') != BASE or m.fixed(m.mem(platform_ptr+8)) != 2:
        raise ValueError('different initial platform')
    saved = [variable(m, name, i+1) for i, name in enumerate(SAVED)]
    reach(m, 0x1b730, 0x14f00)
    pc = m.ret()
    reach(m, pc, 0x1b747)
    check_branch(m, 0x1b747, reg(m, 'al') == 0, 0x1b778, 0x1b749)
    same(m, reg(m,'bl'), m.a.bv(1,8), 'hardening failure status')
    reach(m, 0x1b749, 0x21700)
    pc = m.ret()
    opened = reg(m, 'rax')
    reach(m, pc, 0x1b776)
    tag = m.a.extract(39, 32, opened)
    check_branch(m, 0x1b776, tag != 2, 0x1b789, 0x1b778)
    same(m, reg(m,'bl'), m.a.bv(1,8), 'probe failure status')
    reach(m, 0x1b789, 0xa8c42)
    pc = m.ret()
    parent = result(m)
    reach(m, pc, 0xa4f57)
    same(m, m.mem(platform_ptr, 4), parent, 'lost supervisor PID before fork')
    pc = m.ret()
    child = result(m)
    reach(m, pc, 0x1b79a)
    check_branch(m, 0x1b79a, child == 0, 0x1b844, 0x1b7a0)
    return m, saved, parent, child, opened, platform_ptr


def worker(raw):
    m, saved, parent, _, opened, platform_ptr = platform(raw)
    reach(m, 0x1b844, 0xa291f)
    if [m.get(r) for r in ('rdi','rsi','rdx','rcx','r8','rax')] != [1,9,0,0,0,0]:
        raise ValueError('different parent death signal')
    pc = m.ret()
    guard = result(m)
    reach(m, pc, 0x1b85f)
    check_branch(m, 0x1b85f, guard != 0, 0x1b778, 0x1b865)
    reach(m, 0x1b865, 0xa8c4a)
    pc = m.ret()
    current = result(m)
    reach(m, pc, 0x1b86e)
    check_branch(m, 0x1b86e, current != parent, 0x1b778, 0x1b874)
    same(m, reg(m,'bl'), m.a.bv(1,8), 'guard failure status')
    reach(m, 0x1b874, 0x150c0)
    if m.get('rdi') != platform_ptr:
        raise ValueError('different worker platform')
    same(m, m.mem(platform_ptr+4,4), m.a.extract(31,0,opened), 'different NSM handle')
    same(m, m.mem(platform_ptr+8), m.a.extract(39,32,opened), 'different NSM tag')
    pc = m.ret()
    status = reg(m,'al') ^ 1
    reach(m, pc, 0x14e8d)
    same(m, reg(m,'al'), status, 'worker status')
    for name, old in zip(SAVED,saved):
        same(m, reg(m,name), old, 'lost callee-saved register')
    if m.get('rsp') != BASE+8:
        raise ValueError('different return frame')
    reach(m, 0x14e8d, 0x845c0)
    same(m, reg(m,'edi'), m.a.zx(24,status), 'different process exit status')

    pc = 0x845c0
    for callee in (0x83f90, 0x84cb0, 0xa25ad, 0xa25ae, 0xaa16b):
        reach(m, pc, callee)
        pc = m.ret()
    reach(m, pc, 0xa9013)
    status64 = m.a.zx(56,status)
    def exit_call(number, site):
        if m.get('rax') != number or m.raw[site:site+2] != b'\x0f\x05':
            raise ValueError('different worker exit syscall')
        same(m, reg(m,'rdi'), status64, 'different kernel exit status')
        for name in ('rax','rcx','r11'):
            m.cpu.symbolizeRegister(getattr(m.r,name))
    exit_call(231, 0xa9013)
    reach(m, 0xa9015, 0xa901d)
    exit_call(60, 0xa901d)
    if m.step(0xa901f) != 0xa901a or m.get('rdx') != 60:
        raise ValueError('returned exit left retry loop')


def park(m, entry, loop):
    reach(m, entry, 0xa297a)
    frame = m.get('rsp')
    reach(m, 0xa297a, 0xa2990)
    if (m.get('rax'),m.get('edi'),m.get('esi'),m.get('edx')) != (169,0xfee1dead,0x28121969,0x4321fedc):
        raise ValueError('different poweroff request')
    if m.raw[0xa2990:0xa2992] != b'\x0f\x05':
        raise ValueError('missing reboot syscall')
    # Permit any returning reboot result under the C ABI.
    m.setreg('rsp',frame)
    reach(m, m.ret(), loop)
    depth = m.get('rsp')
    reach(m, loop, PARK)
    if m.step(m.ret()) != loop:
        raise ValueError('park wake left loop')
    if m.get('rbx') != PARK or m.get('rsp') != depth:
        raise ValueError('park did not restore its invariant')


def supervisor(raw, hook_initialized, failed_fork=False):
    m, _, _, child, opened, platform_ptr = platform(raw)
    reach(m, 0x1b7a0, 0x21f60)
    if m.fixed(m.mem(platform_ptr+8)) != 2:
        raise ValueError('parent retained NSM ownership')
    same(m, m.mem(m.get('rdi'),4), m.a.extract(31,0,opened), 'dropped a different NSM handle')
    same(m, m.mem(m.get('rdi')+4), m.a.extract(39,32,opened), 'dropped a different NSM variant')
    reach(m, m.ret(), 0x1b7bb)
    check_branch(m, 0x1b7bb, m.a.bvsle(child,m.a.bv(0,32)), 0x1b886, 0x1b7c1)
    if failed_fork:
        park(m, 0x1b886, 0x1b8a0)
        return
    reach(m, 0x1b7c1, 0x1b7e0)
    depth = m.get('rsp')
    def wait_invariant():
        same(m, reg(m,'ebp'), child, 'changed waited PID')
        if [m.get(r) for r in ('r14','r15','r12','rbx','rsp')] != [
            0xa510b,0xa24e3,0x9b2b78,0x9ac2b8,depth]:
            raise ValueError('different supervisor wait invariant')
    wait_invariant()
    reach(m, 0x1b7e0, 0xa510b)
    frame = m.get('rsp')
    reach(m, 0xa510b, 0xa8256)
    same(m, reg(m,'rsi'), m.a.sx(32,child), 'wait4 used different PID')
    if [m.get(r) for r in ('rdi','rdx','rcx','r8')] != [61,0,0,0]:
        raise ValueError('different wait4 arguments')
    m.setreg('rsp',frame)
    pc = m.ret()
    waited = result(m)
    reach(m, pc, 0x1b7eb)
    check_branch(m, 0x1b7eb, waited == child, 0x1b824, 0x1b7ed)
    reach(m, 0x1b7ed, 0x1b7ef)
    check_branch(m, 0x1b7ef, m.a.bvsge(waited,m.a.bv(0,32)), 0x1b817, 0x1b7f1)
    reach(m, 0x1b7f1, 0xa24e3)
    pc = m.ret()
    m.setreg('rax',BUFFER+16)
    for off in range(4):
        m.arbitrary(BUFFER+16+off)
    error = m.mem(BUFFER+16,4)
    for off in range(8):
        m.arbitrary(0x9b2b78+off)
    hook = m.mem(0x9b2b78,8)
    reach(m, pc, 0x1b7fe)
    check_branch(m, 0x1b7fe, hook != 0x9ac2b8, 0x1b808, 0x1b800)
    if hook_initialized:
        pc = 0x1b800
        branch = 0x1b804
        other = 0x1b806
    else:
        reach(m, 0x1b808, 0x11890)
        if m.get('rdi') != 0x9ac2b8:
            raise ValueError('different errno initializer')
        pc = m.ret()
        branch = 0x1b815
        other = 0x1b817
    reach(m, pc, branch)
    check_branch(m, branch, error == 4, 0x1b7e0, other)
    wait_invariant()
    reach(m, other, 0xa51b2)
    frame = m.get('rsp')
    reach(m, 0xa51b2, 0xa51c1)
    same(m, reg(m,'rdi'), m.a.sx(32,child), 'kill targeted different child')
    if (m.get('rax'),m.get('rsi'),m.raw[0xa51c1:0xa51c3]) != (62,9,b'\x0f\x05'):
        raise ValueError('different worker stop signal')
    m.setreg('rsp',frame)
    park(m, m.ret(), 0x1b840)


def check(path):
    digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    raw = path.read_bytes()
    prior = json.loads((HERE/'worker-evidence.json').read_bytes())
    if prior['service_sha256'] != digest(path) or prior['checker_sha256'] != digest(HERE/'worker.py'):
        raise ValueError('different one-use worker evidence')
    # Machine fetches bytes at the link-time PC as file offset. Check the
    # executable mapping for the entire range used by these paths.
    phoff = struct.unpack_from('<Q',raw,32)[0]
    stride, count = struct.unpack_from('<HH',raw,54)
    loads = [struct.unpack_from('<II6Q',raw,phoff+i*stride) for i in range(count)]
    if not any(kind == 1 and flags == 5 and offset == va and va <= 0x11890
               and va+size >= 0xaa16b+15 for kind,flags,offset,va,_,size,_,_ in loads):
        raise ValueError('different executable address mapping')
    relocs = subprocess.check_output(['readelf','-rW',path],text=True)
    for slot, addr in SLOTS.items():
        if not re.search(rf'^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{addr:x}$',relocs,re.M):
            raise ValueError('different controller relocation')
    worker(raw)
    for initialized in (False,True):
        supervisor(raw,initialized)
    supervisor(raw,False,True)
    controls = []
    for addr, before, after, trial, reason in (
        (0xa9010,0,1,worker,'different worker exit syscall'),
        (0x1b84a,9,15,worker,'different parent death signal'),
        (0x1b803,4,11,lambda data:supervisor(data,True),'different lifecycle decision at 0x1b804'),
        (0x1b814,4,11,lambda data:supervisor(data,False),'different lifecycle decision at 0x1b815'),
        (0x1b843,0xfc,0xfe,lambda data:supervisor(data,True),'park wake left loop'),
        (0x1b8a3,0xfc,0xfe,lambda data:supervisor(data,False,True),'park wake left loop'),
        (0x1b81a,9,15,lambda data:supervisor(data,True),'different worker stop signal'),
    ):
        if raw[addr] != before:
            raise ValueError('different control origin')
        try:
            trial(raw[:addr]+bytes([after])+raw[addr+1:])
        except ValueError as exc:
            if str(exc) != reason:
                raise
        else:
            raise ValueError('accepted control at '+hex(addr))
        controls.append(reason)
    files = [Path(__file__).resolve(), HERE/'worker-evidence.json', HERE/'stream_route.py', HERE/'entropy.py']
    return dict(service_sha256=digest(path), inputs_sha256={p.name:digest(p) for p in files},
                worker_exit_syscalls=[231,60], retry_errno=4, park_headers=['0x1b840','0x1b8a0'], rejected_changes=controls)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('service',type=Path)
    print(json.dumps(check(parser.parse_args().service),indent=2,sort_keys=True))
