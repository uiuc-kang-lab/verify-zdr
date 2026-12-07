"""Check PR_SET_DUMPABLE, the fork flag copy and core refusal in the measured kernel."""
import argparse
import hashlib
import json
from itertools import permutations
import re
from pathlib import Path
import struct
import zlib

from triton import MemoryAccess
from hardening import need
from stream_route import BASE, BUFFER, HERE, STOP, Machine, reach, reg, set_expr
from worker_lifetime import check_branch

TEXT = 0xffffffff81000000
MM = BUFFER+0x10000
CHILD_MM = BUFFER+0x20000
TASK = BUFFER+0x30000
PERCPU = BUFFER+0x40000
FLAGS = 0x468
SYMBOLS = {
    'kernel_init':0xa2e460,'mark_rodata_ro':0x6b3e0,'set_memory_ro':0x74280,
    'change_page_attr_set_clr':0x735e0,'run_init_process':0x1010,
    'x64_sys_call':0x1de0,'copy_process':0x800d0,'dup_mm.constprop.0':0x7fc50,
    'dup_mmap':0x7f600,'mm_init':0x7e700, '__x64_sys_prctl':0xa17b0, '__do_sys_prctl':0xa0f20,
    'security_add_hooks':0x1a438f0,'cap_task_prctl':0x4c55f0,'yama_task_prctl':0x4f7560,
    'security_task_prctl':0x4cb260, 'set_dumpable':0x2eed40,
    'audit_log_start':0x16b670,'audit_log_task':0x171910,'audit_log_format':0x16b510,'audit_log_end':0x16b200,
    'do_coredump':0x369080,'audit_core_dumps':0x1760b0,'__x86_return_thunk':0xa39de0,
}


# Instruction prefix, add_hooks call site, first record and length.
REGISTRATIONS = {
    'capability':(0x1a42145,0x1a4215b,0x10f07a0,18),
    'selinux':(0x1a43d8b,0x1a43d9e,0x10f1220,209),
    'yama':(0x1a44304,0x1a44317,0x10f3360,4),
}
PRCTL_HEAD = TEXT+0x10f0e68


class Text:
    def __init__(self, elf):
        phoff = struct.unpack_from('<Q',elf,32)[0]
        stride,count = struct.unpack_from('<HH',elf,54)
        loads = [struct.unpack_from('<II6Q',elf,phoff+i*stride) for i in range(count)]
        [segment] = [s for s in loads if s[0]==1 and s[1]==5 and s[3]==TEXT]
        self.data = elf[segment[2]:segment[2]+segment[5]]
        [cold] = [s for s in loads if s[0]==1 and s[1]&1 and s[3]<=TEXT+0x1a679bd<s[3]+s[5]]
        self.cold_va = cold[3]
        self.cold = elf[cold[2]:cold[2]+cold[5]]

        audit_addr=TEXT+0x1ea6ea4
        need(any(s[0]==1 and s[3]+s[5]<=audit_addr and audit_addr+4<=s[3]+s[6] for s in loads),
             'audit switch outside zero-filled kernel storage')
        self.ro_enabled=self[TEXT+0x10e9000:TEXT+0x10e9001][0]
        [init_slot]=[s[2]+TEXT+0x120c250-s[3] for s in loads
                     if s[0]==1 and s[3]<=TEXT+0x120c250<=s[3]+s[5]-8]
        self.init_path=struct.unpack_from('<Q',elf,init_slot)[0]
        need(self[self.init_path:self.init_path+6]==b'/init\0','different kernel init pathname')
        self.registration_arrays = {}
        self.heads = {}
        add_hooks = TEXT+SYMBOLS['security_add_hooks']
        need(struct.pack('<Q',add_hooks) not in elf,'unexpected absolute pointer to LSM registrar')
        calls = set()
        for base,data in ((TEXT,self.data),(self.cold_va,self.cold)):
            for match in re.finditer(b'[\xe8\xe9]',data[:-4]):
                offset=match.start()
                disp=struct.unpack_from('<i',data,offset+1)[0]
                if base+offset+5+disp==add_hooks:
                    calls.add(base+offset-TEXT)
        need(calls=={site for _,site,_,_ in REGISTRATIONS.values()},'different direct LSM registration sites')
        for name,(_,_,array,count) in REGISTRATIONS.items():
            raw=self[TEXT+array:TEXT+array+40*count]
            self.registration_arrays[name]=raw
            for _,_,head,_,_ in struct.iter_unpack('<5Q',raw):
                self.heads[head]=struct.unpack('<Q',self[head:head+8])[0]
        need(all(h==0 for h in self.heads.values()),'different initial LSM list')

    def __getitem__(self, span):
        lo,hi = span.start-TEXT,span.stop-TEXT
        if self.cold_va<=span.start<=span.stop<=self.cold_va+len(self.cold):
            return self.cold[span.start-self.cold_va:span.stop-self.cold_va]
        need(0<=lo<=hi<=len(self.data),'kernel fetch outside executable segment')
        return self.data[lo:hi]


def symbols(elf):
    # These section-relative tables come from the selected kernel's embedded
    # kallsyms. Decode symbol names and its signed base-relative offsets.
    u32=lambda at:struct.unpack_from('<I',elf,at)[0]
    count=u32(0x10c13d0)
    need(count==82597 and struct.unpack_from('<Q',elf,0x120f628)[0]==TEXT,'different kallsyms layout')
    token_base=0x11be630
    tokens=[]
    for index in struct.unpack_from('<256H',elf,0x11be990):
        pos=token_base+index
        tokens.append(elf[pos:elf.index(0,pos)])
    found={}
    pos=0x10c13d8
    for i in range(count):
        n=elf[pos]
        pos+=1
        if n&128:
            n=(n&127)+128*elf[pos]
            pos+=1
        name=b''.join(tokens[b] for b in elf[pos:pos+n])
        pos+=n
        text=name[1:].decode('ascii')
        if text in SYMBOLS:
            rel=struct.unpack_from('<i',elf,0x11beb90+4*i)[0]
            need(name[:1] in (b'T',b't') and rel<0 and text not in found,'unexpected kernel symbol')
            found[text]=-1-rel
    need(found==SYMBOLS,'different measured kernel functions')


def word(m,addr):
    return m.a.variable(m.cpu.symbolizeMemory(MemoryAccess(addr,8)))


def enter(m):
    m.setreg('rsp',BASE)
    m.put(BASE,8,STOP)


def boot_protection(code):
    m=Machine(code)
    enter(m)
    need(code.ro_enabled==1,'different measured rodata default')
    m.put(TEXT+0x10e9000,1,code.ro_enabled)
    m.put(TEXT+0x120c250,8,code.init_path)
    pc=TEXT+SYMBOLS['kernel_init']
    # Initialization, init-memory release and the RCU barrier return normally.
    for helper in (0xa32c10,0x19ff2f0,0xb8bd0,0x17dd90,0xa2ed20,0x123e80,0xf73a0):
        reach(m,pc,TEXT+helper)
        pc=m.ret()
    reach(m,pc,TEXT+SYMBOLS['set_memory_ro'])
    base,pages=m.get('rdi'),m.get('rsi')
    limit=base+4096*pages
    spans=[(addr,8) for addr in code.heads]
    spans.extend((TEXT+addr,40*count) for _,_,addr,count in REGISTRATIONS.values())
    need(all(base<=addr and addr+length<=limit for addr,length in spans),'LSM table outside protected range')
    reach(m,TEXT+SYMBOLS['set_memory_ro'],TEXT+SYMBOLS['change_page_attr_set_clr'])
    need(m.fixed(m.mem(m.get('rdi'),8))==base and m.get('rsi')==pages
         and m.get('rdx')==0 and m.get('rcx')==0x42,'different page permission request')
    pc=m.ret()
    m.setreg('rax',0)
    for helper in (0x74220,0x69390,0x69390,0x77430,0x2a0f00,0x10d1b0,0x38e720):
        reach(m,pc,TEXT+helper)
        pc=m.ret()
    reach(m,pc,TEXT+SYMBOLS['run_init_process'])
    need(m.get('rdi')==code.init_path,'different path after protecting LSM records')
    return {'start':hex(base),'pages':pages,'page_size':4096,'clear_mask':0x42}


def register_hooks(m,code,order):
    for head,initial in code.heads.items():
        m.put(head,8,initial)
    for name in order:
        start,_,array,count=REGISTRATIONS[name]
        m.cpu.setConcreteMemoryAreaValue(TEXT+array,code.registration_arrays[name])
        enter(m)
        reach(m,TEXT+start,TEXT+SYMBOLS['security_add_hooks'])
        need((m.get('rdi'),m.get('esi'))==(TEXT+array,count),'different LSM registration operands')
        label=m.get('rdx')
        need(code[label:label+len(name)+1]==name.encode()+b'\0','different module registration name')
        # The append loop ends before the allocator probe and name bookkeeping.
        reach(m,TEXT+SYMBOLS['security_add_hooks'],TEXT+0x1a4393d,limit=8000)
    node=m.fixed(m.mem(PRCTL_HEAD,8))
    visits=[]
    for name in order:
        if name=='selinux':
            continue
        callback=TEXT+SYMBOLS['cap_task_prctl' if name=='capability' else 'yama_task_prctl']
        need(node and m.fixed(m.mem(node+0x18,8))==callback,'different registered prctl handler')
        visits.append(callback)
        node=m.fixed(m.mem(node,8))
    need(node==0,'additional registered prctl handler')
    return visits


def audit_signal(m,code,audit,child_task,signo):
    m.put(TEXT+0x1ea6ea4,4,int(audit!='off'))
    pc=TEXT+SYMBOLS['audit_core_dumps']
    if audit=='off':
        reach(m,pc,TEXT+0x1760bc)
        need(m.step(TEXT+0x1760bc)==TEXT+0x176120,'disabled audit entered record path')
        need(m.step(TEXT+0x176120)==TEXT+SYMBOLS['__x86_return_thunk'],'different quiet audit return')
        pc=TEXT+SYMBOLS['__x86_return_thunk']
    else:
        reach(m,pc,TEXT+0x1760cc)
        check_branch(m,TEXT+0x1760cc,signo==3,TEXT+0x176117,TEXT+0x1760ce)
        pc=TEXT+0x176117
        if audit!='quit':
            context=BUFFER+0xc0000
            record=BUFFER+0xd0000
            m.put(child_task+0x728,8,context)
            reach(m,TEXT+0x1760ce,TEXT+SYMBOLS['audit_log_start'])
            need([m.get(r) for r in ('rdi','esi','edx')]==[context,0xcc0,1701],'different audit record type')
            pc=m.ret()
            m.setreg('rax',record if audit=='record' else 0)
            if audit=='record':
                reach(m,pc,TEXT+SYMBOLS['audit_log_task'])
                need(m.get('rdi')==record,'different audit task record')
                reach(m,m.ret(),TEXT+SYMBOLS['audit_log_format'])
                template=b' sig=%ld res=1\0'
                need(m.get('rdi')==record and code[m.get('rsi'):m.get('rsi')+len(template)]==template,
                     'different core audit format')
                m.require(reg(m,'rdx')==m.a.sx(32,signo),'different logged signal')
                reach(m,m.ret(),TEXT+SYMBOLS['audit_log_end'])
                need(m.get('rdi')==record,'different finalized audit record')
                pc=m.ret()
    reach(m,pc,TEXT+0x36913e)


def trace(code, fmt=True, handler=True, feature=True, order=tuple(REGISTRATIONS), audit='off'):
    m=Machine(code)
    visits=register_hooks(m,code,order)
    word(m,PERCPU+0x28)
    m.setreg('gs',PERCPU)
    m.put(PERCPU+0x23940,8,TASK)
    m.put(TASK+0x3f8,8,MM)
    enter(m)
    # x86-64 pt_regs for the exact service request.
    m.setreg('rdi',BUFFER)
    for off,value in ((0x70,4),(0x68,0),(0x60,0),(0x38,0),(0x48,0)):
        m.put(BUFFER+off,8,value)
    flags=word(m,MM+FLAGS)
    m.setreg('rsi',157)
    reach(m,TEXT+SYMBOLS['x64_sys_call'],TEXT+SYMBOLS['security_task_prctl'])
    need([m.get(r) for r in ('edi','rsi','rdx','rcx','r8')]==[4,0,0,0,0],'different LSM input')
    pc=TEXT+SYMBOLS['security_task_prctl']
    for callback in visits:
        reach(m,pc,callback)
        need([m.get(r) for r in ('edi','rsi','rdx','rcx','r8')]==[4,0,0,0,0],'different hook operands')
        reach(m,callback,TEXT+0x4cb2b0)
        need(m.get('eax')==0xffffffda,'built-in hook suppressed generic prctl')
        pc=TEXT+0x4cb2b0
    reach(m,pc,TEXT+0xa0f6d)
    need(m.get('eax')==0xffffffda,'LSM did not delegate')
    pc=TEXT+0xa0f6d
    reach(m,pc,TEXT+SYMBOLS['set_dumpable'])
    need(m.get('rdi')==MM and m.get('esi')==0,'different task memory or dumpability')
    reach(m,TEXT+SYMBOLS['set_dumpable'],STOP)
    cleared=flags & m.a.bv((1<<64)-4,64)
    need(m.get('rax')==0,'different PR_SET_DUMPABLE result')
    m.require(m.mem(MM+FLAGS,8)==cleared,'kernel failed to clear dumpability')

    # Follow the non-CLONE_VM copy_process branch using the current parent.
    # Model successful allocations in isolated storage and two possible CPUs.
    child_task=BUFFER+0x80000
    m.setreg('r15',child_task)
    m.setreg('r14',17)
    m.put(MM+0x3d8,8,BUFFER+0x60000 if fmt else 0)
    namespace=BUFFER+0x90000
    m.put(MM+0x488,8,namespace)
    m.put(namespace+0x104,4,1)
    enter(m)
    reach(m,TEXT+0x80941,TEXT+0x2aed00)
    pc=m.ret()
    m.setreg('rax',CHILD_MM)
    reach(m,pc,TEXT+0x7e700)
    need([m.get(r) for r in ('rdi','rsi')]==[CHILD_MM,child_task],'different child mm initialization')
    reach(m,TEXT+0x7e700,TEXT+0xea360)
    reach(m,m.ret(),TEXT+0x7e866)
    inherited=m.mem(CHILD_MM+FLAGS,8)
    filtered=m.a.ite((cleared & 0x40000000)!=0,cleared & 0xafffffff,cleared)
    m.require(inherited==(filtered & 0x110007ff),'different inherited mm flags')

    # Follow a core attempt in the child, permitting every possible core limit.
    pc=TEXT+0x7e866
    m.put(TEXT+0x19b3130,1,16 if feature else 0)
    m.put(TEXT+0x19b5860,4,2)
    percpu_alloc=BUFFER+0xa0000
    for cpu in range(2):
        m.put(TEXT+0x10ef940+8*cpu,8,0x1000*cpu)
    for callee,value in ((0x6eb40,BUFFER+0xb0000),(0xe9ed0,0),(0xea360,0),
                         (0x23c850,percpu_alloc)):
        reach(m,pc,TEXT+callee)
        pc=m.ret()
        m.setreg('rax',value)
    for cpu in range(3):
        reach(m,pc,TEXT+0x577540)
        need(m.get('rdx')==cpu and m.get('esi')==2,'different CPU iteration')
        pc=m.ret()
        m.setreg('rax',cpu)
    reach(m,pc,TEXT+0x5bcb50)
    pc=m.ret()
    m.setreg('rax',0)
    reach(m,pc,TEXT+SYMBOLS['dup_mmap'])
    need([m.get(r) for r in ('rdi','rsi')]==[CHILD_MM,MM],'different map duplication')
    pc=m.ret()
    m.setreg('rax',0)
    if fmt:
        reach(m,pc,TEXT+0x11fca0)
        pc=m.ret()
        m.setreg('rax',1)
    reach(m,pc,TEXT+0x8097b)
    need(m.fixed(m.mem(child_task+0x3f8,8))==CHILD_MM and
         m.fixed(m.mem(child_task+0x400,8))==CHILD_MM,'different installed child mm')
    m.require(m.mem(CHILD_MM+FLAGS,8)==inherited,'installed child lost inherited flags')
    m.put(PERCPU+0x23940,8,child_task)
    m.put(child_task+0x6c8,8,BUFFER+0x50000)
    word(m,BUFFER+0x50000+0x2e8)
    need(m.fixed(m.mem(CHILD_MM+0x3d8,8))==(BUFFER+0x60000 if fmt else 0),'different child format')
    m.put(BUFFER+0x60000+0x28,8,BUFFER+0x70000 if handler else 0)
    enter(m)
    m.setreg('rdi',BUFFER)
    signo=m.a.variable(m.cpu.symbolizeMemory(MemoryAccess(BUFFER,4)))
    reach(m,TEXT+SYMBOLS['do_coredump'],TEXT+SYMBOLS['audit_core_dumps'])
    m.require(reg(m,'rdi')==m.a.sx(32,signo),'different audit argument')
    audit_signal(m,code,audit,child_task,signo)
    pc=TEXT+0x36913e
    # Reject any detour into dump preparation or an output callback.
    while pc!=TEXT+0x369157:
        need(TEXT+0x36913e<=pc<TEXT+0x369157,'core path entered dump preparation')
        pc=m.step(pc)
    while pc!=STOP:
        need(TEXT+0x369157<=pc<=TEXT+0x36917a or pc==TEXT+SYMBOLS['__x86_return_thunk'],
             'core refusal left return epilogue')
        pc=m.step(pc)
    need(m.get('rsp')==BASE+8,'core refusal did not return')


def security_hooks(code, nonempty):
    m=Machine(code)
    enter(m)
    m.put(TEXT+0x10f0e68,8,BUFFER if nonempty else 0)
    m.setreg('rdi',4)
    for name in ('rsi','rdx','rcx','r8'):
        m.setreg(name,0)
    pc=TEXT+SYMBOLS['security_task_prctl']
    if nonempty:
        hook=TEXT+0x12340
        m.put(BUFFER+0x18,8,hook)
        reach(m,pc,TEXT+0x4cb297)
        # One arbitrary list node. All later nodes start with this same
        # invariant after a delegated callback, regardless of list length.
        depth=m.get('rsp')
        reach(m,TEXT+0x4cb297,TEXT+0xa39640)
        need([m.get(r) for r in ('rax','edi','rsi','rdx','rcx','r8')]==
             [hook,4,0,0,0,0],'different LSM hook request')
        pc=m.ret()
        reply=reg(m,'eax')
        reach(m,pc,TEXT+0x4cb2b3)
        check_branch(m,TEXT+0x4cb2b3,reply==m.a.bv(0xffffffda,32),TEXT+0x4cb2bc,TEXT+0x4cb2b5)
        m.cpu.symbolizeMemory(MemoryAccess(BUFFER,8))
        next_hook=m.mem(BUFFER,8)
        reach(m,TEXT+0x4cb2bc,TEXT+0x4cb2c2)
        check_branch(m,TEXT+0x4cb2c2,next_hook!=0,TEXT+0x4cb297,TEXT+0x4cb2c4)
        m.require(reg(m,'rbx')==next_hook,'different next LSM node')
        need(m.get('r15d')==0xffffffda and m.get('rsp')==depth,'LSM retry lost delegation')
        need([m.get(r) for r in ('r12','r13','r14')]==[0,0,0] and
             m.fixed(m.mem(m.get('rbp')-0x2c,4))==4 and m.fixed(m.mem(m.get('rbp')-0x38,8))==0,
             'LSM retry lost request')
        # The nonzero non-delegating result is carried to the caller.
        reach(m,TEXT+0x4cb2b5,TEXT+0x4cb2b7)
        check_branch(m,TEXT+0x4cb2b7,reply!=0,TEXT+0x4cb2da,TEXT+0x4cb2b9)
        reach(m,TEXT+0x4cb2da,STOP)
        m.require(reg(m,'eax')==reply,'different LSM rejection')
        return
    reach(m,pc,STOP)
    need(m.get('eax')==0xffffffda,'empty LSM list suppressed normal handling')


def compare_exchange(code):
    m=Machine(code)
    m.setreg('rcx',MM+FLAGS)
    m.setreg('rsi',0)
    expected=word(m,BUFFER)
    observed=word(m,MM+FLAGS)
    set_expr(m,'rax',expected)
    reach(m,TEXT+0x2eed5a,TEXT+0x2eed69)
    same=expected==observed
    check_branch(m,TEXT+0x2eed69,m.a.lnot(same),TEXT+0x2eed5a,TEXT+0x2eed6b)
    mask=m.a.bv((1<<64)-4,64)
    m.require(m.mem(MM+FLAGS,8)==m.a.ite(same,observed & mask,observed),'different atomic update')
    # The loop lemma admits any comparison value on retry. Safety only
    # requires that a failed comparison leaves the flags intact and loops.
    need(m.get('rcx')==MM+FLAGS and m.get('rsi')==0,'different retry invariant')


def check(kernel):
    pin=json.loads((HERE/'bootstrap-evidence.json').read_bytes())
    service=json.loads((HERE/'hardening-evidence.json').read_bytes())
    sha=lambda b:hashlib.sha256(b).hexdigest()
    # Public cmdline from the same qualified EIF as bzImage. It preserves
    # the measured rodata default and supplies no audit or LSM override.
    cmdline=(b'reboot=k panic=30 pci=off nomodules console=ttyS0 i8042.noaux '
             b'i8042.nomux i8042.nopnp i8042.dumbkbd random.trust_cpu=on')
    need({'bytes':len(cmdline),'sha256':sha(cmdline)}==pin['bootstrap']['cmdline'],
         'different measured kernel command line')
    raw=kernel.read_bytes()
    need({'bytes':len(raw),'sha256':sha(raw)}==pin['bootstrap']['kernel']
         and pin['service']['sha256']==service['service_sha256']
         and service['inputs_sha256']['hardening.py']==sha((HERE/'hardening.py').read_bytes()),
         'different measured kernel or hardened service')
    need(raw[0x202:0x206]==b'HdrS','invalid x86 boot header')
    start=((raw[0x1f1] or 4)+1)*512
    offset,length=struct.unpack_from('<II',raw,0x248)
    elf=zlib.decompress(raw[start+offset:start+offset+length],31)
    symbols(elf)
    code=Text(elf)
    protected=boot_protection(code)
    for fmt,handler in ((False,False),(True,False),(True,True)):
        for feature in (False,True):
            trace(code,fmt,handler,feature)
    for size in range(4):
        for order in permutations(REGISTRATIONS,size):
            trace(code,order=order)
    for audit in ('quit','unavailable','record'):
        trace(code,audit=audit)
    compare_exchange(code)
    for nonempty in (False,True):
        security_hooks(code,nonempty)
    rejected=[]
    for at,old,new,reason in ((0x1760bc,0x74,0x75,'disabled audit entered record path'),
                              (0x4c5808,0xda,0xdb,'built-in hook suppressed generic prctl'),
                              (0x4f76bc,0xda,0xdb,'built-in hook suppressed generic prctl'),
                              (0x2eed60,0xfc,0xfd,'kernel failed to clear dumpability'),
                              (0x7e85a,0x25,0x0d,'different inherited mm flags'),
                              (0x369155,0x75,0x74,'core path entered dump preparation')):
        data=code.data
        need(data[at]==old,'different kernel control origin')
        code.data=data[:at]+bytes([new])+data[at+1:]
        try:
            trace(code)
        except ValueError as exc:
            if str(exc)!=reason:
                raise
        else:
            raise ValueError('accepted kernel mutation')
        finally:
            code.data=data
        rejected.append(hex(TEXT+at)+': '+reason)
    at=0x7428c
    need(code.data[at]==0x42,'different kernel protection control origin')
    code.data=code.data[:at]+b'\x40'+code.data[at+1:]
    try:
        boot_protection(code)
    except ValueError as exc:
        if str(exc)!='different page permission request':
            raise
    else:
        raise ValueError('accepted writable hook tables')
    rejected.append('retain writable hook table mappings')
    files=(Path(__file__).resolve(),HERE/'bootstrap-evidence.json',HERE/'hardening-evidence.json',
           HERE/'hardening.py',HERE/'worker_lifetime.py',HERE/'stream_route.py',HERE/'entropy.py')
    return dict(kernel_sha256=sha(raw),elf_sha256=sha(elf),service_sha256=service['service_sha256'],
                symbols={k:hex(TEXT+v) for k,v in SYMBOLS.items()},rejected_changes=rejected,
                possible_cpus=2,refusal_paths=6,security_task_prctl_result=-38,
                boot_hook_records={name:r[3] for name,r in REGISTRATIONS.items()},registration_orders=16,
                hook_table_protection=protected,audit_paths=['off','quit','unavailable','record'],
                inputs_sha256={p.name:sha(p.read_bytes()) for p in files})


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('kernel',type=Path)
    print(json.dumps(check(cli.parse_args().kernel),sort_keys=True,indent=2))
