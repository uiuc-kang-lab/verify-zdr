"""Qualify the measured kernel's ACPI poweroff registration and disabled boot path."""
import argparse
import hashlib
import json
import re
import struct
import subprocess
import tempfile
import zlib
from pathlib import Path

from kernel_poweroff import CHAIN, LEGACY
from kernel_core import HERE, PERCPU, STOP, TEXT, Machine, Text, enter, need, reach, word
from worker_lifetime import check_branch

DISABLED = TEXT+0x1c6bfb8
REGISTRAR = TEXT+0xb7cb0
DIRECT = {
    0xb7cb0: (0xb7ef8,0xb7f7b,0xb7ffb,0xb88d5,0x1a4a0b7,0x1a4a0cf,0x1a4a0e7),
    0xb7ee0: (), 0xb7f60: (), 0xb7fe0: (), 0xb80f0: (),
    0x1a49f10: (0x1a4a295,), 0x1a4a150: (0x1a4a5c2,),
}


def references(elf):
    phoff=struct.unpack_from('<Q',elf,32)[0]
    size,count=struct.unpack_from('<HH',elf,54)
    sites={target:[] for target in DIRECT}
    zeroed=set()
    for i in range(count):
        kind,flags,offset,base,_,filesz,memsz,_=struct.unpack_from('<II6Q',elf,phoff+i*size)
        if kind==1 and flags&2:
            zeroed.update(a for a in (LEGACY, CHAIN+8) if base+filesz<=a and a+8<=base+memsz)
        if kind!=1 or not flags&1:
            continue
        data=elf[offset:offset+filesz]
        for match in re.finditer(b'[\xe8\xe9]',data[:-4]):
            pos=match.start()
            target=base-TEXT+pos+5+struct.unpack_from('<i',data,pos+1)[0]
            if target in sites:
                sites[target].append(base-TEXT+pos)
    need(zeroed=={LEGACY,CHAIN+8},'poweroff state outside initially zero-filled storage')
    for target,expected in DIRECT.items():
        need(tuple(sorted(sites[target]))==expected,'different direct registrar or ACPI boot path')
        need(struct.pack('<Q',TEXT+target) not in elf,'additional absolute function pointer')
    return {hex(TEXT+target):[hex(TEXT+pc) for pc in sites[target]] for target in DIRECT}


def legacy_references(elf):
    expected = [0xb7354, 0xb759f, 0xb8731, 0xb88bb]
    found = []
    literal = hex(LEGACY)
    with tempfile.TemporaryDirectory() as temp:
        image = Path(temp)/'vmlinux'
        image.write_bytes(elf)
        with subprocess.Popen(['objdump','-dw','-M','intel','--no-show-raw-insn',image],
                              stdout=subprocess.PIPE,text=True) as proc:
            for line in proc.stdout:
                if literal not in line:
                    continue
                address, instruction = line.strip().split(':',1)
                pc = int(address,16)-TEXT
                pattern = r'mov\s+rax,QWORD PTR' if pc==expected[0] else r'cmp\s+QWORD PTR'
                need(re.match(pattern+ r' \[rip\+0x[0-9a-f]+\](?:,0x0)?\s+# '+literal+r'$',instruction.strip())
                     is not None,'different literal legacy hook reference')
                found.append(pc)
            need(proc.wait()==0,'incomplete linked disassembly')
    need(found==expected and struct.pack('<Q',LEGACY) not in elf,'different legacy hook address uses')
    return [hex(TEXT+pc) for pc in found]


def disabled_boot(code):
    m=Machine(code)
    enter(m)
    m.setreg('gs',PERCPU)
    word(m,PERCPU+0x28)
    flag=m.a.variable(m.cpu.symbolizeRegister(m.r.eax))
    reach(m,TEXT+0x1a4a592,TEXT+0x1a4a594)
    check_branch(m,TEXT+0x1a4a594,flag!=m.a.bv(0,32),TEXT+0x1a4a688,TEXT+0x1a4a59a)
    m.put(DISABLED,4,1)
    pc=TEXT+0x1a4a570
    # Restrict dispatch to the prologue, diagnostic, and return blocks.
    while pc!=TEXT+0xf73a0:
        need(TEXT+0x1a4a570<=pc<=TEXT+0x1a4a594 or TEXT+0x1a4a688<=pc<=TEXT+0x1a4a694,
             'disabled init crossed into bus setup')
        pc=m.step(pc)
    message=b'\x016ACPI: Interpreter disabled.\n\0'
    ptr=m.get('rdi')
    need(code[ptr:ptr+len(message)]==message,'different disabled interpreter message')
    pc=m.ret()
    while pc!=STOP:
        need(pc in (TEXT+0x1a4a699,TEXT+0xa39de0) or TEXT+0x1a4a61b<=pc<=TEXT+0x1a4a631,
             'disabled init entered another helper')
        pc=m.step(pc)
    need(m.get('eax')==2**32-19,'wrong disabled init return')


def table_failure(code):
    m=Machine(code)
    enter(m)
    reach(m,TEXT+0x1a17ab0,TEXT+0x75b6b0)
    m.put(DISABLED,4,0)
    reach(m,m.ret(),TEXT+0x1a48f70)
    m.put(TEXT+0x1b3a8a0,1,0)
    reach(m,TEXT+0x1a48f70,TEXT+0xf73a0)
    reach(m,m.ret(),TEXT+0x1a4bf60)
    reach(m,TEXT+0x1a4bf60,TEXT+0xa2d610)
    table=m.get('rdi')
    pc=m.ret()
    m.setreg('rax',table)
    reach(m,pc,TEXT+0x1a49ba0)
    # The firmware lookup returns no root pointer.
    pc=m.ret()
    m.setreg('rax',0)
    reach(m,pc,STOP)
    need(all(m.fixed(m.mem(address,4))==1 for address in (DISABLED,DISABLED-4,DISABLED-8)),
         'table failure did not disable ACPI')


def registration(code):
    for entry in (0x1a49fb3,0x1a4a088):
        for supported in (False,True):
            m=Machine(code)
            enter(m)
            reach(m,TEXT+entry,TEXT+0x5f8580)
            need(m.get('edi')==5,'wrong ACPI sleep state')
            pc=m.ret()
            m.setreg('rax',int(supported))
            if supported:
                for mode,callback in ((0,0x5f8310),(1,0x5f7f90),(2,0x5f8310)):
                    reach(m,pc,REGISTRAR)
                    need((m.get('edi'),m.get('esi'),m.get('rdx'),m.get('rcx'))==
                         (mode,224,TEXT+callback,0),'different ACPI handler tuple')
                    pc=m.ret()
                need(m.fixed(m.mem(TEXT+0x1f32739,1))==1,'missing S5 banner bit')
            else:
                reach(m,pc,TEXT+0x1a49fc5)
            reach(m,pc,TEXT+0x1a49fcc)


def check(kernel,module):
    digest=lambda raw:hashlib.sha256(raw).hexdigest()
    pinned=json.loads((HERE/'kernel-poweroff-evidence.json').read_bytes())
    boot=json.loads((HERE/'bootstrap-evidence.json').read_bytes())
    raw=kernel.read_bytes()
    need(digest(raw)==pinned['kernel_sha256'],'different guest kernel')
    start=((raw[0x1f1] or 4)+1)*512
    offset,size=struct.unpack_from('<II',raw,0x248)
    elf=zlib.decompress(raw[start+offset:start+offset+size],31)
    need(digest(elf)==pinned['elf_sha256'],'different guest ELF')
    need(digest(module.read_bytes())==boot['bootstrap']['nsm.ko']['sha256'],'different guest module')
    imports=subprocess.check_output(['nm','-u',module],text=True).splitlines()
    forbidden={'pm_power_off','register_sys_off_handler','register_platform_power_off','devm_register_sys_off_handler',
               'devm_register_power_off_handler','devm_register_restart_handler'}
    need(not forbidden.intersection(row.split()[-1] for row in imports),'unexpected NSM poweroff import')
    sites=references(elf)
    legacy_reads=legacy_references(elf)
    code=Text(elf)
    disabled_boot(code)
    table_failure(code)
    registration(code)
    controls=[]
    for address,original,changed,label,run in (
        (0x1a4a595,0x85,0x84,'lose_disabled_dispatch',disabled_boot),
        (0x1a4a0cb,0x01,0x02,'install_restart_instead_of_poweroff',registration),
        (0x1a17ae3,0x01,0x00,'leave_interpreter_enabled',table_failure),
    ):
        index=TEXT+address-code.cold_va
        saved=code.cold
        need(saved[index]==original,'changed control site')
        code.cold=saved[:index]+bytes([changed])+saved[index+1:]
        try:
            run(code)
        except ValueError:
            controls.append(label)
        else:
            raise ValueError('accepted mutation '+label)
        finally:
            code.cold=saved
    return dict(controls=controls,kernel_sha256=pinned['kernel_sha256'],module_sha256=digest(module.read_bytes()),
                direct_sites=sites,legacy_literal_reads=legacy_reads,nsm_import_count=len(imports),
                inputs_sha256={name:digest((HERE/name).read_bytes()) for name in
                    ('kernel_acpi_power.py','kernel_poweroff.py','kernel_core.py','kernel-poweroff-evidence.json','bootstrap-evidence.json',
                     'stream_route.py','entropy.py','worker_lifetime.py','hardening.py')})


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kernel',type=Path)
    parser.add_argument('module',type=Path)
    args=parser.parse_args()
    print(json.dumps(check(args.kernel,args.module),indent=2,sort_keys=True))
