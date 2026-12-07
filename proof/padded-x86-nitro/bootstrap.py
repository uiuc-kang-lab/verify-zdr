"""Bind PID 1 to the x86 EIF and check its one-fork graph and Linux interfaces."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile

import capstone
from capstone.x86 import X86_OP_IMM, X86_OP_MEM, X86_REG_RSP
from replay_image import replay
from worker_lifetime import check_branch
from stream_route import Machine, BASE, BUFFER, STOP, reg, reach

HERE = Path(__file__).resolve().parent
ARTICLE = HERE.parent/'nitro-bootstrap-no-restart/supervision.rs'
LOAD = 0x400000
FORK, WAIT, EXEC, REBOOT = 0x401578, 0x4015f3, 0x4016ad, 0x40161e
CALLEES = {0x405d47:FORK, 0x403c17:WAIT, 0x403a47:EXEC, 0x4020e3:REBOOT}
FATAL = {0x401a40, 0x401a30, 0x4049f7}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def graph(raw, start, end):
    cs = capstone.Cs(capstone.CS_ARCH_X86,capstone.CS_MODE_64)
    cs.detail = True
    code = {i.address:i for i in cs.disasm(raw[start-LOAD:end-LOAD],start)}
    require(sum(i.size for i in code.values()) == end-start,'incomplete PID1 disassembly')
    edges, calls = {}, {}
    for pc,i in code.items():
        out = [pc+i.size]
        if i.group(capstone.CS_GRP_CALL) or i.group(capstone.CS_GRP_JUMP):
            require(i.operands[0].type == X86_OP_IMM,'unresolved control transfer')
            target = i.operands[0].imm
            if i.group(capstone.CS_GRP_CALL):
                calls[pc] = target
                if target in FATAL:
                    out = []
            else:
                out = [target] + ([] if i.mnemonic=='jmp' else out)
        elif i.group(capstone.CS_GRP_RET) or i.mnemonic=='ud2':
            out = []
        require(all(q in code for q in out),'edge outside decoded function')
        edges[pc] = out
    return edges, calls


def closure(edges, pc):
    seen, pending = set(), [pc]
    while pending:
        p = pending.pop()
        if p not in seen:
            seen.add(p)
            pending.extend(edges[p])
    return seen


def certify(raw, verus):
    g,calls = graph(raw,0x401040,0x401874)
    require({p:t for p,t in calls.items() if t in CALLEES} ==
            {p:t for t,p in CALLEES.items()},'different PID1 application calls')
    phases = [closure(g,p) for p in (FORK+5,0x4015e0,0x401583,REBOOT+5)]
    require(FORK in closure(g,0x401040) and {WAIT,REBOOT} <= phases[1]
            and EXEC in phases[2],'missing role path')
    # Every path from entry to fork crosses the parser stores and the
    # wait-status address setup. Restrict the preservation checks to nodes
    # lying on a path from the initializing instruction to the fork.
    reverse = {pc:[] for pc in g}
    for pc,targets in g.items():
        for q in targets:
            reverse[q].append(pc)
    before_fork = closure(reverse,FORK)
    cs = capstone.Cs(capstone.CS_ARCH_X86,capstone.CS_MODE_64)
    cs.detail = True
    for site in (0x401232,0x401427):
        require(FORK not in closure({**g,site:[]},0x401040),'fork bypassed initialization')
        region = closure({**g,FORK:[]},g[site][0]) & before_fork
        for pc in region:
            if pc==FORK or pc in calls:
                continue
            ins = next(cs.disasm(raw[pc-LOAD:pc-LOAD+15],pc))
            writes = {ins.reg_name(r) for r in ins.regs_access()[1]}
            require(not writes & {'rsp','esp','sp','spl'},'different setup stack frame')
            if site==0x401427:
                require(not writes & {'r15','r15d','r15w','r15b'},'lost status pointer')
            for operand in ins.operands:
                if operand.type==X86_OP_MEM and operand.access & capstone.CS_AC_WRITE:
                    mem = operand.mem
                    if mem.base==X86_REG_RSP:
                        require(not mem.index and (mem.disp>=0x28 or mem.disp+operand.size<=0x18),
                                'overwritten parser result')
    require(EXEC not in closure(g,g[EXEC][0]),'repeatable execvpe call')
    kinds = {FORK:1,WAIT:2,EXEC:3,REBOOT:4}
    ids = {pc:i for i,pc in enumerate(g)}
    rows = []
    for pc,edges in g.items():
        mask = sum(1<<k for k,s in enumerate(phases) if pc in s)
        dest = ','.join(str(ids[q]) for q in edges)
        rows.append(f'Node{{kind:{kinds.get(pc,0)},phases:{mask},out:vec![{dest}]}}')
    model = ('\nfn main(){let mut g=vec![\n'+',\n'.join(rows)+'\n];assert!(certify(&g));'
             +f'g[{ids[REBOOT+5]}].out=vec![{ids[FORK]}];assert!(!certify(&g));'+'}\n')
    with tempfile.TemporaryDirectory() as d:
        source, exe = Path(d)/'pid1.rs',Path(d)/'pid1'
        source.write_text(ARTICLE.read_text()+model)
        log = subprocess.check_output([verus,'--edition','2021','--no-cheating','--compile',
                                       source,'-o',exe],text=True)
        count = re.search(r'verification results:: (\d+) verified, 0 errors',log)
        require(count and int(count[1])>=6,'missing graph proof')
        subprocess.run([exe],check=True)
    for start,end,site,target in ((0x405d47,0x405ebd,0x405ddc,0x408edb),
                                  (0x408edb,0x408fbe,0x408f22,None)):
        edges,calls = graph(raw,start,end)
        require(site in closure(edges,start) and site not in closure(edges,edges[site][0]),
                'repeatable fork primitive')
        if target:
            require([p for p,t in calls.items() if t==target]==[site],'different fork wrapper')
        else:
            require(raw[site-LOAD-5:site-LOAD+2]==bytes.fromhex('b8390000000f05'),
                    'different Linux fork syscall')
    return dict(nodes=len(g), edges=sum(map(len,g.values())), verified=int(count[1]),
                certificate_sha256=hashlib.sha256(model.encode()).hexdigest())


def memory(m, addr, data):
    m.cpu.setConcreteMemoryAreaValue(addr,data)


def returned(m, value):
    pc = m.ret()
    m.setreg('rax',value)
    return pc


def launch(m):
    # Follow the two fopen and parser calls in main under ordinary stdio
    # behavior on the measured env (empty) and cmd (one line).
    line, vector, stream = BUFFER, BUFFER+64, BUFFER+128
    m.setreg('rsp',BASE)
    m.setreg('r14',0x40a14c)
    reach(m,0x4011f0,0x403f57)
    require(m.get('rdi')==0x40a1c0 and m.get('rsi')==0x40a14c,'different env file')
    reach(m,returned(m,stream+32),0x403f57)
    require(m.get('rdi')==0x40a1c5 and m.get('rsi')==0x40a14c,'different cmd file')
    reach(m,returned(m,stream),0x403d39)
    require(m.get('rdi')==stream+32,'different env stream')
    reach(m,returned(m,0),0x404127)
    reach(m,returned(m,(1<<64)-1),0x401222)
    require(m.get('rax')==0,'unexpected env vector')
    reach(m,0x401222,0x401aa0)
    require(m.get('rdi')==stream,'different parser argument')
    reach(m,0x401aa0,0x403d39)
    reach(m,returned(m,0),0x404127)
    require(m.get('rdx')==stream,'different command stream')
    m.put(m.get('rdi'),8,line)
    m.put(m.get('rsi'),8,16)
    memory(m,line,b'/service\n\0')
    reach(m,returned(m,9),0x403780)
    require(m.get('rdi')==0 and m.get('rsi')==80,'different argv allocation')
    reach(m,returned(m,vector),0x403d39)
    reach(m,returned(m,1),0x40122f)
    require(m.get('rax')==vector and m.fixed(m.mem(vector,8))==line
            and m.fixed(m.mem(vector+8,8))==0 and m.cpu.getConcreteMemoryAreaValue(line,9)==b'/service\0',
            'wrong parsed service command')
    # At child dispatch the nonempty parsed argv is in the main frame.
    reach(m,0x40122f,0x401237)
    require(m.get('rsp')==BASE and m.fixed(m.mem(BASE+0x20,8))==vector
            and m.fixed(m.mem(BASE+0x18,8))==0,'wrong main parser slots')
    m.setreg('rbx',BASE+0x40)
    pc = 0x401583
    for callee in (0x403c53,0x403c63,0x4046f8,0x4046e0,0x401ea6):
        reach(m,pc,callee)
        pc = returned(m,0)
    reach(m,pc,0x403a47)
    require((m.get('rdi'),m.get('rsi'),m.get('rdx'))==(line,vector,0x40dcc0),
            'different child invocation')
    reach(m,0x403a47,0x4049f9)
    reach(m,returned(m,0),0x401f7d)
    reach(m,returned(m,BUFFER+160),0x404240)
    require((m.get('rdi'),m.get('esi'))==(line,47),'different path lookup')
    reach(m,returned(m,line),0x404f4b)
    require((m.get('rax'),m.get('rdi'),m.get('rsi'),m.get('rdx'))==
            (59,line,vector,0x40dcc0),'different execve request')


def startup_and_exit(raw):
    m = Machine(bytes(LOAD)+raw)
    m.setreg('rsp',BASE)
    m.put(BASE,8,1)
    m.put(BASE+8,8,BUFFER)
    reach(m,0x401874,0x401ba7)
    reach(m,m.ret(),0x401d2d)
    reach(m,m.ret(),0x401040)
    pc = returned(m,0)
    reach(m,pc,0x401010)
    require(m.get('edi')==0,'different main return status')
    pc = 0x401010
    for helper in (0x401f8b,0x401f8c,0x405d04):
        reach(m,pc,helper)
        pc=m.ret()
    reach(m,pc,0x404aa7)
    require(m.get('rax')==231 and m.get('rdi')==0,'different PID1 exit syscall')
    reach(m,0x404aa9,0x404ab1)
    require(m.get('rax')==60 and m.step(0x404ab3)==0x404aae and m.get('rdx')==60,
            'returning exit left loop')
    require(all(raw[site-LOAD:site-LOAD+2]==b'\x0f\x05' for site in (0x404aa7,0x404ab1)),
            'missing exit instruction')
    # The fatal helper reached by a failed fork or wait also enters libc exit.
    m.setreg('rsp',BASE)
    reach(m,0x401a40,0x4019a0)
    reach(m,m.ret(),0x401f7d)
    reach(m,returned(m,BUFFER+8),0x401010)
    require(raw[0x49f7]==0xf4,'different stack-check failure')


def supervise(raw):
    # Link-time addresses used by Machine.step are equal to file offsets + LOAD.
    m = Machine(bytes(LOAD)+raw)
    m.setreg('rsp',BASE)
    m.put(BASE+0x158+48,8,STOP)
    reach(m,0x401427,0x40142c)
    child = m.a.variable(m.cpu.symbolizeRegister(m.r.eax))
    reach(m,FORK+5,0x401581)
    check_branch(m,0x401581,child!=0,0x4015e0,0x401583)
    check_branch(m,0x4015e0,m.a.bvslt(child,m.a.bv(0,32)),0x40177d,0x4015e6)
    reach(m,0x4015e6,0x403c17)
    frame = m.get('rsp')
    reach(m,0x403c17,0x4045b2)
    require([m.get(r) for r in ('rax','rdi','rsi','rdx','r10')]==
            [61,(1<<64)-1,BASE+0x3c,0,0],'different wait4 request')
    m.setreg('rsp',frame)
    pc = m.ret()
    waited = reg(m,'eax')
    reach(m,pc,0x4015fa)
    check_branch(m,0x4015fa,m.a.bvslt(waited,m.a.bv(0,32)),0x401771,0x401600)
    reach(m,0x401600,0x401602)
    check_branch(m,0x401602,waited!=child,0x4015f0,0x401604)
    m.require(reg(m,'ebp')==child,'lost child PID across wait')
    require(m.get('r15')==BASE+0x3c and m.get('rsp')==BASE,'lost wait invariant')
    for i in range(4):
        m.arbitrary(BASE+0x3c+i)
    status = m.mem(BASE+0x3c,4)
    reach(m,0x401604,0x40160a)
    check_branch(m,0x40160a,(status&127)!=0,0x4016c8,0x401610)
    reach(m,0x401610,0x401613)
    check_branch(m,0x401613,(status&0xff00)!=0,0x40170a,0x401619)
    for diagnostic in (0x4016c8,0x40170a):
        reach(m,diagnostic,0x4056b0)
        reach(m,m.ret(),0x401619)
    reach(m,0x401619,0x4020e3)
    frame = m.get('rsp')
    reach(m,0x4020e3,0x4020f6)
    require([m.get(r) for r in ('rax','rdi','rsi','rdx')]==
            [169,0xfee1dead,0x28121969,0x1234567],'different PID1 restart request')
    m.setreg('rsp',frame)
    reach(m,m.ret(),STOP)
    require(m.get('eax')==0,'returned reboot status')
    launch(m)
    for addr, literal in ((0x40a1c0,b'/env\0'),(0x40a1c5,b'/cmd\0'),(0x40a14c,b'r\0')):
        require(raw[addr-LOAD:addr-LOAD+len(literal)]==literal,'different config path')
    for addr in (0x4045b2,0x4020f6,0x404f4b):
        require(raw[addr-LOAD:addr-LOAD+2]==b'\x0f\x05','missing syscall instruction')


def check(image, boot, measurements, verus):
    pin = json.loads((HERE/'image-evidence.json').read_bytes())
    files = {'image/'+p.removeprefix('rootfs/'):v for p,v in pin['customer_files'].items()
             if p.startswith('rootfs/')}
    profile = {s:{'bytes':(boot/s).stat().st_size,'sha256':digest(boot/s)} for s in ('init','nsm.ko')}
    profile['kernel'] = {'bytes':(boot/'bzImage').stat().st_size,'sha256':digest(boot/'bzImage')}
    cmdline = (boot/'cmdline').read_bytes()
    require(not any(arg.startswith((b'init=',b'rdinit=')) for arg in cmdline.split()),
            'different init selection')
    profile['cmdline'] = {'bytes':len(cmdline),'sha256':hashlib.sha256(cmdline).hexdigest()}
    measured = json.loads(measurements.read_bytes())
    require(replay(image,measured,files,profile)==pin,
            'different measured x86 development image')
    image_controls = {}
    for name,reason in (('init','embedded digest differs: init'),('cmdline','different bootstrap component: cmdline')):
        wrong = {**profile,name:{**profile[name],'sha256':'0'*64}}
        try:
            replay(image,measured,files,wrong)
        except ValueError as exc:
            if str(exc)!=reason:
                raise
        else:
            raise ValueError('accepted different '+name)
        image_controls[name] = reason
    raw = (boot/'init').read_bytes()
    require(struct.unpack_from('<H',raw,18)[0]==62 and struct.unpack_from('<Q',raw,24)[0]==0x401874,
            'different init architecture or entry')
    off,stride,n = struct.unpack_from('<Q',raw,32)[0],*struct.unpack_from('<HH',raw,54)
    require(any(t==1 and flags==5 and va-offset==LOAD and va<=0x401040 and va+sz>=0x408fbe
                for t,flags,offset,va,_,sz,_,_ in
                (struct.unpack_from('<II6Q',raw,off+i*stride) for i in range(n))),
            'different PID1 executable mapping')
    hardware = json.loads((HERE/'session-evidence.json').read_bytes())
    lifetime = json.loads((HERE/'worker-lifetime-evidence.json').read_bytes())
    require(hardware['image_sha256']==pin['image_sha256'] and hardware['launch_measurements']==pin['pcrs']
            and files['image/service']['sha256']==lifetime['service_sha256']
            and lifetime['inputs_sha256']['worker_lifetime.py']==digest(HERE/'worker_lifetime.py'),
            'different launch or worker lifetime evidence')
    startup_and_exit(raw)
    machine = certify(raw,verus)
    supervise(raw)
    mutants = []
    for pc,old,new,error in ((0x401602,0x75,0x74,'different lifecycle decision at 0x401602'),
                             (0x40161a,0x67,0x66,'different PID1 restart request'),
                             (0x404f47,59,60,'different execve request')):
        at = pc-LOAD
        require(raw[at]==old,'different mutation origin')
        try:
            supervise(raw[:at]+bytes([new])+raw[at+1:])
        except ValueError as e:
            if str(e)!=error:
                raise
        else:
            raise ValueError('accepted change at '+hex(pc))
        mutants.append(error)
    sources = [Path(__file__).resolve(),ARTICLE,HERE/'worker_lifetime.py',HERE/'stream_route.py',
               HERE/'entropy.py',HERE/'replay_image.py',HERE/'image-evidence.json',HERE/'worker-lifetime-evidence.json',HERE/'session-evidence.json',
               HERE.parents[1]/'tee/release/eif_payloads.py']
    return dict(image_sha256=pin['image_sha256'],service=files['image/service'],bootstrap=profile,
                image_controls=image_controls,controller=machine,launch_id=hardware['launch_id'], rejected_changes=mutants,syscalls=dict(fork=57,execve=59,wait4=61,
                reboot=169), restart_command=0x1234567,
                verus_tools_sha256={n:digest(verus.resolve().parent/n) for n in ('verus','rust_verify','vstd.vir','z3')},
                sources_sha256={str(p.relative_to(HERE.parents[1])):digest(p) for p in sources})


if __name__=='__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('image',type=Path)
    cli.add_argument('boot',type=Path)
    cli.add_argument('measurements',type=Path)
    args = cli.parse_args()
    print(json.dumps(check(args.image,args.boot,args.measurements,Path(os.environ['ZDR_VERUS'])),
                     indent=2,sort_keys=True))
