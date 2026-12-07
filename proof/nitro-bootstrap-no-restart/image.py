"""Decode only the reviewed AArch64 ELF; generate conservative direct C-main edges."""
from hashlib import sha1,sha256
from pathlib import Path
from struct import unpack_from
from capstone import Cs,CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN

SHA='c478b57a645ec594df9c355824f571bb684ca559d35ab380bb0cda81a0dc590d'
BLOB='4825177283ee249df32fc07e129805380fe62a64'
BUILD='5207a47405337803a28f26249471425c3618157e'
UPSTREAM='536dca352e130e23bb39b6227753c91ad702048d'
MAIN,END=0x4102a0,0x41094c
FORK,WAIT,EXEC,REBOOT=0x4106d4,0x4106ec,0x4107b4,0x410718
HELPERS={0x46c5a0:'fork',0x424a80:'wait',0x425088:'exec',0x425e20:'reboot'}
FATAL={0x410b8c,0x410ba0}
MASK=(1<<64)-1


def require(ok,msg):
    if not ok:raise ValueError(msg)


class Image:
    def __init__(self,path):
        self.data=Path(path).read_bytes()
        require(len(self.data)==738616 and sha256(self.data).hexdigest()==SHA,'unexpected init bytes')
        require(sha1(b'blob 738616\0'+self.data).hexdigest()==BLOB,'wrong upstream Git blob')
        d=self.data
        require(d[:6]==b'\x7fELF\x02\x01' and unpack_from('<HH',d,16)==(2,183),'expected AArch64 ET_EXEC')
        entry,ph=unpack_from('<QQ',d,24)
        size,count=unpack_from('<HH',d,54); self.segments=[]
        notes=[]
        for i in range(count):
            kind,flags,off,va,_,fs,ms,_=unpack_from('<IIQQQQQQ',d,ph+size*i)
            if kind==1:self.segments.append((flags,va,off,fs,ms))
            if kind==4:notes.append(d[off:off+fs])
        require(entry==0x410980 and any(bytes.fromhex(BUILD) in n for n in notes),'different entry or build ID')
        self.decode=Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)

    def read(self,pc,n):
        for _,va,off,fs,_ in self.segments:
            if va<=pc and pc+n<=va+fs:return self.data[off+pc-va:off+pc-va+n]
        raise ValueError('outside file-backed segment: '+hex(pc))

    def op(self,pc):
        d=list(self.decode.disasm(self.read(pc,4),pc))
        require(len(d)==1,'undecoded original instruction '+hex(pc))
        return d[0].mnemonic,d[0].op_str

    def text(self,pc):
        return self.read(pc,96).split(b'\0')[0].decode()


def direct(args):
    return int(args.split(',')[-1].strip().removeprefix('#'),0)


def reachable(graph,start):
    found=set();todo=[start]
    while todo:
        pc=todo.pop()
        if pc not in found:
            found.add(pc);todo.extend(graph[pc][0])
    return found


def control_graph(elf, start, end, helpers, stops):
    g={}
    for pc in range(start,end,4):
        name,args=elf.op(pc)
        label='ordinary'
        if name=='bl':
            to=direct(args)
            edges=[] if to in stops else [pc+4]
            label=helpers.get(to,'fatal' if to in stops else 'ordinary')
        elif name=='b':edges=[direct(args)]
        elif name.startswith('b.') or name in ('tbz','tbnz','cbz','cbnz'):edges=[pc+4,direct(args)]
        elif name=='ret':edges=[]
        else:
            require(name not in ('br','blr','svc','eret','brk','retaa','retab'),'unexpected control flow '+hex(pc))
            edges=[pc+4]
        require(all(start<=p<end and (p-start)%4==0 for p in edges),'edge leaves decoded extent at '+hex(pc))
        g[pc]=(edges,label)
    return g


def fork_wrapper(elf):
    clone = 0x46c9a0
    # The final instruction calls __stack_chk_fail. Both that call and the
    # adjacent __assert_fail are noreturn in the ordinary glibc contract.
    graph = control_graph(elf, 0x46c5a0, clone, {clone: 'clone_helper'},
                          {0x4115a0, 0x4278a0})
    calls = {pc for pc, (_, kind) in graph.items() if kind == 'clone_helper'}
    require(calls == {0x46c618, 0x46c6bc, 0x46c740}, 'unexpected fork helper callsites')
    reached = reachable(graph, 0x46c5a0)
    require(calls <= reached, 'unreachable fork wrapper arm')
    for pc in calls:
        require(not calls & reachable(graph, pc + 4), 'possible second clone in libc fork')
    # The primitive itself has two non-branching system call sites, clone and
    # set_robust_list(child only). Neither continuation loops back into clone.
    for pc in range(clone, 0x46ca14, 4):
        op, arg = elf.op(pc)
        if op.startswith('b.') or op == 'cbnz':
            require(direct(arg) > pc, 'back-edge in the clone primitive')
        else:
            require(op not in ('b', 'bl', 'blr', 'br', 'eret'), 'unexpected primitive control')
    require([pc for pc in range(clone, 0x46ca14, 4) if elf.op(pc)[0] == 'svc'] ==
            [0x46c9c8, 0x46c9ec], 'different primitive syscall sites')
    require(elf.op(0x46c9e4) == ('mov', 'x8, #0x63'), 'child robust-list syscall')
    return [hex(pc) for pc in sorted(calls)]


def main_graph(elf):
    g = control_graph(elf, MAIN, END, HELPERS, FATAL)
    expected={FORK:'fork',WAIT:'wait',EXEC:'exec',REBOOT:'reboot'}
    require({p:event for p,(_,event) in g.items() if event in HELPERS.values()}==expected,'different launch/teardown calls')
    sets=[reachable(g,p) for p in (FORK+4,0x4106e8,0x41073c,REBOOT+4)]
    require(FORK in reachable(g,MAIN) and all(FORK not in a for a in sets),'refork possible')
    require({WAIT,REBOOT}<=sets[1] and EXEC not in sets[1] and EXEC in sets[2]
            and not ({WAIT,REBOOT}&sets[2]) and not(set(expected)&sets[3]),'wrong role split')
    return g,sets


def graph_source(g,sets):
    targets={FORK:1,WAIT:2,EXEC:3,REBOOT:4}
    def index(p):return (p-MAIN)//4
    rows=[]
    for p,(edges,event) in sorted(g.items()):
        flags=sum(1<<i for i,s in enumerate(sets) if p in s)
        dest=','.join(str(index(q))+'usize' for q in edges)
        rows.append(f'Node{{kind:{targets.get(p,0)},phases:{flags},out:vec![{dest}]}}')
    return '''fn graph()->Vec<Node>{vec![\n'''+',\n'.join(rows)+'''\n]}\n'''


def check_literals(elf):
    groups={
        'static_c_main_entry':{0x41099c:('adrp','x0, #0x410000'),0x4109a0:('add','x0, x0, #0x9b4'),0x4109ac:('bl','#0x410e00'),0x4109b8:('b','#0x4102a0'),
             0x410e24:('stp','x0, x5, [sp, #0x70]'),0x4111b8:('ldr','x0, [sp, #0x70]'),0x4111bc:('bl','#0x410d60'),0x410db8:('blr','x3'),0x410dbc:('bl','#0x412160')},
        'line_vector_before_root_switch':{0x410438:('bl','#0x4131e8'),0x410448:('bl','#0x4131e8'),0x410450:('mov','x0, x24'),0x410454:('bl','#0x410c20'),0x410458:('mov','x26, x0'),
             0x41045c:('mov','x0, x23'),0x410460:('bl','#0x410c20'),0x410464:('mov','x25, x0'),0x4104a4:('bl','#0x427540'),
             0x4104b0:('bl','#0x4258c0'),0x4104dc:('bl','#0x427540'),0x4104e8:('bl','#0x425e00'),0x4104f4:('bl','#0x4258c0')},
        'fork_wrapper':{0x46c618:('bl','#0x46c9a0'),0x46c6bc:('bl','#0x46c9a0'),0x46c740:('bl','#0x46c9a0'),0x46c9c4:('mov','x8, #0xdc'),0x46c9c8:('svc','#0')},
        'wait4_wrappers':{0x424a90:('b','#0x424aa0'),0x424aa8:('b','#0x424ac0'),0x424af4:('mov','x8, #0x104'),0x424af8:('svc','#0'),0x424b44:('mov','x8, #0x104'),0x424b48:('svc','#0')},
        'exec_fallback_and_search':{0x424df4:('bl','#0x420540'),0x424df8:('cbz','x0, #0x424e68'),
             0x424e70:('bl','#0x439b20'),0x424fdc:('bl','#0x44bb80'),0x425054:('bl','#0x424c20'),0x425074:('bl','#0x424c20'),
             0x424cf0:('bl','#0x44bb80'),0x44bb84:('mov','x8, #0xdd'),0x44bb88:('svc','#0')},
        'fatal_libc_exit':{0x410bac:('bl','#0x410b8c'),0x410b9c:('bl','#0x412160'),0x412180:('bl','#0x411f60'),
             0x412118:('bl','#0x424bc0'),0x424bd8:('mov','x8, #0x5e'),0x424bdc:('svc','#0')},
    }
    for group,expected in groups.items():
        for p,op in expected.items():require(elf.op(p)==op,group+' '+hex(p))
    names={0x4801d0:'/env',0x4801d8:'/cmd',0x4801e0:'/rootfs',0x480298:'PATH=/sbin:/usr/sbin:/bin:/usr/bin',
           0x480310:'sh',0x482060:'/bin/sh',0x493c28:'.',0x482aa0:'/'}
    for p,s in names.items():require(elf.text(p)==s,'different literal '+hex(p))
    require(unpack_from('<QQQQ',elf.read(0x480428,32))==(0x480310,0,0x480298,0),'different default vectors')
    return {k:len(v) for k,v in groups.items()}


def path_contracts(elf, graph):
    """Check all ordinary returns/branches in each small main continuation."""
    def unique_terminal(start, stop):
        visiting = set()
        visited = set()

        def check(pc):
            if pc == stop or pc in visited:
                return
            require(pc not in visiting, 'cycle before expected terminal ' + hex(stop))
            visiting.add(pc)
            edges, _ = graph[pc]
            require(edges, 'other terminal before ' + hex(stop))
            for successor in edges:
                check(successor)
            visiting.remove(pc)
            visited.add(pc)

        check(start)

    for start, stop in [(0x4106fc, REBOOT), (0x410860, 0x410868),
                        (0x4108b0, 0x4108b8), (EXEC + 4, 0x4107c8),
                        (REBOOT + 4, 0x410738)]:
        unique_terminal(start, stop)
    for pc in [0x410868, 0x4108b8, 0x4107c8]:
        require(graph[pc] == ([], 'fatal'), 'missing fatal terminal ' + hex(pc))

    # Both already-parsed vectors are in callee-saved registers. Inspect every
    # instruction on any ordinary main route from parsing through the fork.
    forward = reachable(graph, 0x410468)
    reverse = {pc: ([], '') for pc in graph}
    for pc, (edges, _) in graph.items():
        for dst in edges:
            reverse[dst][0].append(pc)
    stages = forward & reachable(reverse, FORK)
    elf.decode.detail = True
    try:
        for pc in stages:
            ins = next(elf.decode.disasm(elf.read(pc, 4), pc))
            _, written = ins.regs_access()
            require(not {'w25', 'x25', 'w26', 'x26'} & {ins.reg_name(i) for i in written},
                    'parsed command or environment overwritten ' + hex(pc))
    finally:
        elf.decode.detail = False
    require(FORK in stages and 0x410468 in stages, 'missing preparatory route')
    return {'ordinary_cmd_register_preservation_nodes': len(stages),
            'matched_status_all_returning_arms_reach': hex(REBOOT),
            'fork_error_fatal': '0x4108b8', 'wait_error_fatal': '0x410868',
            'exec_return_fatal': '0x4107c8', 'reboot_return_ret': '0x410738'}
