"""Refine the two caller stdin read providers through their loaded syscall veneers."""
import argparse
import ctypes
from hashlib import sha256
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
from threading import Thread

from triton import EXCEPTION, Instruction, MemoryAccess
from check_private_caller_memcpy import HERE, IMAGE, LIBC, LIBC_PIN, LOADER_PIN, copy_trace, probe
from check_private_caller_stdin import HEAP, STACK, Image, Machine, caller_layout, prove, replay, require
from late_input_control import FLIGHTS, LateInput
from prepared_completion_caller import PreparedCaller

READ, GOT, SINGLE, ERRNO = 0x103dd0, 0x4db110, 0x1ed100, 0x1e4df0
TLS = 0x56000000
RANGES = ((READ,0x103deb),(0x8f340,0x8f3f8))
WRAPPER_PIN = "d070e7fe78cf35f69dff83a9ac0ba3447d6e6e927290e8c3d7b411bc2bdb5ba2"
LATE_PIN = "cedc0e7bce1ab2c85934f02194faacd9f0ed71d38f959bac6c3c17f1bf23f0e3"


SEND, SEND_GOT = 0x1121a0, 0x4db9e0


def live_read(child, read, caller_base, libc_base, covers, library, caller, *, ready=False, reserved=False):
    _,layout = caller_layout(ready,reserved)
    def word(addr,size):
        return int.from_bytes(read(addr,size),"little")
    require(covers(caller,caller_base+layout.read_got,8,"r--p") and word(caller_base+layout.read_got,8) == libc_base+READ,
            "different loaded read target")
    ranges = RANGES
    if ready or reserved:
        require(covers(caller,caller_base+layout.send_got,8,"r--p") and
                word(caller_base+layout.send_got,8) == libc_base+SEND,"different loaded readiness send")
        ranges += ((SEND,0x1121bc),)
    for lo,hi in ranges:
        require(covers(LIBC,libc_base+lo,hi-lo,"r-xp") and
                read(libc_base+lo,hi-lo) == library[lo:hi], "different read text")
    # Snapshot only the public probe child, before the peer has sent an offer.
    # Linux x86-64 user_regs_struct.fs_base is u64 field 21.
    libc = ctypes.CDLL(None,use_errno=True)
    def debug(request,data=None):
        if libc.ptrace(request,child.pid,None,data) != 0:
            raise OSError(ctypes.get_errno(),"public caller register snapshot")
    debug(16)  # PTRACE_ATTACH
    try:
        require(os.WIFSTOPPED(os.waitpid(child.pid,0)[1]),"public probe did not stop")
        regs = (ctypes.c_ulonglong*27)()
        debug(12,ctypes.byref(regs))  # PTRACE_GETREGS
        tls = regs[21]
        require(len(list(Path(f"/proc/{child.pid}/task").iterdir())) == 1 and word(tls+16,8) == tls,
                "different TLS self pointer or thread count")
        single = word(libc_base+SINGLE,1)
        require(single == 1,"different libc single-thread selection")
        offset = int.from_bytes(read(libc_base+ERRNO,8),"little",signed=True)
        require(-4096 <= offset < 0 and len(read(tls+offset,4)) == 4,"different TLS errno layout")
        cancel = word(tls+0x308,4)
    finally:
        debug(17)  # PTRACE_DETACH
    return dict(single_threaded=single,observed_cancellation_word=cancel,errno_offset=offset,
                text_sha256=sha256(b"".join(library[lo:hi] for lo,hi in ranges)).hexdigest())


def transport(*, ready=False):
    require(sha256((HERE/"prepared_completion_caller.py").read_bytes()).hexdigest() == WRAPPER_PIN and
            sha256((HERE/"late_input_control.py").read_bytes()).hexdigest() == LATE_PIN,
            "different prepared caller or post-handshake sender")
    record = bytes(range(65))
    for mode in (("ready",) if ready else ("prepared","late")):
        # Use a named listener, connect, accept and inherited stdin as in the
        # deployed wrapper. os.read observes the Linux grant at buffer size 8192.
        with tempfile.TemporaryDirectory() as tmp, socket.socket(socket.AF_UNIX,socket.SOCK_SEQPACKET) as listener:
            addr = str(Path(tmp)/"s")
            listener.bind(addr)
            listener.listen(1)
            with socket.socket(socket.AF_UNIX,socket.SOCK_SEQPACKET) as peer:
                peer.connect(addr)
                host,_ = listener.accept()
                with host:
                    for stream in (listener,host,peer):
                        require(stream.getsockopt(socket.SOL_SOCKET,socket.SO_PASSCRED) == 0 and
                                stream.getsockopt(socket.SOL_SOCKET,socket.SO_TYPE) == socket.SOCK_SEQPACKET,
                                "different prepared socket options")
                    host.settimeout(3)
                    peer.settimeout(3)
                    ack = None
                    if mode == "ready":
                        from caller_ready_control import ReadyInput
                        report = {"public_challenge":"23"*32}
                        sender = ReadyInput(host,report)
                        sender.activate()
                        require(peer.recv(1) == b"S","wrong readiness activation")
                        def respond():
                            challenge = peer.recv(64)
                            if len(challenge)==33 and challenge[:1]==b"Q":
                                peer.sendall(b"Y"+challenge[1:])
                        ack = Thread(target=respond)
                        ack.start()
                        try:
                            for flight in FLIGHTS:
                                sender.forwarded(flight,b"",lambda digest: None,lambda: record)
                        finally:
                            ack.join(4)
                        require(not ack.is_alive() and "caller_readiness" in report,"missing readiness exchange")
                    elif mode == "late":
                        sender = LateInput(host)
                        sender.activate()
                        for flight in FLIGHTS:
                            sender.forwarded(flight,b"",lambda digest: None,lambda: record)
                    else:
                        PreparedCaller(host).submit(record)
                    if mode != "ready":
                        require(peer.recv(1) == b"S","wrong wrapper activation")
                    peer.setblocking(True)
                    body, ancillary, flags, _ = peer.recvmsg(8192,256,socket.MSG_PEEK)
                    require(body == record and not ancillary and not flags & (socket.MSG_TRUNC|socket.MSG_CTRUNC),
                            "different prepared packet or ancillary data")
                    probe_code = ("import os,sys; assert os.get_blocking(0); "
                                  "a=os.read(0,8192); b=os.read(0,8192); "
                                  "sys.stdout.buffer.write(bytes([len(a),len(b)])+a)")
                    result = subprocess.run([sys.executable,"-IBc",probe_code],stdin=peer,
                                            capture_output=True,check=True,timeout=5)
                    require(result.stdout == bytes([65,0])+record,"different prepared read grants")
    result = dict(family="AF_UNIX",socket_type="SOCK_SEQPACKET",passcred=0,read_grants=[65,0],
                prepared_wrapper_sha256=WRAPPER_PIN,late_sender_sha256=LATE_PIN)
    if ready:
        result["ready_sender_sha256"] = sha256((HERE/"caller_ready_control.py").read_bytes()).hexdigest()
    return result


def read_trace(m, frame, heap, count, library, witness, *, error=False, sending=False, send_fd=0,
               send_width=33, frame_base=STACK, tls_base=TLS):
    cpu, ast = m.cpu, m.a
    def reg(name):
        return cpu.getRegisterAst(getattr(m.r,name))
    def same(actual, expected):
        if isinstance(expected,int):
            expected = ast.bv(expected,actual.getBitvectorSize())
        prove(m,actual,expected)
    def assignreg(name, value):
        cpu.assignSymbolicExpressionToRegister(cpu.newSymbolicExpression(value),getattr(m.r,name))
    sp = reg("rsp").evaluate()
    same(reg("rsp"),frame+(sp-frame_base))
    continuation = m.fixed(m.mem(sp,8))
    m.put(SINGLE,1,1)
    m.put(tls_base+16,8,tls_base)
    m.setreg("fs",tls_base)
    tls_var = cpu.symbolizeRegister(m.r.fs)
    cpu.setConcreteVariableValue(tls_var,tls_base)
    tls = ast.variable(tls_var)
    cpu.assignSymbolicExpressionToMemory(cpu.newSymbolicExpression(tls),MemoryAccess(tls_base+16,8))
    cpu.symbolizeMemory(MemoryAccess(tls_base+0x308,4))
    errno_off = witness["errno_offset"]
    m.put(ERRNO,8,errno_off % 2**64)
    rows,received = [],[]
    pc,syscalls = (SEND if sending else READ),0
    ranges = RANGES+((SEND,0x1121bc),) if sending else RANGES
    while pc != continuation:
        require(any(lo <= pc < hi for lo,hi in ranges) and len(rows) < 100,"unexpected libc read path")
        m.setreg("rip",pc)
        ins = Instruction(pc,library[pc:pc+15])
        cpu.disassembly(ins)
        asm = ins.getDisassembly()
        before = reg("rsp")
        accesses = []
        if asm == "syscall":
            require(pc == 0x8f3a5 and syscalls == 0 and library[pc:pc+2] == b"\x0f\x05","unexpected syscall")
            args = (("rax",44),("rdi",send_fd),("rsi",heap),("rdx",send_width),("r10",0x4000),("r8",0),("r9",0)) if sending else (
                    ("rax",0),("rdi",0),("rsi",heap),("rdx",8192))
            for name,value in args:
                same(reg(name),value)
            if error:
                raw_var = cpu.symbolizeRegister(m.r.rax)
                cpu.setConcreteVariableValue(raw_var,2**64-4)
                raw = ast.variable(raw_var)
            else:
                received = [] if sending else [m.arbitrary(HEAP+i) for i in range(count)]
                m.setreg("rax",count)
            m.setreg("rcx",pc+2)
            cpu.symbolizeRegister(m.r.r11)
            for flag in ("cf","of","sf","zf","af","pf"):
                cpu.symbolizeRegister(getattr(m.r,flag))
            next_pc = pc+2
            syscalls += 1
        else:
            require(cpu.processing(ins) == EXCEPTION.NO_FAULT,f"unsupported read instruction at {pc:x}")
            if error and pc == 0x8f3d5:
                next_pc = 0x8f3e0
                m.require(ast.lor([ast.bvult(raw,ast.bv(2**64-4095,64)),reg("rip") == next_pc]),
                          "wrong Linux syscall errno edge")
            else:
                next_pc = m.get("rip")
            for mode,cells in (("R",ins.getLoadAccess()),("W",ins.getStoreAccess())):
                for cell,_ in cells:
                    addr,width = cell.getAddress(),cell.getSize()
                    ea = cell.getLeaAst()
                    op = asm.split()[0]
                    if ea is None and op in ("call","push") and mode == "W":
                        ea = before-8
                    elif ea is None and op in ("ret","pop") and mode == "R":
                        ea = before
                    require(ea is not None,"missing read veneer address")
                    if frame_base-0x200 <= addr and addr+width <= frame_base:
                        area,delta,base = "frame",addr-frame_base,frame
                    elif addr in (tls_base+16,tls_base+0x308,tls_base+errno_off):
                        area,delta,base = "tls",addr-tls_base,tls
                    else:
                        require(addr in (SINGLE,ERRNO) and mode == "R","unexpected read veneer access")
                        area,delta,base = "libc",addr,ast.bv(0,64)
                    same(ea,base+delta)
                    accesses.append((mode,area,delta,width))
        rows.append((pc,accesses))
        pc = next_pc
    require(syscalls == 1,"missing stdin syscall")
    same(reg("rsp"),frame+sp-frame_base+8)
    if error:
        same(reg("rax"),2**64-1)
        same(m.mem(tls_base+errno_off,4),-ast.extract(31,0,raw))
    else:
        same(reg("rax"),count)
    return pc,received,rows


def after_ready_send(caller, library, witness, layout):
    image = Image(caller)
    m = Machine(b"")
    cpu = m.cpu
    var = cpu.symbolizeRegister(m.r.rsp)
    cpu.setConcreteVariableValue(var,STACK)
    frame = m.a.variable(var)
    def setreg(name,value):
        cpu.assignSymbolicExpressionToRegister(cpu.newSymbolicExpression(value),getattr(m.r,name))
    # Main CALL, confirm's 40-byte packet frame, and the libc send CALL.
    setreg("rsp",frame-56)
    setreg("rsi",frame-48)
    m.setreg("rdi",0)
    m.setreg("rdx",33)
    m.setreg("rcx",0x4000)
    m.put(STACK-56,8,0x18e4ff)
    m.put(STACK-8,8,layout.ready_return)
    _,_,rows = read_trace(m,frame,frame-48,33,library,witness,sending=True)
    pcs = [pc for pc,_ in rows]
    tail = pcs[pcs.index(0x8f3a5)+1:]
    pc = 0x18e4ff
    while pc != layout.start:
        require(pc in (0x18e4ff,0x18e503,0x18e505,0x18e507,0x18e50b,layout.ready_return,layout.ready_return+3),
                "unexpected readiness return")
        tail.append(pc)
        m.setreg("rip",pc)
        before = cpu.getRegisterAst(m.r.rsp)
        ins = Instruction(pc,image.load(pc,15,5))
        require(cpu.processing(ins) == EXCEPTION.NO_FAULT and not ins.getStoreAccess(),"unexpected return write")
        for cell,_ in ins.getLoadAccess():
            require(pc == 0x18e50b and cell.getAddress()==STACK-8 and cell.getSize()==8,
                    "unexpected readiness return load")
            prove(m,before,frame-8)
        pc = m.get("rip")
    prove(m,cpu.getRegisterAst(m.r.rsp),frame)
    return tail


def check(caller, *, ready=False, reserved=False):
    _,layout = caller_layout(ready,reserved)
    witness = {}
    library = LIBC.read_bytes()
    code,limit = probe(caller,ready=ready,reserved=reserved,inspect_read=lambda *args: witness.update(live_read(*args,ready=ready,reserved=reserved)))
    copies,reads = {},{}
    sequence = []
    def copy(m,frame,heap,off,count):
        pc,rows = copy_trace(m,code,limit,frame,heap,off,count)
        sequence.extend(("memcpy",p) for p,_ in rows)
        copies[str(count)] = rows
        return pc
    def read(m,frame,heap,count):
        pc,data,rows = read_trace(m,frame,heap,count,library,witness)
        sequence.extend(("read",p) for p,_ in rows)
        reads[str(count)] = rows
        return pc,data
    prior = replay(caller,native_copy=copy,native_read=read,ready=ready,reserved=reserved,
                   observe_pc=lambda pc: sequence.append(("caller",pc)))
    syscall = ("read",0x8f3a5)
    require(sequence.count(syscall) == 2 and sequence[-1] == ("caller",layout.after_request-5),
            "different syscall or request cutoff")
    suffix = len(sequence)-sequence.index(syscall)-1
    expected_caller = replay(caller,ready=ready,reserved=reserved) if ready or reserved else json.loads((HERE/"private-caller-stdin.json").read_bytes())
    require(json.loads(json.dumps(prior)) == json.loads(json.dumps(expected_caller)),
            "joined caller input path changed")
    class ErrorReturn(Exception):
        pass
    def error_return(m,frame,heap,count):
        _,_,rows = read_trace(m,frame,heap,count,library,witness,error=True)
        raise ErrorReturn(rows)
    try:
        replay(caller,native_read=error_return,ready=ready,reserved=reserved)
    except ErrorReturn as e:
        error_rows = e.args[0]
    else:
        raise ValueError("missing libc error return")
    provider_accesses = [item[0] for rows in [*reads.values(),*copies.values()]
                         for _,accesses in rows for item in accesses]
    instructions = prior["caller_instructions"]+sum(map(len,copies.values()))+sum(map(len,reads.values()))
    require(instructions == len(sequence), "joined trace length differs from component counts")
    result = dict(caller_sha256=prior["caller_sha256"],triton_sha256=prior["triton_sha256"],image=IMAGE,
                libc_sha256=LIBC_PIN,loader_sha256=LOADER_PIN,read_got=layout.read_got,read_entry=READ,
                syscall_offset=0x8f3a5,live_read=witness,transport=transport(ready=ready or reserved),
                memcpy_counts={k:len(v) for k,v in copies.items()},read_counts={k:len(v) for k,v in reads.items()},
                complete_instructions=instructions,after_first_syscall=suffix,
                joined_pc_sha256=sha256(json.dumps(sequence,separators=(",",":")).encode()).hexdigest(),
                complete_loads=prior["native_loads"]+provider_accesses.count("R"),
                complete_stores=prior["native_stores"]+provider_accesses.count("W"),
                error_wrapper_instructions=len(error_rows),read_traces=reads,error_trace=error_rows)
    if ready or reserved:
        tail = after_ready_send(caller,library,witness,layout)
        result.update(readiness_send_got=layout.send_got,readiness_send_entry=SEND,after_send_syscall_before_stdin=tail,
                      opening_to_request_instructions=[suffix,len(tail)+instructions])
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("caller",type=Path)
    profile=cli.add_mutually_exclusive_group()
    profile.add_argument("--caller-ready",action="store_true")
    profile.add_argument("--reserved",action="store_true")
    args = cli.parse_args()
    result = json.loads(json.dumps(check(args.caller.resolve(),ready=args.caller_ready,reserved=args.reserved)))
    receipt = "ready-caller-read.json" if args.caller_ready else "private-caller-read.json"
    if args.reserved:
        receipt = "reserved-caller-read.json"
    expected = json.loads((HERE/receipt).read_bytes())
    # The single-threaded edge is proved for arbitrary cancellation words.
    expected["live_read"]["observed_cancellation_word"] = result["live_read"]["observed_cancellation_word"]
    require(result == expected, "different read provider, grants, or input trace")
    print(json.dumps(result,indent=2))
