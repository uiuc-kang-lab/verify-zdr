"""Enroll the public caller's loaded memcpy and refine both calls in its stdin trace."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import socket
import subprocess

from triton import EXCEPTION, Instruction, MemoryAccess
from check_private_caller_stdin import HEAP, STACK, caller_layout, replay, require, prove
from private_completion_hardware import pins


HERE = Path(__file__).resolve().parent
LIBC = Path("/usr/lib/x86_64-linux-gnu/libc.so.6")
LOADER = Path("/lib64/ld-linux-x86-64.so.2").resolve()
LIBC_PIN = "cc7377e8816cefadbb4ee083f5387f67a4a883d90bc273160842a6ac075af662"
LOADER_PIN = "8642358c60bdf4579911381070c69cc7b1a447809b73d483ce799c4421609d21"
ENTRY, END, LIMIT = 0x172a00, 0x172ae6, 0x1e5218
GOT = 0x4daba0
IMAGE = "sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98"


def probe(caller, *, inspect_read=None, ready=False, reserved=False):
    pin,layout = caller_layout(ready,reserved)
    identity = json.loads((HERE/"native-outer-caller-fixture/admitted/guest-image.json").read_bytes())
    host = json.loads((HERE/"native-outer-caller-fixture/admitted/host.json").read_bytes())
    require(host["caller_prepare_image"] == IMAGE and sha256(caller.read_bytes()).hexdigest() == pin,
            "different caller enrollment")
    library = LIBC.read_bytes()
    require(sha256(library).hexdigest() == LIBC_PIN and sha256(LOADER.read_bytes()).hexdigest() == LOADER_PIN,
            "different loader or libc")
    with socket.socket() as listener:
        listener.bind(("127.0.0.1",0))
        listener.listen(1)
        listener.settimeout(10)
        args = [caller, f"127.0.0.1:{listener.getsockname()[1]}", pins()["origin"],
                *[identity["pcrs"][f"PCR{i}"] for i in range(3)]]
        with subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                              stderr=subprocess.DEVNULL) as child:
            try:
                conn, _ = listener.accept()
                with conn:
                    proc = Path(f"/proc/{child.pid}")
                    rows = []
                    for line in (proc/"maps").read_text().splitlines():
                        fields = line.split(maxsplit=5)
                        if len(fields) == 6:
                            lo, hi = (int(t,16) for t in fields[0].split("-"))
                            rows.append((lo,hi,fields[1],int(fields[2],16),Path(fields[5]),int(fields[4])))
                    def base(path):
                        lo, = [lo for lo,_,_,offset,p,inode in rows if
                               p == path and inode == path.stat().st_ino and offset == 0]
                        return lo
                    def covers(path, addr, n, mode):
                        return any(lo <= addr and addr+n <= hi and p == path and perm == mode and
                                   inode == path.stat().st_ino for lo,hi,perm,_,p,inode in rows)
                    libc_base = base(LIBC)
                    got = base(caller)+layout.memcpy_got
                    require(covers(LOADER, base(LOADER), 1, "r--p") and covers(caller, got, 8, "r--p"),
                            "changed loader mapping or non-read-only caller GOT")
                    with (proc/"mem").open("rb", buffering=0) as mem:
                        def read(address, n):
                            data = os.pread(mem.fileno(),n,address)
                            require(len(data) == n, "short process memory sample")
                            return data
                        target = int.from_bytes(read(got,8),"little")
                        require(target == libc_base+ENTRY and covers(LIBC,target,END-ENTRY,"r-xp"),
                                "caller selected a different copy implementation")
                        code = read(target, END-ENTRY)
                        require(code == library[ENTRY:END], "live copy text differs from enrolled file")
                        require(covers(LIBC,libc_base+LIMIT,8,"rw-p"), "different copy threshold mapping")
                        threshold = int.from_bytes(read(libc_base+LIMIT,8),"little")
                        require(threshold >= 65, "different copy path for 65 bytes")
                        if inspect_read:
                            inspect_read(child, read, base(caller), libc_base, covers, library, caller)
            finally:
                child.terminate()
    return code, threshold


def copy_trace(m, code, threshold, frame, heap, offset, count):
    cpu, ast = m.cpu, m.a
    def reg(name):
        return cpu.getRegisterAst(getattr(m.r,name))
    def same(actual, expected):
        if isinstance(expected,int):
            expected = ast.bv(expected,actual.getBitvectorSize())
        prove(m,actual,expected)
    stack_offset = reg("rsp").evaluate()-STACK
    same(reg("rsp"),frame+stack_offset)
    continuation = m.fixed(m.mem(STACK+stack_offset,8))
    want = [m.mem(HEAP+i) for i in range(count)]
    # The trace branches on the public threshold once when count is 65.
    # At its one conditional jump prove success for every public threshold >=65.
    m.put(LIMIT,8,threshold)
    threshold_var = cpu.symbolizeMemory(MemoryAccess(LIMIT,8))
    cpu.setConcreteVariableValue(threshold_var,threshold)
    public_threshold = ast.variable(threshold_var)
    rows = []
    vectors = {}
    pc = ENTRY
    while pc != continuation:
        require(ENTRY <= pc < END and len(rows) < 40, "escaped enrolled memcpy")
        m.setreg("rip",pc)
        ins = Instruction(pc,code[pc-ENTRY:pc-ENTRY+15])
        cpu.disassembly(ins)
        asm = ins.getDisassembly()
        accesses = []
        before_rsp = reg("rsp")
        if asm.startswith("vmovdqu64 "):
            # Triton has no semantics for this EVEX form. Interpret only an
            # unmasked 256-bit register-to-memory move or its exact inverse.
            left,right = ins.getOperands()
            store = asm.split(" ",1)[1].startswith("ymmword ptr")
            vec,cell = (right,left) if store else (left,right)
            require(vec.getName() in ("ymm16","ymm17","ymm18","ymm19") and cell.getSize() == 32
                    and cell.getBaseRegister().getName() == ("rdi" if store else "rsi")
                    and "{" not in asm, "different vector operation")
            index = cell.getIndexRegister()
            ea = (reg("rdi") if store else reg("rsi")) + cell.getDisplacement().getValue()
            if index.getName() != "unknown":
                require(index.getName() == "rdx" and cell.getScale().getValue() == 1,"different copy index")
                ea += reg("rdx")
            addr = ea.evaluate()
            displacement = addr-(STACK+offset if store else HEAP)
            require(0 <= displacement and displacement+32 <= count, "copy vector outside 65-byte extent")
            same(ea,(frame+offset if store else heap)+displacement)
            if store:
                for i,byte in enumerate(vectors[vec.getName()]):
                    m.assign(addr+i,byte)
            else:
                vectors[vec.getName()] = [m.mem(addr+i) for i in range(32)]
            accesses.append(("W" if store else "R","destination" if store else "source",displacement,32))
            next_pc = pc+ins.getSize()
        else:
            require(cpu.processing(ins) == EXCEPTION.NO_FAULT,f"unsupported memcpy instruction at {pc:x}")
            if pc == 0x172ac7:
                next_pc = pc+ins.getSize()
                m.require(ast.lor([ast.bvult(public_threshold,ast.bv(65,64)),
                                   reg("rip") == next_pc]),"copy path changed with threshold >= 65")
            else:
                next_pc = m.get("rip")
            require(not ins.getStoreAccess(),"unexpected scalar copy write")
            for cell,_ in ins.getLoadAccess():
                addr = cell.getAddress()
                require(cell.getSize() == 8, "unexpected scalar copy width")
                if asm == "ret":
                    require(addr == STACK+stack_offset,"wrong return slot")
                    same(before_rsp,frame+stack_offset)
                    accesses.append(("R","return-slot",0,8))
                else:
                    require(addr == LIMIT and pc == 0x172ac0, "unexpected global copy read")
                    same(cell.getLeaAst(), LIMIT)
                    accesses.append(("R","libc",LIMIT,8))
        rows.append((pc,accesses))
        pc = next_pc
    same(reg("rsp"),frame+stack_offset+8)
    same(reg("rax"),frame+offset)
    m.equal(STACK+offset,want,"native memcpy changed payload")
    return pc, rows


def check(caller):
    code, threshold = probe(caller)
    schedules = {}
    def copy(m,frame,heap,offset,count):
        end, rows = copy_trace(m,code,threshold,frame,heap,offset,count)
        schedules[str(count)] = rows
        return end
    prior = replay(caller,native_copy=copy)
    require(json.loads(json.dumps(prior)) == json.loads((HERE/"private-caller-stdin.json").read_bytes()),
            "caller's original PC/address schedule changed")
    return dict(caller_sha256=pins()["caller"], image=IMAGE, libc_sha256=LIBC_PIN, loader_sha256=LOADER_PIN,
                text_sha256=sha256(code).hexdigest(), memcpy_got=GOT, libc_entry=ENTRY,
                observed_threshold=threshold, instructions_by_size={key:len(rows) for key,rows in schedules.items()},
                caller_and_memcpy_instructions=prior["caller_instructions"]+sum(map(len,schedules.values())),
                copy_schedules=schedules)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("caller",type=Path)
    result = json.loads(json.dumps(check(cli.parse_args().caller.resolve())))
    expected = json.loads((HERE/"private-caller-memcpy.json").read_bytes())
    # The selected code has the same schedule throughout the proved threshold range.
    expected["observed_threshold"] = result["observed_threshold"]
    require(result == expected, "different mapped copy or joined instruction schedule")
    print(json.dumps(result,indent=2))
