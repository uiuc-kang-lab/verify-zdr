"""Check the request admission and refusal paths of the retained AArch64 client."""
import argparse
import hashlib
import json
from pathlib import Path

from capstone import Cs, CS_ARCH_ARM64
from triton import ARCH, EXCEPTION, Instruction, MemoryAccess, SOLVER_STATE, TritonContext

PIN = "93b738ff78d732609904265deba883e236b424f37d91d3405539d3a8df202780"
ENTRY = 0x3a653c
STACK, RESULT, DATA, ALLOC = 0x900000, 0x800000, 0x700000, 0x600000
BIAS = 0x210000


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def encode(raw, nonempty, reject=False):
    c = TritonContext(ARCH.AARCH64)
    r, ast = c.registers, c.getAstContext()
    def setreg(name, value):
        c.setConcreteRegisterValue(getattr(r, name), value)
    def reg(name):
        return c.getRegisterAst(getattr(r, name))
    def mem(where, size):
        return c.getMemoryAst(MemoryAccess(where, size))
    def clobber():
        for i in range(19):
            c.symbolizeRegister(getattr(r, "x"+str(i)))
    def universal(fact, reason):
        _, status, _ = c.getModel(ast.lnot(fact), status=True)
        check(status == SOLVER_STATE.UNSAT, reason)
    setreg("sp", STACK)
    setreg("x30", 0x1000)
    setreg("x0", DATA)
    setreg("x8", RESULT)
    setreg("x1", int(nonempty))
    setreg("x2", 0 if reject else 1)
    n = ast.variable(c.symbolizeRegister(r.x1))
    t = ast.variable(c.symbolizeRegister(r.x2))
    valid = ast.land([ast.bvule(n, ast.bv(16384,64)), ast.bvuge(t, ast.bv(1,64)), ast.bvule(t, ast.bv(256,64))])
    def step(pc):
        setreg("pc", pc)
        ins = Instruction(pc, bytes(raw[pc-BIAS:pc-BIAS+4]))
        check(c.processing(ins) == EXCEPTION.NO_FAULT, hex(pc))
    for pc in range(ENTRY, 0x3a6568, 4):
        step(pc)
    universal(reg("pc") == ast.ite(valid,ast.bv(0x3a6588,64),ast.bv(0x3a6568,64)), "encoder eligibility")
    if reject:
        for pc in range(0x3a6568, 0x3a6588, 4):
            step(pc)
        universal(ast.land([mem(RESULT,8)==ast.bv(2**64-1,64),mem(RESULT+8,1)==ast.bv(0,8),
                            reg("sp")==ast.bv(STACK,64),reg("pc")==ast.bv(0x1000,64)]), "refusal result")
        return
    def on_path(fact, reason):
        universal(ast.lor([ast.lnot(valid),fact]), reason)
    for pc in range(0x3a6588,0x3a65a8,4):
        step(pc)
        if pc == 0x3a6598:
            check(reg("pc").evaluate() == 0x3a2868, "allocation shim")
            clobber()
    check(reg("pc").evaluate() == 0x3a2858, "allocator")
    on_path(ast.land([reg("x0")==n+8,reg("x1")==ast.bv(1,64)]), "allocation extent")
    clobber()
    arbitrary_alloc = ast.variable(c.symbolizeRegister(r.x0))
    step(0x3a65a8)
    universal(reg("pc") == ast.ite(arbitrary_alloc == ast.bv(0,64),ast.bv(0x3a65f4,64),ast.bv(0x3a65ac,64)),
              "null allocation branch")
    for pc in range(0x3a65f4,0x3a6600,4):
        step(pc)
    on_path(ast.land([reg("pc")==ast.bv(0x5ab51c,64),reg("x0")==ast.bv(1,64),reg("x1")==n+8]),
            "allocation error handoff")
    setreg("x0", ALLOC)
    for pc in range(0x3a65a8,0x3a65c4,4):
        step(pc)
        if pc == 0x3a65a8:
            check(reg("pc").evaluate() == 0x3a65ac, "allocation return")
    on_path(reg("pc")==ast.ite(n==ast.bv(0,64),ast.bv(0x3a65d4,64),ast.bv(0x3a65c4,64)), "empty copy branch")
    on_path(mem(ALLOC,4)==ast.bv(int.from_bytes(b"ZNR1","little"),32), "inference magic")
    for i in range(4):
        on_path(mem(ALLOC+4+i,1)==ast.extract(31-8*i,24-8*i,t), "big-endian token count")
    if nonempty:
        for pc in range(0x3a65c4,0x3a65d4,4):
            step(pc)
        on_path(ast.land([reg("x0")==ast.bv(ALLOC+8,64),reg("x1")==ast.bv(DATA,64),reg("x2")==n,
                          reg("pc")==ast.bv(0x5a6bf0,64)]), "copy original prompt")
        clobber()
    for pc in range(0x3a65d4,0x3a65f4,4):
        step(pc)
    on_path(ast.land([mem(RESULT,8)==n+8,mem(RESULT+8,8)==ast.bv(ALLOC,64),mem(RESULT+16,8)==n+8,
                      reg("pc")==ast.bv(0x1000,64),reg("sp")==ast.bv(STACK,64)]), "request vector")


def caller(raw):
    start, size = 0x39a05c, 2904
    md = Cs(CS_ARCH_ARM64,0)
    code = {i.address:(i.mnemonic,i.op_str) for i in md.disasm(raw[start-BIAS:start-BIAS+size],start)}
    check(len(code)*4 == size, "incomplete client main")
    for pc, words in (
        (0x39a898, ["bl #0x3a04c8","ldrb w24, [sp, #0x3f3]","ldr x22, [sp, #0x2d0]",
                    "cmp w24, #2","b.ne #0x39a8d4"]),
        (0x39a968, ["bl #0x398d78","ldr x8, [sp, #0x2d0]","ldr x28, [sp, #0x2d8]","cmn x8, #1","b.eq #0x39a9cc",
                    "ldr x1, [sp, #0x2e0]","stp x8, x28, [x29, #-0x60]","add x8, sp, #0x2d0",
                    "mov x0, x28","stur x1, [x29, #-0x50]","bl #0x5b03d4","ldr x8, [sp, #0x2d0]",
                    "ldr x28, [sp, #0x2d8]","ldr x22, [sp, #0x2e0]","cbz x8, #0x39a9e8"]),
        (0x39a9e8,["sub x8, x29, #0x30","mov x0, x28","mov x1, x22","mov x2, x26","bl #0x3a653c",
                   "ldur x8, [x29, #-0x30]","cmn x8, #1","b.eq #0x39aac8","ldp x26, x27, [x29, #-0x28]"]),
        (0x39aa28,["bl #0x399164","add x8, sp, #0x2d0","add x0, sp, #0x19c","add x1, sp, #0x1a0",
                   "mov x2, x26","mov x3, x27","bl #0x3a0e08"]),
    ):
        for i,w in enumerate(words):
            check(" ".join(code[pc+4*i])==w, f"caller operand at {pc+4*i:x}")
    # All paths, with ordinary called routines returning to their call site.
    milestones = (0x39a898,0x39a968,0x39a990,0x39a9f8,0x39aa40)
    def successors(pc):
        op,args = code[pc]
        if op == "ret" or (op == "bl" and args in ("#0x57cfe8","#0x5ab504")):
            return []
        check(op != "br" and pc+4 in code, "unresolved client control flow")
        if op == "b" or op.startswith("b.") or op in ("cbz","cbnz","tbz","tbnz"):
            target = int(args.split("#")[-1],16)
            return [target] if op == "b" else [target,pc+4]
        return [pc+4]

    pending = [(start,0,False)]
    seen = set()
    while pending:
        pc,phase,refused = pending.pop()
        if (pc,phase,refused) in seen:
            continue
        seen.add((pc,phase,refused))
        if pc in (0x39a8ac,0x39a9cc,0x39a9a4,0x39aac8):
            refused = True
        if pc in milestones:
            check(phase < len(milestones) and pc == milestones[phase], f"out-of-order client call {pc:x} at {phase}")
            check(not refused, "continued after refusal")
            phase += 1
        pending.extend((next_pc,phase,refused) for next_pc in successors(pc))
    check((milestones[-1],4,False) in seen, "request unreachable")
    return len(seen)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    args=cli.parse_args()
    raw=args.client.read_bytes()
    check(hashlib.sha256(raw).hexdigest()==PIN,"different client ELF")
    for nonempty,refuse in ((False,True),(False,False),(True,False)):
        encode(raw,nonempty,refuse)
    states=caller(raw)
    controls={"wrong_guard":(0x3a6560,0x3a6558), "wrong_request_operand":(0x39aa38,0x39aa3c)}
    for name,(dst,src) in controls.items():
        changed=bytearray(raw)
        changed[dst-BIAS:dst-BIAS+4]=raw[src-BIAS:src-BIAS+4]
        try:
            if name=="wrong_guard":
                encode(changed,False,True)
            else:
                caller(changed)
        except ValueError as e:
            check(str(e) in ("encoder eligibility","caller operand at 39aa38"),name)
        else:
            raise ValueError("accepted "+name)
    print(json.dumps(dict(client_sha256=PIN,caller_states=states,negative_controls=sorted(controls),
                          maximum_prompt_bytes=16384,token_range=[1,256]),indent=2,sort_keys=True))


if __name__=="__main__":
    main()
