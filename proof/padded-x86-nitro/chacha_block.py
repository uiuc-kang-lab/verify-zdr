"""Check the measured single-block AVX2 ChaCha20 instructions against RFC 8439."""
import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

from triton import EXCEPTION, Instruction, MemoryAccess, SOLVER_STATE
from entropy import Machine, HERE

STATE, OUTPUT, STACK = 0x51000000, 0x52000000, 0x53000008
ROWS = ("ymm10", "ymm8", "ymm9", "ymm7")
ORIGINAL = ("ymm4", "ymm2", "ymm3", "ymm1")
START, LOOP, DIAGONAL, BRANCH, FINISH, RET = 0x52c40, 0x52c90, 0x52cea, 0x52d66, 0x52d6c, 0x52d9d


def words(m, name):
    vec = m.cpu.getRegisterAst(getattr(m.r, name))
    return [m.a.extract(i+31, i, vec) for i in range(0, 256, 32)]


def vector(m, name, values):
    dest = m.cpu.getParentRegister(getattr(m.r, name))
    value = m.a.zx(dest.getBitSize()-256, m.a.concat(list(reversed(values))))
    m.cpu.assignSymbolicExpressionToRegister(m.cpu.newSymbolicExpression(value), dest)


def equal(m, actual, expected, label):
    if len(actual) != len(expected):
        raise ValueError(label)
    for i, (x, y) in enumerate(zip(actual, expected)):
        _, status, _ = m.cpu.getModel(m.a.distinct(x, y), status=True, timeout=15000)
        if status == SOLVER_STATE.SAT:
            raise ValueError(f"{label} word {i} differs")
        if status != SOLVER_STATE.UNSAT:
            raise RuntimeError(f"inconclusive solver result for {label} word {i}: {status}")


def lane_operation(m, ins, mnemonic, reads):
    """Semantics for the AVX2 forms missing from the installed Triton backend."""
    dest, *args = ins.getOperands()
    if dest.getSize() != 32:
        raise ValueError("unexpected vector width")
    if mnemonic == "vbroadcasti128":
        [mem] = args
        if (mem.getSize() != 16 or mem.getBaseRegister() != m.r.rdi
                or mem.getIndexRegister().getName() != "unknown"):
            raise ValueError("unexpected broadcast operands")
        addr = m.get("rdi") + mem.getDisplacement().getValue()
        if not any(lo <= addr and addr + 16 <= hi for lo, hi in reads):
            raise ValueError("broadcast outside state")
        result = [m.mem(addr + 4*i, 4) for i in range(4)] * 2
    else:
        src, control, *immediate = args
        if src.getSize() != 32:
            raise ValueError("unexpected source width")
        value = m.cpu.getRegisterAst(src)
        source = words(m, src.getName())
        if mnemonic == "vinserti128":
            [which] = immediate
            if control.getSize() != 16:
                raise ValueError("unexpected insertion width")
            half = m.cpu.getRegisterAst(control)
            offset = 4 * (which.getValue() & 1)
            result = source.copy()
            result[offset:offset+4] = [m.a.extract(i+31, i, half) for i in range(0, 128, 32)]
        elif mnemonic == "vpshufb":
            mask = m.fixed(m.cpu.getRegisterAst(control))
            shuffled = []
            for i in range(32):
                index = (mask >> (8*i)) & 255
                bit = 8 * ((i//16)*16 + (index & 15))
                shuffled.append(m.a.bv(0, 8) if index & 128 else m.a.extract(bit+7, bit, value))
            result = [m.a.concat(list(reversed(shuffled[i:i+4]))) for i in range(0, 32, 4)]
        elif mnemonic == "vpshufd":
            result = [source[(i//4)*4 + ((control.getValue() >> (2*(i%4))) & 3)] for i in range(8)]
        elif mnemonic in ("vpslld", "vpsrld"):
            shift = m.a.bvshl if mnemonic == "vpslld" else m.a.bvlshr
            result = [shift(v, m.a.bv(control.getValue(), 32)) for v in source]
        else:
            half = [m.a.extract(i+15, i, value) for i in range(0, 256, 16)]
            shuffled = half.copy()
            for lane in (0, 8):
                base = lane + (4 if mnemonic == "vpshufhw" else 0)
                for i in range(4):
                    shuffled[base+i] = half[base + ((control.getValue() >> (2*i)) & 3)]
            result = [m.a.concat([shuffled[i+1], shuffled[i]]) for i in range(0, 16, 2)]
    vector(m, dest.getName(), result)


LANE_OPS = {"vbroadcasti128", "vinserti128", "vpshufb", "vpshufd", "vpslld", "vpsrld",
            "vpshuflw", "vpshufhw"}
ROUND_OPS = (LANE_OPS - {"vbroadcasti128", "vinserti128"}) | {"vpaddd", "vpxor", "vpor"}


def straight(m, start, stop, reads=(), writes=()):
    pc = start
    while pc < stop:
        ins = Instruction(pc, m.raw[pc:pc+15])
        m.setreg("rip", pc)
        m.cpu.disassembly(ins)
        mnemonic = ins.getDisassembly().split()[0]
        if LOOP <= pc < BRANCH-3:
            if mnemonic not in ROUND_OPS or ins.getOperands()[0].getName() not in (*ROWS, "ymm11"):
                raise ValueError("round changes a preserved register or has unexpected effects")
        if mnemonic in LANE_OPS:
            lane_operation(m, ins, mnemonic, reads)
            pc += ins.getSize()
            continue
        if mnemonic == "vzeroupper":
            if pc not in (RET-3, 0x5354b) or ins.getSize() != 3:
                raise ValueError("unexpected vector cleanup")
            # No subsequent read on either path depends on these upper bits.
            pc += ins.getSize()
            continue
        status=m.cpu.processing(ins)
        if status != EXCEPTION.NO_FAULT or m.get("rip") != pc + ins.getSize():
            raise ValueError(f"unexpected control or instruction at {pc:#x}: {ins} status={status}")
        for accesses, spans in ((ins.getLoadAccess(), reads), (ins.getStoreAccess(), writes)):
            for cell, _ in accesses:
                addr = m.fixed(cell.getLeaAst())
                if not any(lo <= addr and addr+cell.getSize() <= hi for lo, hi in spans):
                    raise ValueError(f"unexpected memory operand at {pc:#x}: {ins} status={status}")
        pc += ins.getSize()
    if pc != stop:
        raise ValueError("cut inside instruction")


def half_round(m, state, indices, first):
    a, b, c, d = [state[i] for i in indices]
    def rot(x, n):
        return (x << n) | m.a.bvlshr(x, m.a.bv(32-n, 32))
    a = a+b
    d = rot(d^a, 16 if first else 8)
    c = c+d
    b = rot(b^c, 12 if first else 7)
    for i, value in zip(indices, (a,b,c,d)):
        state[i] = value


def arbitrary_rows(m):
    registers = []
    for name in ROWS:
        row = [m.a.variable(m.cpu.newSymbolicVariable(32)) for _ in range(8)]
        registers.append(row)
        vector(m, name, row)
    return registers


def round_check(m, diagonal):
    middle = 0x52d2a if diagonal else 0x52cbd
    start = DIAGONAL if diagonal else LOOP
    end = BRANCH-3 if diagonal else DIAGONAL
    def oriented(row, shift):
        return [row[(i//4)*4+(i+shift)%4] for i in range(8)]
    for first in (True, False):
        rows = arbitrary_rows(m)
        vector(m, "ymm11", [m.a.variable(m.cpu.newSymbolicVariable(32)) for _ in range(8)])
        shifts = (3,0,1,2) if diagonal else (0,0,0,0)
        if not first:
            for name, row, shift in zip(ROWS, rows, shifts):
                vector(m, name, oriented(row, shift))
        for lane in range(2):
            state = [word for row in rows for word in row[4*lane:4*lane+4]]
            for i in range(4):
                half_round(m, state, [4*r+(i+r*diagonal)%4 for r in range(4)], first)
            for i, word in enumerate(state):
                rows[i//4][4*lane+i%4] = word
        straight(m, start if first else middle, middle if first else end)
        for name, expected, shift in zip(ROWS, rows, shifts):
            equal(m, words(m, name), oriented(expected, shift) if first else expected, name)


def check(raw):
    m = Machine(raw)
    m.setreg("rdi", STATE)
    m.setreg("rsi", OUTPUT)
    m.setreg("rsp", STACK)
    m.put(STACK, 8, 0x60000000)
    m.cpu.setConcreteMemoryAreaValue(0x98fd20, raw[0x98fd20:0x98fd80])
    saved_registers = [getattr(m.r,name) for name in ("rbx","rbp","r12","r13","r14","r15")]
    saved_values = [m.a.variable(m.cpu.symbolizeRegister(reg)) for reg in saved_registers]
    inputs = [m.a.variable(m.cpu.symbolizeMemory(MemoryAccess(STATE+4*i,4))) for i in range(16)]
    straight(m, START, LOOP, ((STATE,STATE+64),(0x98fd20,0x98fd80)))
    if m.get("rax") != 10:
        raise ValueError("wrong round count")
    for i, (work, saved) in enumerate(zip(ROWS, ORIGINAL)):
        row = inputs[4*i:4*i+4]*2
        if i == 3:
            row[4] = row[4]+1
        equal(m, words(m, work), row, "input")
        equal(m, words(m, saved), row, "saved input")
    round_check(m, False)
    round_check(m, True)
    for remaining in range(10,0,-1):
        m.setreg("rax",remaining)
        straight(m, BRANCH-3, BRANCH)
        if m.step(BRANCH) != (LOOP if remaining>1 else FINISH) or m.get("rax")!=remaining-1:
            raise ValueError("incorrect loop edge")
    end = arbitrary_rows(m)
    straight(m, FINISH, RET, writes=((OUTPUT,OUTPUT+64),(STATE+48,STATE+52)))
    equal(m, [m.mem(OUTPUT+4*i,4) for i in range(16)],
          [inputs[i]+end[i//4][i%4] for i in range(16)], "feed forward")
    expected = list(inputs)
    expected[12] = expected[12]+1
    equal(m, [m.mem(STATE+4*i,4) for i in range(16)], expected, "next counter")
    equal(m,[m.cpu.getRegisterAst(reg) for reg in saved_registers],saved_values,"callee-saved")
    if m.step(RET)!=0x60000000 or m.get("rsp")!=STACK+8:
        raise ValueError("unexpected return")


def key_route(raw, opening):
    """From the linked Snow key and nonce operands to Poly1305::new."""
    from stream_route import reach
    base, key = STACK-8, STATE
    state, auth_key = base+0x7c, base+0x30
    m=Machine(raw)
    for name in ("rax","rbx","rcx","rdx","rsi","rdi","rbp","r8","r9","r10","r11","r13","r14"):
        m.cpu.symbolizeRegister(getattr(m.r,name))
    for i in range(16):
        m.cpu.symbolizeRegister(m.cpu.getParentRegister(getattr(m.r,f"ymm{i}")))
    for i in range(-640,512,8):
        m.cpu.symbolizeMemory(MemoryAccess(base+i,8))
    m.setreg("rsp",base)
    m.setreg("r12",key)
    key_bytes=[m.arbitrary(key+i) for i in range(32)]
    counter=m.a.variable(m.cpu.symbolizeRegister(m.r.r15))
    m.put(0x9b2028,1,1)  # cached AVX2 selection
    m.cpu.setConcreteMemoryAreaValue(0x98fd10,raw[0x98fd10:0x98fd80])
    pc=0x5067e if opening else 0x509be
    reach(m,pc,0x528d0)
    reach(m,0x528d0,0x54c80)
    if (m.get("rdi"),m.get("rsi"),m.get("rdx"))!=(state,auth_key,32):
        raise ValueError("wrong initial stream application")
    prefix=[m.a.bv(byte,8) for byte in b"expand 32-byte k"]
    nonce=[m.a.extract(i+7,i,counter) for i in range(0,64,8)]
    zeros=[m.a.bv(0,8)]
    initial=prefix+key_bytes+zeros*8+nonce
    m.equal(state,initial+zeros*65,"key, nonce, counter or initial stream cursor")
    m.equal(auth_key,zeros*32,"Poly1305 subkey input")
    # The bulk dispatcher is called with zero full blocks before the tail.
    reach(m,0x54c80,0x52da7)
    if m.fixed(m.mem(m.get("rsi")+16,8))!=0:
        raise ValueError("unexpected bulk work")
    sp=m.get("rsp")
    reads=((state,state+64),(0x98fd20,0x98fd40),(sp-128,base))
    writes=((sp-128,sp+0xc8),)
    straight(m,0x52da7,0x52de6,reads,writes)
    if m.step(0x52de6)!=0x53108:
        raise ValueError("bulk loop entered")
    straight(m,0x53108,0x53144,writes=writes)
    if m.step(0x53144)!=0x5353f:
        raise ValueError("bulk remainder entered")
    straight(m,0x5353f,0x5354e,writes=((state+48,state+52),))
    reach(m,0x5354e,START)
    if (m.get("rdi"),m.get("rsi"))!=(state,state+64):
        raise ValueError("incorrect block buffers")
    m.equal(state,initial,"incorrect block zero input")
    # Apply the separately proved block postcondition. Quantifying over all
    # returned bytes includes the exact RFC block for this key and nonce.
    block=[m.arbitrary(state+64+i) for i in range(64)]
    m.put(state+48,4,1)
    pc=m.ret()
    poly_call=0x506ea if opening else 0x50a27
    reach(m,pc,poly_call)
    if m.get("rsi")!=auth_key or m.get("rdi")!=base+0x100:
        raise ValueError("incorrect Poly1305 constructor arguments")
    m.equal(auth_key,block[:32],"incorrect Poly1305 one-time key")
    # Validate the linked indirect call against the ELF relocation.
    shoff=struct.unpack_from("<Q",raw,40)[0]
    stride,count=struct.unpack_from("<HH",raw,58)
    slots=[]
    for i in range(count):
        _,kind,_,_,off,size,_,_,_,entry=struct.unpack_from("<II4QII2Q",raw,shoff+i*stride)
        if kind==4 and entry==24:
            slots.extend(add for addr,info,add in struct.iter_unpack("<QQq",raw[off:off+size])
                         if addr==0x9b15b0 and info==8)
    if slots!=[0x56ee0]:
        raise ValueError("wrong Poly1305 relocation")
    m.put(0x9b15b0,8,slots[0])
    if m.step(poly_call)!=0x56ee0:
        raise ValueError("wrong Poly1305 constructor")


def check_image_ranges(raw):
    phoff = struct.unpack_from("<Q",raw,32)[0]
    stride, count = struct.unpack_from("<HH",raw,54)
    segments = [struct.unpack_from("<II6Q",raw,phoff+i*stride) for i in range(count)]
    for lo, hi, executable in ((0x5067e,0x56ee1,True),(0x98fd10,0x98fd80,False)):
        if not any(kind==1 and not flags&2 and bool(flags&1)==executable and offset==addr
                   and addr<=lo<hi<=addr+size for kind,flags,offset,addr,_,size,_,_ in segments):
            raise ValueError("expected read-only ELF mapping")


def native_vector(raw):
    """Run the exact routine and RIP-relative constants on an AVX2 host."""
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        (work/"block.bin").write_bytes(raw[START:RET+1])
        (work/"constants.bin").write_bytes(raw[0x98fd20:0x98fd80])
        (work/"block.S").write_text(
            '.text\n.balign 64\n.global block\nblock:\n.incbin "block.bin"\n'
            f'.org block+{0x98fd20-START}\n.incbin "constants.bin"\n'
            '.section .note.GNU-stack,"",@progbits\n')
        (work/"main.c").write_text("""
#include <stdint.h>
#include <stdio.h>
void block(uint32_t *, unsigned char *);
int main(void) {
    uint32_t state[16];
    unsigned char out[64];
    if (!__builtin_cpu_supports("avx2") || fread(state, 1, 64, stdin) != 64) return 1;
    block(state, out);
    return fwrite(out, 1, 64, stdout) != 64 || fwrite(state, 1, 64, stdout) != 64;
}
""")
        subprocess.run(["cc","main.c","block.S","-o","native"],cwd=work,check=True)
        key = bytes(range(32))
        nonce = bytes.fromhex("000000090000004a00000000")
        state = b"expand 32-byte k"+key+struct.pack("<I",1)+nonce
        answer = bytes.fromhex("10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4e"
                               "d2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e")
        result = subprocess.check_output([work/"native"],input=state)
        if result != answer+state[:48]+struct.pack("<I",2)+nonce:
            raise ValueError("RFC 8439 native block or next state differs")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    raw=parser.parse_args().service.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    check_image_ranges(raw)
    check(raw)
    for opening in (True,False):
        key_route(raw,opening)
    native_vector(raw)
    rejected=[]
    for offset, old, replacement, reason, verify in (
        (0x52c60,10,9,"wrong round count",check),
        (0x98fd40,3,2,"ymm",check),
        (0x52d96,0xc0,0xc8,"next counter",check),
        (0x509d7,0,1,"key, nonce, counter",lambda raw:key_route(raw,False)),
    ):
        if raw[offset]!=old:
            raise ValueError("unexpected mutation site")
        changed=bytearray(raw)
        changed[offset]=replacement
        try:
            verify(bytes(changed))
        except ValueError as error:
            if not str(error).startswith(reason):
                raise
            rejected.append(hex(offset))
        else:
            raise ValueError("accepted altered primitive")
    print(json.dumps({"service_sha256":digest,"entry":hex(START),"double_rounds":10,
                      "symbolic_words_per_round":32,"output_bytes":64,"native_rfc8439_vector":True,
                      "one_time_key_paths":["decrypt","encrypt"],
                      "rejected_mutations":rejected,"checker_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},indent=2))
