"""Replay the enrolled fixture selector on both possible bits and arbitrary bytes."""
from hashlib import sha256

from check_recipient_slot_count import Machine
from host_task_lifecycle import require
from prepared_fixture_records import IMAGE, PIN, TEXT
from triton import EXCEPTION, Instruction


def replay(raw, bit):
    src, alt, dst, stack, end = 0x51000000, 0x52000000, 0x53000000, 0x54000008, 0x55000000
    m = Machine(raw)
    for name, value in (("rsi", src), ("rdx", alt), ("rcx", dst), ("rdi", bit), ("rsp", stack)):
        m.setreg(name, value)
    m.put(stack, 8, end)
    arrays = [[m.arbitrary(base + i) for i in range(97)] for base in (src, alt, dst)]
    pcs = []
    accesses = []
    pc = 0x1000
    while pc != end:
        require(0x1000 <= pc <= 0x1025 and len(pcs) < 876, "selector control flow differs")
        pcs.append(pc)
        m.setreg("rip", pc)
        ins = Instruction(pc, raw[pc:pc+15])
        require(m.cpu.processing(ins) == EXCEPTION.NO_FAULT, "unsupported selector instruction")
        for op, cells in (("read", ins.getLoadAccess()), ("write", ins.getStoreAccess())):
            for cell, _ in cells:
                ast = cell.getLeaAst()
                address = cell.getAddress() if ast is None else m.fixed(ast)
                accesses.append((op, address, cell.getSize()))
        pc = m.get("rip")
    expected = [(op, base+i, 1) for i in range(97)
                for op, base in (("read", src), ("read", alt), ("write", dst))]
    require(accesses == expected + [("read", stack, 8)], "selector memory trace differs")
    require(len(pcs) == 876 and m.get("rsp") == stack+8, "selector price or return differs")
    m.equal(dst, arrays[bit], "selected bytes differ")
    return pcs, accesses


if __name__ == "__main__":
    raw = IMAGE.read_bytes()
    require(sha256(raw).hexdigest() == PIN and raw[0x1000:0x1000+len(TEXT)] == TEXT,
            "selector image differs")
    require(replay(raw, 0) == replay(raw, 1), "public selector traces differ")
    # Skip the first XOR combining the candidates while preserving instruction length.
    wrong = bytearray(raw)
    wrong[0x100f:0x1012] = bytes.fromhex("0f1f00")
    try:
        replay(bytes(wrong), 1)
    except ValueError as exc:
        require(str(exc) == "selected bytes differ", "unexpected mutation rejection")
    else:
        raise ValueError("corrupt selection accepted")
    print("Both bits verified: 876 instructions, 194 byte loads, 97 byte stores, one return load.")
