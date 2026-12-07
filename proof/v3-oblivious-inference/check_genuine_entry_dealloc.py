"""Replay the enrolled authenticated deadline-string free for reviewed allocator classes."""
import argparse
from hashlib import sha256
from pathlib import Path

from triton import MemoryAccess
from check_genuine_entry import DIRECT_CLIENT, FREE, Image, STACK, machine, require, step, substitute

CALL, RETURN = 0xa7ec4e, 0xa7ec54
USER, CACHE, TLS = 0x64010100, 0x65001000, 0x62000000
VERIFY, FREE_CHUNK = 0xdb98b0, 0xdbb9a0


def symbol(m, address, width):
    return m.a.variable(m.cpu.symbolizeMemory(MemoryAccess(address, width)))


def instruction_count(nodes, matching, secondary, full, prior_fast):
    verification = 0
    if matching:
        verification = 14 if nodes==0 else 19+14*nodes
    return 66 + 8*secondary + verification + 41*full + 2*prior_fast


def replay(image, size, nodes, matching, secondary, full, prior_fast):
    require(size in (32, 48, 64, 128) and 0 <= nodes <= 7, "unreviewed chunk or tcache population")
    require(not prior_fast or full, "fastbin unused on cache insertion")
    m = machine(image, CALL, 0xdbe900)
    for addr in (0xeab878, 0xeac0d8):
        m.put(addr, 8, image.relative[addr])
    index = (size-32)//16
    chunk = USER-16
    arena = 0x64000040 if secondary else 0xeb41c0
    count = CACHE+2*index
    head = CACHE+128+8*index
    fast = arena+8*(index+2)
    chain = [0x64113000+0x100*i for i in range(nodes)]
    old = chain[0] if chain else 0
    old_fast = 0x64114000 if prior_fast else 0
    m.setreg("rsp", STACK+8)
    m.setreg("fs", TLS)
    m.setreg("rdi", USER)
    m.cpu.symbolizeRegister(m.r.rsi)  # All capacities, including every valid caller capacity.
    m.setreg("rdx", 1)
    preserved = {}
    for reg in ("rbx", "rbp", "r12", "r13", "r14", "r15"):
        register = getattr(m.r, reg)
        m.cpu.symbolizeRegister(register)
        preserved[reg] = m.cpu.getRegisterAst(register)
    errno = symbol(m, TLS-56, 4)
    m.put(TLS-40, 8, CACHE)
    m.put(USER-8, 8, size | 1 | (4 if secondary else 0))
    m.put(chunk+size+8, 8, 33)
    m.put(0xeb4150, 8, 0)
    m.put(0x64000000, 8, arena)
    m.put(0xeb4188, 8, 64)
    m.put(0xeb4198, 8, nodes if full else nodes+1)
    m.put(0xebdfd0, 1, 128)
    m.put(0xebdfcc, 4, 0)
    m.put(0xeb4a58, 1, 1)
    m.put(arena+0x888, 8, 0x100000)
    m.put(fast, 8, old_fast)
    m.put(count, 2, nodes)
    m.put(head, 8, old)
    for addr, nxt in zip(chain, chain[1:]+[0]):
        m.put(addr, 8, (addr>>12)^nxt)
    for offset in range(0, size-8, 8):
        symbol(m, USER+offset, 8)
    key = symbol(m, 0xebdfa8, 8)
    word = m.mem(USER+8, 8)
    compared = key if matching else m.a.ite(word==key, key^m.a.bv(1, 64), word)
    m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(compared), MemoryAccess(USER+8, 8))

    stores = [(STACK-256, STACK+8), (TLS-56, TLS-52), (USER, USER+16),
              (head, head+8), (count, count+2), (fast, fast+8), (arena+8, arena+12)]
    require(step(m, CALL, stores)==FREE, "changed caller target")
    pc = FREE
    pcs = []
    while pc != RETURN:
        require(len(pcs)<400 and (pc in (FREE, 0xd418a0) or 0xdbe700<=pc<0xdbe8fa or
                VERIFY<=pc<0xdb9916 or FREE_CHUNK<=pc<=0xdbba5a), "unreviewed allocator transfer")
        pcs.append(pc)
        pc = step(m, pc, stores)
    require(pcs.count(VERIFY)==int(matching) and pcs.count(0xdb98e0)==(nodes if matching else 0),
            "incorrect key comparison or chain walk")
    require(pcs.count(FREE_CHUNK)==int(full), "incorrect cache capacity decision")
    require(m.get("rsp")==STACK+8, "incorrect caller stack")
    for reg, incoming in preserved.items():
        m.require(m.cpu.getRegisterAst(getattr(m.r, reg))==incoming, "changed callee-saved register")
    m.require(m.mem(TLS-56, 4)==errno, "changed errno")
    require(m.fixed(m.mem(count, 2))==nodes+int(not full), "incorrect bin population")
    require(m.fixed(m.mem(head, 8))==(old if full else USER), "incorrect cache head")
    require(m.fixed(m.mem(fast, 8))==(chunk if full else old_fast), "incorrect fastbin head")
    require(m.fixed(m.mem(USER, 8))==((USER>>12)^(old_fast if full else old)), "incorrect link encoding")
    m.require(m.mem(USER+8, 8)==(compared if full else key), "incorrect stored key")
    return pcs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    image = Image(parser.parse_args().client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT, "different enrolled client")
    for nodes in range(8):
        for matching in (False, True):
            for secondary in (False, True):
                for full, prior_fast in ((False, False), (True, False), (True, True)):
                    size = (32, 48, 64, 128)[nodes%4]
                    pcs = replay(image, size, nodes, matching, secondary, full, prior_fast)
                    expected = instruction_count(nodes, matching, secondary, full, prior_fast)
                    require(len(pcs)==expected, f"count {len(pcs)} vs {expected} for {(nodes,matching,secondary,full,prior_fast)}")
    for pc, old, new, reason, matching, full in (
        (0xdbe7d4, "48395f08", "48395f00", "data-dependent", False, False),
        (0xdbe7f6, "83c001", "83c002", "incorrect bin population", False, False),
        (0xdb98e7, "48c1ee0c", "48c1ee0d", "unreviewed allocator transfer", True, False),
        (0xdbe7ed, "0f83", "0f87", "incorrect cache capacity decision", False, True),
    ):
        mutated = substitute(image, pc, bytes.fromhex(old), bytes.fromhex(new))
        try:
            replay(mutated, 32, 2, matching, False, full, False)
        except ValueError as error:
            require(reason in str(error), f"unexpected mutation failure: {error}")
        else:
            raise ValueError("mutated free accepted")
    print("All 96 allocator configurations and four negative controls passed.")


if __name__=="__main__":
    main()
