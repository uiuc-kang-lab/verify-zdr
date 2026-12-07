"""Symbolically check all output bytes of the measured x86 attestation preimage routines."""
import argparse
import hashlib
import json
from pathlib import Path
import struct

from triton import ARCH, EXCEPTION, Instruction, MemoryAccess, SOLVER_STATE, TritonContext

HERE = Path(__file__).resolve().parent
NOISE = b"Noise_NK_25519_ChaChaPoly_SHA256"
CONFIG = b"confined-tee/config/padded-v1\0one-request\0no-resume\0no-early-data\0"
DEPLOY = b"zdr-tee/deployment-identity/v1\0"
BIND = b"confined-tee/attested-channel/v1\0"
FUNCTIONS = {"configuration": (0x65c80, 0x65cff), "deployment": (0x65bf0, 0x65c73),
             "binding": (0x65d00, 0x65d66)}


def verify(raw, name):
    ctx = TritonContext(ARCH.X86_64)
    ast = ctx.getAstContext()
    reg = ctx.registers
    start, end = FUNCTIONS[name]
    phoff = struct.unpack_from("<Q", raw, 32)[0]
    stride, count = struct.unpack_from("<HH", raw, 54)
    segments = [struct.unpack_from("<II6Q", raw, phoff + i * stride) for i in range(count)]

    def static(addr, size, executable=False):
        [offset] = [off + addr - base for kind, flags, off, base, _, length, _, _ in segments
                    if kind == 1 and not flags & 2 and (not executable or flags & 1)
                    and base <= addr <= base + length - size]
        return raw[offset:offset+size]

    stack, output = 0x40001008, 0x50000000
    ctx.setConcreteRegisterValue(reg.rsp, stack)
    ctx.setConcreteRegisterValue(reg.rdi, output)
    allowed_reads = []
    writes = set()

    def byte_inputs(register, address, size):
        ctx.setConcreteRegisterValue(register, address)
        allowed_reads.append(range(address, address + size))
        return [ast.variable(ctx.symbolizeMemory(MemoryAccess(address+i, 1))) for i in range(size)]

    def word_inputs(register):
        value = ast.variable(ctx.symbolizeRegister(register))
        return [ast.extract(i+7, i, value) for i in (24, 16, 8, 0)]

    domain = {"configuration": CONFIG + NOISE, "deployment": DEPLOY, "binding": BIND + NOISE}[name]
    expected = [ast.bv(b, 8) for b in domain]
    if name == "configuration":
        expected += word_inputs(reg.esi) + word_inputs(reg.edx)
    elif name == "deployment":
        expected += byte_inputs(reg.rsi, 0x51000000, 128)
    else:
        for i, register in enumerate([reg.rsi, reg.rdx, reg.rcx]):
            expected += byte_inputs(register, 0x51000000 + i * 0x1000, 32)

    code = static(start, end-start, True)
    pc = start
    steps = 0
    while pc < end:
        ins = Instruction(pc, code[pc-start:pc-start+15])
        ctx.disassembly(ins)
        size = ins.getSize()
        if pc + size == end and ins.getDisassembly() == "ret":
            break
        if ins.getDisassembly().split()[0] not in {"mov", "movabs", "movups", "movaps", "shr"}:
            raise ValueError("unexpected instruction")
        # RIP-relative constants are immutable ELF data and have no relocations
        # in these ranges in the identified build.
        for operand in ins.getOperands():
            if hasattr(operand, "getBaseRegister") and operand.getBaseRegister() == reg.rip:
                addr = (pc + size + operand.getDisplacement().getValue()) % (1 << 64)
                length = operand.getSize()
                ctx.setConcreteMemoryAreaValue(addr, static(addr, length))
                allowed_reads.append(range(addr, addr+length))
        if ctx.processing(ins) != EXCEPTION.NO_FAULT:
            raise ValueError("instruction semantics unavailable")
        for cell, _ in ins.getLoadAccess():
            addr = cell.getAddress()
            if (cell.getLeaAst().isSymbolized() or
                not all(any(k in span for span in allowed_reads) or (stack-128 <= k < stack and k in writes)
                        for k in range(addr, addr+cell.getSize()))):
                raise ValueError("undeclared or uninitialized read")
        for cell, _ in ins.getStoreAccess():
            addr = cell.getAddress()
            span = range(addr, addr+cell.getSize())
            if cell.getLeaAst().isSymbolized() or not all(
                    stack-128 <= k < stack or output <= k < output+len(expected) for k in span):
                raise ValueError("unexpected write")
            writes.update(span)
        pc += size
        steps += 1
    else:
        raise ValueError("missing return")
    if not set(range(output, output+len(expected))) <= writes:
        raise ValueError("incomplete output")
    differences = [ast.distinct(ctx.getMemoryAst(MemoryAccess(output+i, 1)), b)
                   for i, b in enumerate(expected)]
    differences.append(ast.distinct(ctx.getRegisterAst(reg.rax), ast.bv(output, 64)))
    _, status, _ = ctx.getModel(ast.lor(differences), status=True)
    if status != SOLVER_STATE.UNSAT:
        raise ValueError("different preimage or return pointer")
    return {"entry": hex(start), "instructions_before_return": steps, "verified_output_bytes": len(expected)}


def check(path):
    raw = path.read_bytes()
    pin = hashlib.sha256(raw).hexdigest()
    image = json.loads((HERE/"image-evidence.json").read_bytes())
    if pin != image["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured binary")
    results = {name: verify(raw, name) for name in FUNCTIONS}
    controls = {}
    for name, old, new in [("binding", "0f104210", "0f104200"),
                           ("configuration", "887068", "885068"),
                           ("deployment", "0f104660", "0f104650")]:
        # Code in the first executable PT_LOAD is identity mapped in this ELF.
        first, limit = FUNCTIONS[name]
        pattern = bytes.fromhex(old)
        if raw[first:limit].count(pattern) != 1:
            raise ValueError(f"missing control instruction in {name}")
        changed = raw[:first]+raw[first:limit].replace(pattern, bytes.fromhex(new))+raw[limit:]
        try:
            verify(changed, name)
        except ValueError as e:
            if str(e) != "different preimage or return pointer":
                raise
        else:
            raise ValueError(f"accepted altered {name}")
        controls[name] = hex(raw.index(pattern,first,limit))
    return {"service_sha256":pin,"functions":results,"rejected_operand_changes":controls}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    print(json.dumps(check(parser.parse_args().service), sort_keys=True, indent=2))
