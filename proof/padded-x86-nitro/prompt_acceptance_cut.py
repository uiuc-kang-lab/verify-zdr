"""Check the V2 prompt-completion cuts in the selected x86 client."""
import hashlib
from importlib.metadata import version
import json
import lzma
from pathlib import Path
import struct

from capstone import CS_ARCH_X86, CS_MODE_64, Cs, __version__ as capstone_version
from capstone.x86_const import X86_OP_IMM, X86_OP_MEM, X86_REG_RIP

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CLIENT_SHA256 = "108970bd587d6717ce0c644cac67d2ee27af09578134f9c184596e8b69e0cca5"
MAIN = 0x1CAC90
MAIN_END = MAIN + 0xE22
HANDSHAKE_OK = (0x1CB6D4, 0x1CB704)
PROMPT_READ = 0x1CB7B8
REQUEST = 0x1CB8F3
CUTS = {
    (0x1CB7D1, 0x1CB84E): ("prompt_read_refused", False),
    (0x1CB81C, 0x1CB81E): ("utf8_refused", False),
    (0x1CB88C, 0x1CB9A0): ("encoder_refused", False),
    (0x1CB88C, 0x1CB892): ("request_formed", True),
}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def disassemble(raw):
    if raw[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<H", raw, 18) != (62,):
        raise ValueError("expected a little-endian x86-64 ELF")
    table = struct.unpack_from("<Q", raw, 32)[0]
    size, count = struct.unpack_from("<HH", raw, 54)
    segments = [struct.unpack_from("<IIQQQQQQ", raw, table + i * size) for i in range(count)]
    offset, = (off + MAIN - addr for kind, flags, off, addr, _, filesz, _, _ in segments
               if kind == 1 and flags & 1 and addr <= MAIN and MAIN_END <= addr + filesz)
    decoder = Cs(CS_ARCH_X86, CS_MODE_64)
    decoder.detail = True
    instructions = {op.address: op for op in decoder.disasm(raw[offset:offset + MAIN_END - MAIN], MAIN)}
    if sum(op.size for op in instructions.values()) != MAIN_END - MAIN:
        raise ValueError("incomplete main disassembly")
    return instructions


def target(op):
    arg, = op.operands
    if arg.type == X86_OP_IMM:
        return arg.imm
    if arg.type == X86_OP_MEM and arg.mem.base == X86_REG_RIP and not arg.mem.index:
        return op.address + op.size + arg.mem.disp
    if op.mnemonic == "call" and op.address in (0x1CADAA, 0x1CAEDE, 0x1CAF9A, 0x1CB09A):
        return None  # Ordinary returning indirect calls in main.
    raise ValueError(f"unresolved target at {op.address:x}")


def successors(op):
    if op.mnemonic.startswith("j"):
        branch = target(op)
        if op.mnemonic == "jmp":
            return (branch,)
        return (branch, op.address + op.size)
    if op.mnemonic == "ret" or (op.mnemonic == "call" and target(op) in (0x5EEA98, 0x5EEA68)):
        return ()
    return (op.address + op.size,)


def verify(instructions, cuts):
    checks = ((0x1CB6BB, 0x1CFC70), (PROMPT_READ, 0x1C98B0), (REQUEST, 0x1D09B0))
    for pc, callee in checks:
        if instructions[pc].mnemonic != "call" or target(instructions[pc]) != callee:
            raise ValueError(f"changed call at {pc:x}")
    sites = {pc for pc, op in instructions.items()
             if op.mnemonic == "call" and target(op) == 0x1D09B0}
    if sites != {REQUEST}:
        raise ValueError("different request call sites")

    visited, reached = set(), set()
    pending = [(MAIN, False, False, None)]
    while pending:
        state = pending.pop()
        if state in visited:
            continue
        visited.add(state)
        pc, approved, reading, bit = state
        if pc == PROMPT_READ:
            if not approved or reading:
                raise ValueError("unauthorized or repeated prompt processing")
            reading = True
        if pc == REQUEST and bit is not True:
            raise ValueError("request reached without a positive disclosure")
        next_pcs = successors(instructions[pc])
        if not next_pcs and reading and bit is None:
            raise ValueError("ordinary prompt processing exited without a disclosure")
        for after in next_pcs:
            edge = (pc, after)
            if edge in cuts:
                if not reading or bit is not None:
                    raise ValueError("early or repeated disclosure")
                reached.add(edge)
                pending.append((after, approved, reading, cuts[edge][1]))
            else:
                pending.append((after, approved or edge == HANDSHAKE_OK, reading, bit))
    if reached != cuts.keys() or (REQUEST, True, True, True) not in visited:
        raise ValueError("expected reachable disclosure cuts and request")
    return len(visited)


def main():
    archive = HERE / "nitro-client-x86.xz"
    raw = lzma.decompress(archive.read_bytes())
    receipt = HERE / "native-client-admission.json"
    admission = json.loads(receipt.read_bytes())
    parent = HERE / "native_client_admission.py"
    if sha(raw) != CLIENT_SHA256 or admission["client_sha256"] != CLIENT_SHA256:
        raise ValueError("different approved executable")
    if sha(parent.read_bytes()) != admission["checker_sha256"]:
        raise ValueError("different admission checker")
    instructions = disassemble(raw)
    checked = verify(instructions, CUTS)

    accept = (0x1CB88C, 0x1CB892)
    early = {**CUTS, HANDSHAKE_OK: ("early", True)}
    controls = (
        ("omit_accept", {edge: cut for edge, cut in CUTS.items() if edge != accept},
         "request reached without a positive disclosure"),
        ("omit_read_refusal", {edge: cut for edge, cut in CUTS.items() if edge != (0x1CB7D1, 0x1CB84E)},
         "ordinary prompt processing exited without a disclosure"),
        ("publish_at_handshake", early, "early or repeated disclosure"),
    )
    rejected = []
    for name, cuts, expected in controls:
        try:
            verify(instructions, cuts)
        except ValueError as error:
            if str(error) != expected:
                raise
            rejected.append(name)
        else:
            raise ValueError(f"control survived: {name}")

    paths = (archive, receipt, parent, Path(__file__).resolve())
    return {
        "client_sha256": CLIENT_SHA256,
        "capstone_package_version": version("capstone"),
        "capstone_version": capstone_version,
        "checked_main_states": checked,
        "cuts": [{"from": hex(src), "to": hex(dst), "guard": guard, "disclosure": value}
                 for (src, dst), (guard, value) in CUTS.items()],
        "request_call": hex(REQUEST),
        "rejected_controls": rejected,
        "inputs_sha256": {str(path.relative_to(ROOT)): sha(path.read_bytes()) for path in paths},
    }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
