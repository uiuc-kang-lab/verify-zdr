"""Bind the local receipt-completion cut to the selected x86 client."""
import hashlib
from importlib.metadata import version
import json
import lzma
from pathlib import Path
import struct

from capstone import CS_ARCH_X86, CS_MODE_64, Cs
from capstone.x86_const import X86_OP_IMM, X86_OP_MEM, X86_REG_RIP

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NATIVE = HERE.parent / "padded-x86-nitro"
CLIENT_SHA256 = "108970bd587d6717ce0c644cac67d2ee27af09578134f9c184596e8b69e0cca5"
FUNCTIONS = {"main": (0x1CAC90, 0xE22), "request": (0x1D09B0, 0x147B),
             "deliver": (0x1CA6E0, 0x231), "frame_writer": (0x1D2FF0, 0xFF)}
COMPLETE = (0x1CA89F, 0x1CA90A)
WRITER_CALL = 0x1CA898


def sha(data):
    return hashlib.sha256(data).hexdigest()


def decode(raw):
    if raw[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<H", raw, 18) != (62,):
        raise ValueError("expected a little-endian x86-64 ELF")
    table = struct.unpack_from("<Q", raw, 32)[0]
    size, count = struct.unpack_from("<HH", raw, 54)
    segments = [struct.unpack_from("<IIQQQQQQ", raw, table + i * size) for i in range(count)]
    decoder = Cs(CS_ARCH_X86, CS_MODE_64)
    decoder.detail = True
    functions = {}
    for name, (start, length) in FUNCTIONS.items():
        off, = (off + start - addr for kind, flags, off, addr, _, filesz, _, _ in segments
                if kind == 1 and flags & 1 and addr <= start and start + length <= addr + filesz)
        ops = {op.address: op for op in decoder.disasm(raw[off:off + length], start)}
        if sum(op.size for op in ops.values()) != length:
            raise ValueError(f"incomplete {name} disassembly")
        functions[name] = ops
    return functions


def target(op):
    arg, = op.operands
    if arg.type == X86_OP_IMM:
        return arg.imm
    if arg.type == X86_OP_MEM and arg.mem.base == X86_REG_RIP and not arg.mem.index:
        return op.address + op.size + arg.mem.disp
    return None


def expect(ops, sites):
    for pc, (mnemonic, arguments) in sites.items():
        op = ops[pc]
        if op.mnemonic != mnemonic or op.op_str != arguments:
            raise ValueError(f"changed {mnemonic} operands at {pc:x}")


def call_edge(ops, pc, callee, *, unique=False):
    op = ops[pc]
    if op.mnemonic != "call" or target(op) != callee:
        raise ValueError(f"changed call target at {pc:x}")
    if unique and sum(op.mnemonic == "call" and target(op) == callee for op in ops.values()) != 1:
        raise ValueError(f"multiple calls to {callee:x}")
    return (pc, pc + op.size)


def walk(ops, stages, skip=(), terminal_calls=(), event=None):
    """Follow every ordinary branch and returning call, retaining crossed stages."""
    pending = [(min(ops), 0)]
    visited = set()
    reached = set()
    while pending:
        state = pending.pop()
        if state in visited:
            continue
        visited.add(state)
        pc, step = state
        if pc not in ops:
            raise ValueError(f"branch left the function at {pc:x}")
        op = ops[pc]
        fall = pc + op.size
        if op.mnemonic in ("ret", "int3", "ud2") or (
            op.mnemonic == "call" and target(op) in terminal_calls
        ):
            continue
        if op.mnemonic.startswith("j"):
            jump = target(op)
            if jump not in ops:
                raise ValueError(f"unresolved local branch at {pc:x}")
            after = (jump,) if op.mnemonic == "jmp" else (jump, fall)
        else:
            after = (fall,)
        for dst in after:
            edge = (pc, dst)
            if edge in skip:
                continue
            stage = next((i for i, choices in enumerate(stages) if edge in choices), None)
            if stage is not None:
                if stage != step:
                    raise ValueError("completion stages skipped, reordered or repeated")
                reached.add(edge)
            advanced = step + int(stage is not None)
            if edge == event:
                if advanced != len(stages):
                    raise ValueError("event reached without a successful receipt")
                reached.add(edge)
            pending.append((dst, advanced))
    if not all(any(edge in reached for edge in choices) for choices in stages):
        raise ValueError("expected completion stage unreachable")
    if event is not None and event not in reached:
        raise ValueError("expected event edge unreachable")
    return len(visited)


def verify(functions, event=COMPLETE):
    main, request, deliver, writer = (functions[name] for name in FUNCTIONS)
    request_call = call_edge(main, 0x1CB8F3, 0x1D09B0, unique=True)
    deliver_call = call_edge(request, 0x1D1086, 0x1CA6E0, unique=True)
    writer_call = call_edge(deliver, WRITER_CALL, 0x1D2FF0, unique=True)
    # The three relocated slots are bound to open, unpack and SHA-256 by the
    # native request proof. The local receipt always offers a 32-byte digest.
    open_call = call_edge(deliver, 0x1CA80E, 0x5EE9D8)
    unpack_call = call_edge(deliver, 0x1CA84C, 0x5EE9E0)
    hash_call = call_edge(deliver, 0x1CA880, 0x5EE9E8)
    expect(deliver, {
        0x1CA818: ("test", "al, 1"), 0x1CA81A: ("je", "0x1ca8cc"),
        0x1CA820: ("cmp", "rdx, rbp"), 0x1CA828: ("jne", "0x1ca8e8"),
        0x1CA852: ("mov", "r12, rax"), 0x1CA866: ("test", "r12b, 1"),
        0x1CA86A: ("je", "0x1ca8f6"),
        0x1CA886: ("mov", "edx, 0x20"), 0x1CA88B: ("mov", "ecx, 0x20"),
        0x1CA89D: ("cmp", "al, 0xff"), 0x1CA89F: ("je", "0x1ca90a"),
        0x1CA8F6: ("xor", "eax, eax"), 0x1CA90A: ("mov", "eax, 1"),
    })
    expect(writer, {
        0x1D3019: ("mov", "bpl, 4"), 0x1D3022: ("mov", "rbx, rdx"),
        0x1D3030: ("xor", "r14d, r14d"), 0x1D3041: ("mov", "bpl, 3"),
        0x1D3050: ("cmp", "rax, 1"), 0x1D3054: ("jne", "0x1d30de"),
        0x1D305A: ("cmp", "r14, 4"), 0x1D305E: ("jae", "0x1d3092"),
        0x1D3082: ("jne", "0x1d3050"), 0x1D3084: ("test", "rdx, rdx"),
        0x1D3087: ("je", "0x1d30de"), 0x1D3089: ("add", "r14, rdx"),
        0x1D308C: ("cmp", "r14, 4"), 0x1D3090: ("jb", "0x1d3060"),
        0x1D3092: ("test", "rbx, rbx"), 0x1D3095: ("je", "0x1d30db"),
        0x1D3097: ("xor", "r14d, r14d"), 0x1D30A0: ("cmp", "rax, 1"),
        0x1D30A4: ("jne", "0x1d30de"), 0x1D30A6: ("cmp", "r14, rbx"),
        0x1D30A9: ("jae", "0x1d30db"), 0x1D30CC: ("jne", "0x1d30a0"),
        0x1D30CE: ("test", "rdx, rdx"), 0x1D30D1: ("je", "0x1d30de"),
        0x1D30D3: ("add", "r14, rdx"), 0x1D30D6: ("cmp", "r14, rbx"),
        0x1D30D9: ("jb", "0x1d30ab"), 0x1D30DB: ("mov", "bpl, 0xff"),
        0x1D30DE: ("mov", "eax, ebp"),
    })
    write_sites = {pc for pc, op in writer.items() if 0x1D3022 < pc < 0x1D3095
                   and any(op.reg_name(reg) in ("rbx", "ebx", "bx", "bl", "bh")
                           for reg in op.regs_access()[1])}
    if write_sites:
        raise ValueError("frame writer changed the fixed receipt length")
    return {
        "main": walk(main, [{request_call}], terminal_calls={0x5EEA98, 0x5EEA68}),
        "request": walk(request, [{deliver_call}], terminal_calls={0x5EEC30}),
        "deliver": walk(deliver, [{open_call}, {(0x1CA81A, 0x1CA820)}, {(0x1CA828, 0x1CA82E)},
                                  {unpack_call}, {(0x1CA86A, 0x1CA870)}, {hash_call},
                                  {writer_call}, {COMPLETE}], event=event),
        # RBX is 32 at the header completion gate and ordinary callees
        # preserve it. Therefore the empty-body shortcut is inapplicable.
        "frame_writer": walk(writer, [{(0x1D305E, 0x1D3092), (0x1D3090, 0x1D3092)},
                                       {(0x1D30A9, 0x1D30DB), (0x1D30D9, 0x1D30DB)}],
                              skip={(0x1D3095, 0x1D30DB)}),
    }


def main():
    archive = NATIVE / "nitro-client-x86.xz"
    raw = lzma.decompress(archive.read_bytes())
    if sha(raw) != CLIENT_SHA256:
        raise ValueError("different approved executable")
    inputs = [archive, Path(__file__).resolve()]
    decision = (NATIVE / "native-request-seal.json").read_bytes()
    for receipt_name, checker_name in (
        ("native-request-seal.json", "native_request_seal.py"),
        ("native-poly1305-evidence.json", "native_poly1305.py"),
        ("native-chacha-evidence.json", "native_chacha.py"),
    ):
        receipt, checker = NATIVE / receipt_name, NATIVE / checker_name
        evidence = json.loads(receipt.read_bytes())
        if evidence["client_sha256"] != CLIENT_SHA256 or evidence["checker_sha256"] != sha(checker.read_bytes()):
            raise ValueError(f"different predecessor machine proof: {receipt_name}")
        if "client_decision_sha256" in evidence and evidence["client_decision_sha256"] != sha(decision):
            raise ValueError("Poly1305 proof refers to a different native decision check")
        inputs.extend((receipt, checker))
    functions = decode(raw)
    verified = verify(functions)
    for event in ((0x1CA86A, 0x1CA870), (0x1CA89F, 0x1CA8A1)):
        try:
            verify(functions, event)
        except ValueError as error:
            if str(error) != "event reached without a successful receipt":
                raise
        else:
            raise ValueError("accepted a wrong completion edge")
    return {
        "client_sha256": CLIENT_SHA256,
        "capstone_package_version": version("capstone"),
        "completion_edge": [hex(pc) for pc in COMPLETE],
        "receipt_bytes": 36,
        "visited_control_states": verified,
        "rejected_event_edges": ["unpack_success_before_receipt", "receipt_failure"],
        "inputs_sha256": {str(path.relative_to(ROOT)): sha(path.read_bytes()) for path in inputs},
    }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
