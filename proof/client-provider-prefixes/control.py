"""Build first-request control flow from the six pinned AArch64 symbol bodies."""
from collections import defaultdict, deque
import hashlib
import json
import struct
import sys
from pathlib import Path

from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN, CS_GRP_CALL, CS_GRP_JUMP, CS_GRP_RET

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "proof/native-client-record-sites"))
import sites

# The index is the new phase. A rejected opening branches from the same
# previously unclassified wrapper return as an accepted opening.
PHASES = ("start", "seal_enter", "encrypt_issue", "encrypt_return", "seal_clear",
          "seal_return", "open_enter", "decrypt_issue", "decrypt_return", "open_clear",
          "open_return", "accept", "reject")
ENCRYPT = 0x5149B8
DECRYPT = 0x514534
TABLE = 0x5F0D50
SET = 0x514518
NONRETURN = {0x574F60, 0x571354, 0x575D44, 0x574EDC}
TERMINAL = "returned"
STOP = "nonreturn"
READS = ((0x513908, "ldr", "x28, [x27, #0x20]"),
         (0x513914, "ldr", "x8, [x27, #0x28]"),
         (0x513810, "ldr", "x28, [x27, #0x20]"),
         (0x51381C, "ldr", "x9, [x27, #0x30]"))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def native_edges(data, seal, opening):
    require(sites.sha(data) == sites.CLIENT, "different selected ELF")
    old = sites.graph(data)
    shapes = [(sites.REQUEST, 1184), (sites.FINISH, 396)]
    for record, names in ((seal, ("client_writer_seal", "client_snow_encrypt")),
                          (opening, ("client_open", "client_decrypt"))):
        for name in names:
            row = record["symbols"][name]
            addr, size = int(row["pc"], 16), row["bytes"]
            require(sites.sha(sites.code(data, addr, size)) == row["sha256"], "changed " + name)
            shapes.append((addr, size))
    tables = [blob[TABLE + 32 - start:TABLE + 56 - start] for start, flags, blob in sites.segments(data)
              if flags == 6 and start <= TABLE + 32 and TABLE + 56 <= start + len(blob)]
    require(len(tables) == 1 and struct.unpack("<QQQ", tables[0]) == (SET, ENCRYPT, DECRYPT),
            "wrong selected cipher slots")
    decoder = Cs(CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    body = {}
    for start, size in shapes:
        for ins in decoder.disasm(sites.code(data, start, size), start):
            require(ins.address not in body, "overlapping functions")
            body[ins.address] = ins
        require(all(pc in body for pc in range(start, start + size, 4)), "undecoded function")
    for pc, mnemonic, operand in READS:
        require((body[pc].mnemonic, body[pc].op_str) == (mnemonic, operand), "different vtable load")
    slots = {0x513910: ("x28", SET), 0x513938: ("x8", ENCRYPT), 0x513950: ("x28", SET),
             0x513818: ("x28", SET), 0x513844: ("x9", DECRYPT), 0x513854: ("x28", SET)}
    links = {sites.FINISH_CALL: sites.FINISH, sites.SEAL_CALL: sites.SEAL, sites.OPEN_CALL: sites.OPEN,
             0x513938: ENCRYPT, 0x513844: DECRYPT}
    returns = {0x38589C: sites.FINISH_RETURN, 0x513984: sites.SEAL_RETURN, 0x5138A0: sites.OPEN_RETURN,
               0x514D70: 0x51393C, 0x514984: 0x513848, 0x38420C: TERMINAL}

    edges = []
    def edge(a, b, mark="start"):
        edges.append((a, b, PHASES.index(mark)))

    def helper(pc, dest):
        # A distinct suspended location preserves this call's continuation.
        outside = f"external-{pc:x}"
        edge(pc, outside)
        edge(outside, outside)
        event = {0x513950: "seal_clear", 0x513854: "open_clear"}.get(pc, "start")
        edge(outside, dest, event)

    for pc, ins in body.items():
        op = ins.mnemonic
        if op in ("bl", "blr"):
            if op == "blr":
                require(pc in slots and ins.op_str == slots[pc][0], "unresolved indirect call")
                target = slots[pc][1]
            else:
                target = sites.target(ins)
            if pc in links:
                require(links[pc] == target, "incorrect call target")
                mark = {sites.SEAL_CALL: "seal_enter", 0x513938: "encrypt_issue",
                        sites.OPEN_CALL: "open_enter", 0x513844: "decrypt_issue"}.get(pc, "start")
                edge(pc, target, mark)
            elif target in NONRETURN:
                edge(pc, STOP)
            else:
                require(target not in body, "missing internal call")
                helper(pc, pc + 4)
        elif op == "ret":
            require(pc in returns and ins.op_str == "", "unknown return")
            mark = {0x513984: "seal_return", 0x5138A0: "open_return",
                    0x514D70: "encrypt_return", 0x514984: "decrypt_return"}.get(pc, "start")
            edge(pc, returns[pc], mark)
        elif op == "b":
            target = sites.target(ins)
            if pc == 0x383F88:
                require(target == 0x38266C, "different guard's tail return")
                helper(pc, TERMINAL)
            else:
                edge(pc, target)
        elif op.startswith("b.") or op in ("cbz", "cbnz", "tbz", "tbnz"):
            edge(pc, pc + 4, "accept" if pc == sites.OPEN_RETURN else "start")
            edge(pc, sites.target(ins), "reject" if pc == sites.OPEN_RETURN else "start")
        else:
            require(not {CS_GRP_JUMP, CS_GRP_CALL, CS_GRP_RET}.intersection(ins.groups)
                    and op not in ("eret", "svc", "hvc", "smc", "brk", "hlt"), "unclassified control transfer")
            edge(pc, pc + 4)
    edge(STOP, STOP)
    require(all(not isinstance(dst, int) or dst in body for _, dst, _ in edges), "edge escaped selected ranges")
    return edges, len(body), old


def certificate(edges):
    by_source = defaultdict(list)
    for source, dest, mark in edges:
        by_source[source].append((dest, mark))
    reachable = defaultdict(set)
    pending = deque([(sites.REQUEST, 0)])
    while pending:
        pc, phase = pending.popleft()
        if phase in reachable[pc]:
            continue
        reachable[pc].add(phase)
        for dest, mark in by_source[pc]:
            if mark:
                previous = 10 if mark == PHASES.index("reject") else mark - 1
                require(phase == previous, "out-of-order native operation at " + str(pc))
            pending.append((dest, mark or phase))
    require(reachable[TERMINAL] == {0, 5, 11, 12}, "changed ordinary return phases")
    require(all(pc in reachable for pc in by_source), "missing reachable node")
    nodes = sorted(reachable, key=lambda x: (isinstance(x, str), x))
    ids = {pc: i for i, pc in enumerate(nodes)}
    masks = [[p in reachable[pc] for p in range(len(PHASES))] for pc in nodes]
    encoded = [(ids[a], ids[b], mark) for a, b, mark in edges]
    graph_hash = hashlib.sha256(json.dumps([nodes, encoded], separators=(",", ":")).encode()).hexdigest()
    return ids[sites.REQUEST], masks, encoded, graph_hash, reachable
