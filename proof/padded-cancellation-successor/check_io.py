"""Verify native stream transitions and receipt decisions in the padded successor endpoints."""
import argparse
import json
from pathlib import Path
import re
import runpy
import shlex
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODEL = HERE.parent / "padded-service-request-read/loop.py"
VALIDATOR = HERE / "validate.py"
POLICY_CHECK = HERE / "policy_guard.py"
PRELUDE_CHECK = HERE / "prelude_guard.py"
PROMPT_READ_CHECK = HERE / "prompt_read.py"
UTF8_CHECK = HERE / "prompt_utf8.py"
UTF8_RECEIPT = HERE.parent / "model-decoder/input-utf8-evidence.json"
ENCODER_CHECK = HERE / "request_encoder.py"
REGISTRATION_CHECK = HERE / "registration.py"
SYSCALL_CHECK = HERE / "socket_syscall.py"
STATUS_CHECK = HERE / "native_status.py"
ADAPTER_REFERENCE = HERE.parent / "padded-service-request-read/evidence.json"
compare = runpy.run_path(str(MODEL))["compare"]
selection = runpy.run_path(str(VALIDATOR))
GRAPH = HERE.parent / "machine/fp-controls/check_fp_controls.py"
CLIENT_RESTORE = HERE.parent / "padded-client-successor/restore.py"
MACHINE = HERE.parent / "padded-cancellation-observer/machine.py"



def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def disassemble(elf, pc, length):
    listing = subprocess.check_output([
        "objdump", "-d", f"--start-address={pc}", f"--stop-address={pc + length}", elf
    ], text=True)
    ops = {}
    for line in listing.splitlines():
        row = re.fullmatch(r"\s*([0-9a-f]+):\s+[0-9a-f]{8}\s+(\S+)\s*(.*)", line)
        if row:
            address, mnemonic, operands = row.groups()
            operands = operands.split("//")[0].strip()
            operands = re.sub(r"\b([0-9a-f]+) <[^>]+>$", lambda m: f"#0x{m[1]}", operands)
            mnemonic = {"b.cc": "b.lo", "b.cs": "b.hs"}.get(mnemonic, mnemonic)
            ops[int(address, 16) - pc] = (mnemonic, operands)
    require(set(ops) == set(range(0, length, 4)), "incomplete disassembly")
    return ops


def symbols(snapshot):
    rows = subprocess.check_output(["nm", "-nSC", snapshot], text=True).splitlines()
    def symbol(prefix, fragment="", exact=False):
        matches = [parts for line in rows if len(parts := line.split(maxsplit=3)) == 4
                   and (parts[3] == prefix if exact else parts[3].startswith(prefix)) and fragment in parts[3]]
        require(len(matches) == 1, f"ambiguous or missing symbol {prefix}")
        return tuple(int(value, 16) for value in matches[0][:2])
    return symbol, rows


def body(data, function):
    pc, size = function
    loads = runpy.run_path(str(MACHINE))["loads"]
    bodies = [segment[pc-base:pc-base+size] for base, (flags, segment, _) in loads(data)
              if flags & 1 and base <= pc and pc + size <= base + len(segment)]
    require(len(bodies) == 1, "function must be inside one executable segment")
    return bodies[0]


def function_graph(data, function, final_panic=None):
    pc, size = function
    graph_tools = runpy.run_path(str(GRAPH))
    words = {4*i: word for i, (word,) in enumerate(struct.iter_unpack("<I", body(data, function)))}
    if final_panic is not None:
        require(graph_tools["direct_call"](words[size-4], pc+size-4, final_panic), "unexpected final call")
        words[size-4] = 0xd65f03c0
    return graph_tools["caller_graph"](words), graph_tools["reachable"]


def service_adapters(snapshot, data, symbol):
    historical = json.loads(ADAPTER_REFERENCE.read_bytes())["symbols"]
    names = {"io_step": "confined_nitro::protocol::io_step",
             "convert": "<core::io::error::Error as core::convert::From<nix::errno::consts::Errno>>::from",
             "vs_read": "<vsock::VsockStream as alloc::io::read::Read>::read",
             "vs_write": "<vsock::VsockStream as core::io::write::Write>::write"}
    checked = {}
    for name, prefix in names.items():
        address, size = symbol(prefix)
        digest = selection["digest"](body(data, (address, size)))
        identity = {"pc": hex(address), "bytes": size, "sha256": digest}
        require(all(historical[name][k] == v for k,v in identity.items()),
                f"linked adapter differs from checked historical body: {name}")
        checked[name] = identity
    convert = symbol(names["convert"])[0]
    for name, syscall in [("vs_read","recv"), ("vs_write","send")]:
        ops = disassemble(snapshot, *symbol(names[name]))
        target = symbol("nix::sys::socket::"+syscall)[0]
        require(ops[0x18] == ("bl", f"#{target:#x}") and ops[0x28] == ("bl", f"#{convert:#x}"),
                "changed VSOCK adapter callee")
    return checked


def service_gates(data, serve, symbol, writer, ops):
    pc = serve[0]
    graph, reach = function_graph(data, serve, symbol("core::slice::index::slice_index_fail")[0])
    calls = {0x204: symbol("confined_boundary::operations::open::<")[0],
             0x284: symbol("<confined_producer::Producer<", "Handler>::invoke")[0],
             0x324: symbol("confined_boundary::operations::send::<")[0],
             0x350: writer[0], 0x3ac: symbol("confined_boundary::receipt::confirm::<", "VsockStream")[0]}
    for offset, target in calls.items():
        sites = [off for off, ins in ops.items() if ins == ("bl", f"#{target:#x}")]
        require(sites == [offset], "missing or repeated service call")
    require(calls.keys() <= reach(graph, 0), "unreachable checked operation")
    require(calls.keys().isdisjoint(reach(graph, 0, 0x138)), "bypassed full request")
    checks = {"open": (0x20c, 0x210, [0x284, 0x324, 0x350, 0x3ac]),
              "seal": (0x334, 0x338, [0x350, 0x3ac]),
              "write": (0x35c, 0x3a0, [0x3ac])}
    for label, (source, dest, downstream) in checks.items():
        require(dest in graph[source], f"missing {label} success edge")
        cut = {**graph, source: [t for t in graph[source] if t != dest]}
        require(set(downstream).isdisjoint(reach(cut, 0)), f"bypassed {label} gate")
    return {name: [hex(pc+start), hex(pc+end)] for name, (start, end, _) in checks.items()}


def sequence(instructions, at, *expected):
    require([instructions[at+4*i] for i in range(len(expected))] == list(expected),
            f"receipt operands or control at {at:#x}")


def service_confirmation(snapshot, symbol, data, serve_ops, solver):
    confirm = symbol("confined_boundary::receipt::confirm::<", "VsockStream")
    same = symbol("confined_boundary::same_digest")
    hash_pc = symbol("<confined_nitro::protocol::ReceiptHash", "sha256")[0]
    read = symbol("<vsock::VsockStream as alloc::io::read::Read>::read")[0]
    step = symbol("confined_nitro::protocol::io_step")[0]
    pc = confirm[0]
    op = disassemble(snapshot, *confirm)
    sequence(serve_ops, 0x3a0, ("mov","x0, x20"), ("mov","x1, x23"), ("mov","x2, x21"),
             ("bl", f"#{pc:#x}"), ("mov","w8, #0x2"), ("cmp","w0, #0x0"), ("cinc","w20, w8, ne"))
    sequence(op, 0x20, ("ldr","x21, [x0]"), ("mov","x19, x2"), ("mov","x20, x1"),
             ("mov","x22, xzr"), ("mov","w23, #0x4"), ("add","x24, sp, #0x20"),
             ("str","wzr, [sp, #32]"), ("stp","q0, q0, [sp]"), ("b", f"#{pc+0x54:#x}"))
    sequence(op, 0x7c, ("ldr","w22, [sp, #32]"), ("rev","w23, w22"), ("sub","w8, w23, #0x21"),
             ("cmn","w8, #0x20"), ("b.hs", f"#{pc+0xb0:#x}"), ("mov","w0, wzr"))
    sequence(op, 0xb0, ("mov","x24, xzr"), ("mov","x25, sp"), ("b", f"#{pc+0xcc:#x}"))
    sequence(op, 0xf4, ("mov","w8, #0x20000000"), ("cmp","w22, w8"), ("b.ne", f"#{pc+0x90:#x}"),
             ("subs","x1, x19, #0x4"), ("b.lo", f"#{pc+0x124:#x}"), ("add","x8, sp, #0x20"),
             ("add","x0, x20, #0x4"), ("bl", f"#{hash_pc:#x}"), ("mov","x0, sp"),
             ("add","x1, sp, #0x20"), ("bl", f"#{same[0]:#x}"), ("b", f"#{pc+0x94:#x}"))
    sequence(op, 0x94, ("ldp","x20, x19, [sp, #128]"), ("ldr","x25, [sp, #80]"),
             ("ldp","x22, x21, [sp, #112]"), ("ldp","x24, x23, [sp, #96]"),
             ("ldp","x29, x30, [sp, #64]"), ("add","sp, sp, #0x90"), ("ret",""))
    graph, reach = function_graph(data, confirm, symbol("core::slice::index::slice_index_fail")[0])
    require({i for i, edges in graph.items() if 0x94 in edges} == {0x90, 0x120},
            "unclassified receipt confirmation result")
    require(all(0x11c not in reach(graph, 0, required) for required in (0x7c, 0xf4, 0x110)),
            "receipt comparison bypasses a read or hash")
    require(same[1] == 40, "unexpected digest comparison size")
    sequence(disassemble(snapshot, *same), 0,
             ("ldp","x8, x11, [x1]"), ("ldp","x9, x10, [x0]"), ("ldp","x12, x13, [x1, #16]"),
             ("cmp","x9, x8"), ("ldp","x8, x9, [x0, #16]"), ("ccmp","x10, x11, #0x0, eq"),
             ("ccmp","x8, x12, #0x0, eq"), ("ccmp","x9, x13, #0x0, eq"), ("cset","w0, eq"), ("ret",""))
    guard = """(set-logic QF_BV)(declare-const n (_ BitVec 32))
    (assert (distinct (bvuge (bvsub n (_ bv33 32)) (_ bv4294967264 32))
                      (and (bvule (_ bv1 32) n) (bvule n (_ bv32 32)))))(check-sat)"""
    require(subprocess.check_output([solver,"-in"], text=True, input=guard).strip() == "unsat",
            "receipt length guard differs from 1..32")
    for start, end, base, cursor, widths in [(0x54,0x7c,"x24","x22",[4]), (0xcc,0xf4,"x25","x24",range(1,33))]:
        sequence(op, start, ("add", f"x1, {base}, {cursor}"), ("sub", f"x2, x23, {cursor}"),
                 ("mov","x0, x21"), ("bl", f"#{read:#x}"), ("bl", f"#{step:#x}"))
        # Normalize the allocated loop cursor for the common bit-vector decoder.
        loop = {i: (ins, re.sub(r"\b"+cursor+r"\b", "x22", args)) for i, (ins, args) in op.items()}
        for width in widths:
            params = solver, loop, pc, start+20, start, end, 0x90, "x23", width
            require(compare(*params)[0] == "unsat", f"unproved receipt read of {width} bytes")
        require(compare(*params, (start+24, "cbz", f"x1, #{pc+end:#x}"))[0] == "sat",
                "missed receipt read control")
    return dict(confirm_pc=hex(pc), header_bytes=4, checked_body_widths=32,
                comparison_words=4, refused_status=2, confirmed_status=3)


def response_identifier(data, snapshot, symbol, delivery_ops):
    # At receipt::deliver entry x2 addresses the caller's eight-byte pending ID.
    sequence(delivery_ops, 0x20, ("ldr","x8, [x2]"))
    sequence(delivery_ops, 0x44, ("stur","x8, [sp, #17]"), ("mov","w8, #0x1"), ("strb","w8, [sp, #16]"))
    sequence(delivery_ops, 0x108, ("add","x0, sp, #0x10"), ("mov","w1, w25"),
             ("mov","x2, x21"), ("mov","x3, x19"), ("mov","x4, x22"), ("mov","x5, x20"))
    unpack = symbol("confined_boundary::operations::unpack")
    pc = unpack[0]
    u = disassemble(snapshot, *unpack)
    sequence(u, 0x50, ("ldrb","w10, [x0]"), ("cbz", f"w10, #{pc+0x114:#x}"))
    sequence(u, 0x40, ("mov","x0, xzr"), ("ldr","x19, [sp, #16]"),
             ("ldp","x29, x30, [sp], #32"), ("ret",""))
    sequence(u, 0x15c, ("add","x1, x2, #0x4"), ("mov","x0, x4"), ("mov","x2, x19"),
             ("bl", f"#{symbol('memcpy')[0]:#x}"), ("mov","x1, x19"), ("mov","w0, #0x1"))
    graph, reach = function_graph(data, unpack, symbol("core::panicking::panic_bounds_check")[0])
    # The response tag written by deliver is 1, selecting the nonzero branch.
    require(graph[0x54] == [0x58, 0x114], "unexpected response tag branch")
    graph[0x54] = [0x58]
    copy = 0x168
    require(copy in reach(graph, 0) and copy not in reach(graph, 0, 0x54), "unbound response copy")
    require(0x17c not in reach(graph, 0, copy), "returned unpacked response without copying it")
    for i in range(8):
        off = 0x90 + i*16
        equal = off+16 if i < 7 else 0x130
        branch = ("b.ne", f"#{pc+0x40:#x}") if i < 7 else ("b.eq", f"#{pc+equal:#x}")
        sequence(u, off, ("ldrb", f"w8, [x2, #{5+i}]"), ("ldrb", f"w9, [x0, #{1+i}]"),
                 ("cmp", "w8, w9"), branch)
        source = off+12
        require(equal in graph[source], "missing equal-byte edge")
        cut = {**graph, source: [e for e in graph[source] if e != equal]}
        require(copy not in reach(cut, 0), f"response copy bypasses identifier byte {i}")
    return dict(unpack_pc=hex(pc), identifier_bytes=8, copy_pc=hex(pc+copy))


def client_delivery(data, snapshot, symbol, request, caller, solver):
    delivery = symbol("confined_boundary::receipt::deliver::<", "TcpStream")
    pc = delivery[0]
    ops = disassemble(snapshot, *delivery)
    graph, reach = function_graph(data, delivery)
    def gate(graph, reach, source, target, downstream):
        require(target in graph[source] and downstream in reach(graph, 0), "unreachable receipt gate")
        cut = {**graph, source: [node for node in graph[source] if node != target]}
        require(downstream not in reach(cut, 0), "bypass of required receipt edge")
    writer = symbol("confined_boundary::effects::write_frame::<", "TcpStream")
    targets = {0xf8: symbol("<confined_tee::noise::Primitives as confined_boundary::noise_nk::Primitives>::open")[0],
               0x120: symbol("confined_boundary::operations::unpack")[0],
               0x14c: symbol("<confined_nitro::protocol::ReceiptHash as confined_boundary::effects::Hash>::sha256")[0],
               0x160: writer[0], 0x1a4: symbol("memset")[0]}
    for off, dest in targets.items():
        sequence(ops, off, ("bl", f"#{dest:#x}"))
    sequence(ops, 0xd0, ("sub","x27, x27, #0x4"))
    sequence(ops, 0xe0, ("add","x5, x24, #0x4"), ("mov","x2, xzr"), ("mov","x4, xzr"),
             ("mov","x6, x27"), ("mov","x7, x21"))
    sequence(ops, 0xfc, ("tbz", f"w0, #0, #{pc+0x180:#x}"), ("cmp","x1, x19"),
             ("b.ne", f"#{pc+0x198:#x}"))
    sequence(ops, 0x124, ("mov","x26, x0"), ("mov","x25, x1"))
    sequence(ops, 0x13c, ("tbz", f"w26, #0, #{pc+0x1a8:#x}"), ("add","x8, sp, #0x10"),
             ("add","x0, x24, #0x4"), ("mov","x1, x27"))
    sequence(ops, 0x150, ("add","x1, sp, #0x10"), ("mov","x0, x23"),
             ("mov","w2, #0x20"), ("mov","w3, #0x20"))
    sequence(ops, 0x164, ("mov","w8, #0xff"), ("bics","wzr, w8, w0"),
             ("b.eq", f"#{pc+0x1d0:#x}"), ("mov","x0, x22"), ("mov","w1, wzr"),
             ("mov","x2, x20"), ("b", f"#{pc+0x1a4:#x}"))
    sequence(ops, 0x1a8, ("mov","x0, xzr"), ("mov","x1, x25"))
    sequence(ops, 0x1d0, ("mov","w0, #0x1"), ("b", f"#{pc+0x1ac:#x}"))
    # All return paths reach the common register-restore epilogue via one of the two tags.
    entry = 0x1ac
    require({off for off, edges in graph.items() if entry in edges} == {0x1a8, 0x1d4},
            "unclassified delivery return tag")
    require(all(ops[off][0] in {"ldp", "ldr", "add", "ret"} and
                not ops[off][1].startswith(("x0,", "w0,")) for off in range(entry+4, 0x1d0, 4)),
            "unclassified delivery epilogue")
    require({off for off, inst in ops.items() if inst[0] == "ret"} == {0x1cc}
            and 0x1cc not in reach(graph, 0, entry), "return outside checked epilogue")
    success = 0x1d0
    for source in (0x84, 0xa0, 0xb4, 0xc4, 0xcc, 0xfc, 0x104, 0x13c):
        gate(graph, reach, source, source+4, success)
    gate(graph, reach, 0x16c, success, success)
    addr = request[0]
    sequence(caller, 0x620, ("bl", f"#{pc:#x}"), ("cmp","x0, #0x1"), ("b.ne", f"#{addr+0x8bc:#x}"))
    sequence(caller, 0x680, ("ldr","x0, [sp, #504]"), ("mov","x1, x26"), ("mov","x2, x19"),
             ("bl", f"#{symbol('memcpy')[0]:#x}"))
    outer, reach = function_graph(data, request, symbol("core::panicking::panic_bounds_check")[0])
    gate(outer, reach, 0x5d4, 0x5d8, 0x620)
    gate(outer, reach, 0x628, 0x62c, 0x68c)
    w = disassemble(snapshot, *writer)
    wp = writer[0]
    tcp = symbol("<std::net::tcp::TcpStream as core::io::write::Write>::write")[0]
    step = symbol("confined_nitro::protocol::io_step")[0]
    sequence(w, 0x34, ("mov","x19, x2"), ("ldr","x21, [x0]"), ("mov","x20, x1"),
             ("mov","x22, xzr"), ("rev","w8, w19"), ("mov","w23, #0x4"),
             ("sub","x24, x29, #0x4"), ("stur","w8, [x29, #-4]"), ("b", f"#{wp+0x68:#x}"))
    sequence(w, 0x90, ("cbz", f"x19, #{wp+0xd4:#x}"), ("mov","x22, xzr"), ("b", f"#{wp+0xac:#x}"))
    epilogue = [("ldp","x20, x19, [sp, #64]"), ("ldp","x22, x21, [sp, #48]"),
                ("ldp","x24, x23, [sp, #32]"), ("ldp","x29, x30, [sp, #16]"),
                ("add","sp, sp, #0x50"), ("ret","")]
    sequence(w, 0xd4, ("mov","w0, #0xff"), *epilogue)
    sequence(w, 0xf0, ("mov","w0, #0x3"), *epilogue)
    sequence(w, 0x14, ("mov","w0, #0x4"), ("ret",""))
    wg, reach = function_graph(data, writer)
    require({i for i, ins in w.items() if ins[0] == "ret"} == {0x18, 0xec, 0x108},
            "unclassified receipt writer return")
    for start, end in [(0x14, 0x18), (0xd4, 0xec), (0xf0, 0x108)]:
        require(end not in reach(wg, 0, start), "receipt writer bypasses return tag")
    require(0xd4 not in reach(wg, 0, 0x90), "receipt writer bypasses header completion")
    require(0x90 not in reach(wg, 0, 0x68), "receipt writer bypasses header loop")
    for repeat, done, extent, base, total in [(0x68,0x90,4,"x24","x23"), (0xac,0xd4,32,"x20","x19")]:
        sequence(w, repeat, ("add", f"x1, {base}, x22"), ("sub", f"x2, {total}, x22"),
                 ("mov","x0, x21"), ("bl", f"#{tcp:#x}"), ("bl", f"#{step:#x}"))
        params = solver, w, wp, repeat+20, repeat, done, 0xf0, total, extent
        require(compare(*params)[0] == "unsat", "unproved receipt write transition")
        require(compare(*params, (repeat+24, "cbz", f"x1, #{wp+done:#x}"))[0] == "sat",
                "missed zero-progress receipt control")
    return dict(deliver_pc=hex(pc), gated_copy_pc=hex(addr+0x68c), receipt_bytes=36,
                delivery_success_edges=9, checked_writer_extents=[4,32],
                response_identifier=response_identifier(data, snapshot, symbol, ops))


def client_read(client, snapshot, solver):
    restored = runpy.run_path(str(CLIENT_RESTORE))
    data = client.read_bytes()
    restored["check_client"](data)
    snapshot.write_bytes(data)
    symbol, rows = symbols(snapshot)
    native_status = runpy.run_path(str(STATUS_CHECK))["verify"](snapshot, data, symbol, disassemble,
                                                               sequence, runpy.run_path(str(MACHINE))["loads"], rows, runpy.run_path(str(REGISTRATION_CHECK))["verify"], client=True)
    native_status["syscall_boundary"] = runpy.run_path(str(SYSCALL_CHECK))["verify"](
        snapshot, symbol, disassemble, sequence, client=True)
    reader = symbol("<confined_boundary::stream::Checked<", "TcpStream>> as confined_boundary::effects::Io>::read_exact")
    request = symbol("confined_nitro::protocol::request::<", "TcpStream")
    tcp = symbol("<std::net::tcp::TcpStream as alloc::io::read::Read>::read")[0]
    step = symbol("confined_nitro::protocol::io_step")[0]
    pc, size = reader
    ops = disassemble(snapshot, pc, size)
    for offset, expected in {
        0: ("cbz", f"x2, #{pc+0x74:#x}"), 4: ("stp", "x29, x30, [sp, #-48]!"),
        8: ("stp", "x22, x21, [sp, #16]"), 0xc: ("stp", "x20, x19, [sp, #32]"),
        0x10: ("mov", "x29, sp"), 0x14: ("ldr", "x21, [x0]"),
        0x18: ("mov", "x19, x2"), 0x1c: ("mov", "x20, x1"), 0x20: ("mov", "x22, xzr"),
        0x24: ("b", f"#{pc+0x38:#x}"), 0x38: ("add", "x1, x20, x22"),
        0x3c: ("sub", "x2, x19, x22"), 0x40: ("mov", "x0, x21"), 0x44: ("bl", f"#{tcp:#x}"),
        0x48: ("bl", f"#{step:#x}"), 0x60: ("mov", "w0, #0x1"), 0x7c: ("mov", "w0, wzr"),
    }.items():
        require(ops[offset] == expected, f"client read at {offset:#x}")
    epilogue = [("ldp", "x20, x19, [sp, #32]"), ("ldp", "x22, x21, [sp, #16]"),
                ("ldp", "x29, x30, [sp], #48"), ("ret", "")]
    for start in (0x64, 0x80):
        require([ops[start+4*i] for i in range(4)] == epilogue, "client return ABI")
    params = solver, ops, pc, 0x4c, 0x38, 0x60, 0x7c, "x19", 61474
    status, count = compare(*params)
    require(status == "unsat", "unproved client read transition")
    mutations = [(0x50, "cbz", f"x1, #{pc+0x60:#x}"), (0x5c, "b.hs", f"#{pc+0x38:#x}"),
                 (0x54, "add", "x22, x1, #0")]
    require(all(compare(*params, m)[0] == "sat" for m in mutations), "missed client read control")
    calls = disassemble(snapshot, *request)
    offsets = [i for i, ins in calls.items() if ins == ("bl", f"#{pc:#x}")]
    require(len(offsets) == 1, "ambiguous client response read")
    off = offsets[0]
    require(calls[off-8] == ("add", "x2, x24, #0x22") and calls[off-4] == ("mov", "x1, x19")
            and calls[off+4] == ("cbz", f"w0, #{request[0]+0x7d8:#x}"), "response read caller")
    return dict(sha256=restored["ELF_SHA"], native_status=native_status, reader_pc=hex(pc), request_call_pc=hex(request[0]+off),
                utf8=runpy.run_path(str(UTF8_CHECK))["verify"](data, symbol, runpy.run_path(str(MACHINE))["loads"], UTF8_RECEIPT, True),
                policy=runpy.run_path(str(POLICY_CHECK))["verify"](snapshot, symbol, disassemble, sequence, solver),
                prelude_gate=runpy.run_path(str(PRELUDE_CHECK))["verify"](snapshot, data, symbol, disassemble, sequence, function_graph),
                prompt_read=runpy.run_path(str(PROMPT_READ_CHECK))["verify"](snapshot, symbol, disassemble, sequence, solver),
                request_encoder=runpy.run_path(str(ENCODER_CHECK))["verify"](snapshot, symbol, disassemble, sequence, solver, request),
                delivery=client_delivery(data, snapshot, symbol, request, calls, solver),
                response_bytes=61474, return_instructions=count, rejected_changes=len(mutations))


def verify(elf, solver, launcher, client):
    receipt = selection["RECEIPT"]
    digest = selection["digest"]
    raw = receipt.read_bytes()
    require(digest(raw) == selection["RECEIPT_SHA256"], "unrecognized selection")
    data = elf.read_bytes()
    identity = json.loads(raw)["observed_elf"]
    selection["check_identity"](data, identity)
    with tempfile.TemporaryDirectory() as directory:
        snapshot = Path(directory) / "service"
        snapshot.write_bytes(data)
        executable = solver.resolve()
        if launcher:
            wrapper = Path(directory) / "run-solver"
            command = shlex.join([str(launcher.resolve()), str(executable)])
            wrapper.write_text(f'#!/bin/sh\nexec {command} "$@"\n')
            wrapper.chmod(0o700)
            executable = wrapper
        symbol, rows = symbols(snapshot)
        serve = symbol("<confined_boundary::issued::Ready<", ">>::serve::<")
        writer = symbol("confined_boundary::effects::write_frame::<", "VsockStream")
        read = symbol("<vsock::VsockStream as alloc::io::read::Read>::read")[0]
        write = symbol("<vsock::VsockStream as core::io::write::Write>::write")[0]
        step = symbol("confined_nitro::protocol::io_step")[0]
        ops = disassemble(snapshot, *serve)
        pc = serve[0]
        start = symbol("confined_nitro::protocol::serve_model::<")
        entry_calls = [off for off, inst in disassemble(snapshot, *start).items()
                       if inst == ("bl", f"#{pc:#x}")]
        require(len(entry_calls) == 1, "service-model entry must call this Ready::serve")
        drop_pcs = {int(parts[0], 16) for row in rows if len(parts := row.split(maxsplit=3)) == 4
                    and parts[3] == "core::ptr::drop_glue::<confined_boundary::noise_nk::Channel<confined_tee::noise::Primitives>>"}
        require(ops[0x330] in {("bl", f"#{addr:#x}") for addr in drop_pcs}, "missing channel drop")
        for offset, expected in {
            0x208: ("cmp", "x0, #0x1"), 0x20c: ("b.ne", f"#{pc+0x368:#x}"),
            0x328: ("mov", "w20, w0"), 0x32c: ("add", "x0, sp, #0x3c0"),
            0x334: ("tbz", f"w20, #0, #{pc+0x398:#x}"),
            0x354: ("mov", "w8, #0xff"), 0x358: ("bics", "wzr, w8, w0"),
            0x35c: ("b.eq", f"#{pc+0x3a0:#x}"),
        }.items():
            require(ops[offset] == expected, f"wrong service decision at offset {offset:#x}")
        adapters = service_adapters(snapshot, data, symbol)
        native_status = runpy.run_path(str(STATUS_CHECK))["verify"](snapshot, data, symbol, disassemble,
                                                                   sequence, runpy.run_path(str(MACHINE))["loads"], rows, runpy.run_path(str(REGISTRATION_CHECK))["verify"])
        runpy.run_path(str(SYSCALL_CHECK))["check_errno_range"](executable)
        native_status["syscall_boundary"] = runpy.run_path(str(SYSCALL_CHECK))["verify"](
            snapshot, symbol, disassemble, sequence, client=False)
        utf8 = runpy.run_path(str(UTF8_CHECK))["verify"](data, symbol, runpy.run_path(str(MACHINE))["loads"], UTF8_RECEIPT, False)
        gates = service_gates(data, serve, symbol, writer, ops)
        confirmation = service_confirmation(snapshot, symbol, data, ops, executable)
        facts = {}
        for name, function, repeat, done, stop, base, total, size, adapter in [
            ("request", serve, 0x110, 0x138, 0x1bc, "x26", "x20", 16425, read),
            ("response_header", writer, 0x68, 0x90, 0xf0, "x24", "x23", 4, write),
            ("response_body", writer, 0xac, 0xd4, 0xf0, "x20", "x19", 61470, write),
        ]:
            pc, length = function
            ops = disassemble(snapshot, pc, length)
            endpoint = "x25" if function == serve else "x21"
            call_operands = [("add", f"x1, {base}, x22"), ("sub", f"x2, {total}, x22"),
                        ("mov", f"x0, {endpoint}"), ("bl", f"#{adapter:#x}"), ("bl", f"#{step:#x}")]
            require([ops[repeat + 4*i] for i in range(5)] == call_operands, f"{name} call operands")
            post = repeat + 20
            params = executable, ops, pc, post, repeat, done, stop, total, size
            result, count = compare(*params)
            require(result == "unsat", f"unproved {name} return transition")
            require(ops[post + 4] == ("cbz", f"x1, #{pc+stop:#x}"), f"{name} zero-return branch")
            changed = post + 4, "cbz", f"x1, #{pc+done:#x}"
            require(compare(*params, changed)[0] == "sat", f"{name} missed zero-progress control")
            facts[name] = dict(bytes=size, function_pc=hex(pc), call_setup_pc=hex(pc+repeat),
                               return_instructions=count, zero_progress_control="sat")
        client_result = client_read(client, Path(directory) / "client", executable) if client else None
    inputs = [receipt, VALIDATOR, ADAPTER_REFERENCE, STATUS_CHECK, SYSCALL_CHECK, REGISTRATION_CHECK, UTF8_CHECK, UTF8_RECEIPT, MODEL, GRAPH, MACHINE, HERE.parent / "machine/check.py",
              HERE.parent / "compiler-pilot/check.py", Path(__file__).resolve()]
    report = dict(service=identity, service_utf8=utf8, loops=facts, service_success_edges=gates, service_receipt=confirmation,
                historical_adapter_matches=adapters, service_native_status=native_status,
                serve_model_call_pc=hex(start[0]+entry_calls[0]), solver_sha256=digest(solver.read_bytes()),
                objdump=subprocess.check_output(["objdump", "--version"], text=True).splitlines()[0],
                inputs_sha256={str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in inputs})
    if client_result:
        report["client_read"] = client_result
        report["inputs_sha256"][str(CLIENT_RESTORE.relative_to(ROOT))] = digest(CLIENT_RESTORE.read_bytes())
        for source in (ENCODER_CHECK, PROMPT_READ_CHECK, PRELUDE_CHECK, POLICY_CHECK, ROOT / "tee/boundary/src/policy.rs", ROOT / "tee/boundary/src/prompt.rs"):
            report["inputs_sha256"][str(source.relative_to(ROOT))] = digest(source.read_bytes())
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service", type=Path)
    parser.add_argument("solver", type=Path)
    parser.add_argument("--launcher", type=Path, help="optional launcher for the specified solver binary")
    parser.add_argument("--client", type=Path, help="also verify the selected successor client response reader")
    args = parser.parse_args()
    print(json.dumps(verify(args.service, args.solver, args.launcher, args.client), indent=2, sort_keys=True))
