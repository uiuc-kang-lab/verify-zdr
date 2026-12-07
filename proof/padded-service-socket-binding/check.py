"""Track the padded worker's accepted VSOCK result through its service handoff."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

PROOF = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROOF / "model-decoder"))
from accepted_socket_machine import Address, analyze, def_sites, path_to
from kv_lifetime_machine import decoded, require

SERVICE = "b200063f434a9eef2ecd32ea1501d155d26c2beaa57f830451ff653ef6220e18"


def stack(offset):
    return Address("stack", offset)


def check(data):
    require(hashlib.sha256(data).hexdigest() == SERVICE, "unexpected service executable")
    loader = runpy.run_path(str(PROOF / "padded-cancellation-observer/machine.py"))["loads"]
    segments = list(loader(data))

    def function(base, size):
        bodies = [block[base-start:base-start+size] for start, (flags, block, _) in segments
                  if flags & 1 and start <= base and base + size <= start + len(block)]
        require(len(bodies) == 1, "unmapped code")
        return decoded(bodies[0], base)
    session = function(0xb07cc8, 0xa34)
    accept = function(0xb0f48c, 0xc0)

    return handoff(session, accept)


def handoff(session, accept):
    def word(code, pc, expected):
        ins = code[pc]
        require(ins.mnemonic + " " + ins.op_str == expected, f"instruction at {pc:#x}")

    # Neither of these Rust divergence routines has an ordinary return.
    for pc, target in [(0xb082fc, 0xb913a0), (0xb084a8, 0xb96120)]:
        word(session, pc, f"bl #{target:#x}")
        del session[pc]

    require(all(i.mnemonic != "bl" or i.operands[0].imm not in (0xb95330, 0xb946c0, 0xb905b0)
                for i in session.values()), "unexpected legacy nonreturn summary")
    for register, first, last, offset in [
        ("x24", 0xb07db8, 0xb07dc4, 0x258), ("x26", 0xb07e78, 0xb07e84, 0x350)
    ]:
        word(session, first, f"add {register}, sp, #0x10, lsl #12")
        word(session, last, f"add {register}, {register}, #{offset:#x}")
        for cut, source in [(last, first), (0xb08448, last)]:
            require(def_sites(session, register, 0xb07cfc, cut) == {source}, f"stack base {register} at {cut:#x}")
    require(def_sites(session, "sp", 0xb07cfc, 0xb08448) == {None}, "unstable frame")
    initial = {"sp":stack(0), "x24":stack(0x10258), "x26":stack(0x10350),
               ("cell", 0x10354):"listener"}
    slots = {offset:4 for offset in (0x10354, 0x10294, 0x10298, 0x1029c)}
    slots[0x21418] = 8
    entry, unknown, calls = analyze(session, 0xb08448, 0xb08460, initial, slots)
    args = entry[0xb08460]
    require(not unknown and not calls and args.get("x0") == stack(0x10294)
            and args.get(("cell", 0x10294)) == "listener" and args.get("x8") == stack(0x10350),
            "accept operands")
    word(session, 0xb08460, "bl #0xb0f48c")
    local = {"sp":stack(2048), "x0":Address("listener"), "x8":stack(0)}
    layout = {0:4, 4:4, 2012:4}
    before, unknown, calls = analyze(accept, 0xb0f48c, 0xb0f4c8, local, layout)
    args = before[0xb0f4c8]
    require(not unknown and not calls and [args.get(f"x{i}") for i in range(4)] ==
            ["listener",stack(1996),stack(2012),0x80000] and args.get(("cell",2012)) == 16,
            "accept4 arguments")
    word(accept, 0xb0f4c8, "bl #0xb8a794")
    word(accept, 0xb0f4cc, "tbnz w0, #0x1f, #0xb0f4f4")
    # Ordinary libc return with a nonnegative fd. Keep only ABI-preserved registers.
    preserved = {k:v for k,v in args.items() if k in ("sp","x19","x20","x29")}
    success, unknown, calls = analyze(accept, 0xb0f4d0, 0xb0f4f0,
                                      preserved | {"x0":"accepted"}, layout)
    result = success[0xb0f4f0]
    require(not unknown and not calls and result.get(("cell",0)) == 0
            and result.get(("cell",4)) == "accepted", "success object")
    word(accept, 0xb0f4f0, "ret ")
    word(session, 0xb08464, "ldr w8, [x26]")
    word(session, 0xb08468, "cbz w8, #0xb084ac")
    require(0xb0846c not in path_to(session, 0xb08468, 0xb085ec), "error reaches service")
    resumed = initial | {("cell",0x10354):"accepted", "x22":"listener"}
    require(entry[0xb08460].get("x22") == "listener", "saved listener")
    end, unknown, calls = analyze(session, 0xb084ac, 0xb085ec, resumed, slots)
    expected = {0xb084b8:0xb909bc, 0xb084c8:0xb12d78, 0xb08554:0xb3df14,
                0xb08588:0xb8e010, 0xb085cc:0xb0cb60}
    require(not unknown and dict(calls) == expected, "unclassified frame writes or calls")
    for pc, values in [
        (0xb084b8, {"x0":"listener"}), (0xb084c8, {"x8":stack(0x10350)}),
        (0xb08554, {"x8":stack(0x21440)}),
        (0xb08588, {"x0":stack(0x10368), "x1":stack(0x21458), "x2":0x11050}),
        (0xb085ec, {"x0":stack(0x10298), ("cell",0x10298):"accepted",
                    ("cell",0x1029c):"accepted", ("cell",0x21418):stack(0x1029c), "x3":stack(0x10350)})]:
        require(all(end[pc].get(k) == v for k,v in values.items()), f"operand at {pc:#x}")
    word(session, 0xb085ec, "bl #0xb063c4")
    return {"service_sha256": SERVICE, "accept4_flags":524288, "stream_slot":"0x10298",
            "cancellation_fd_slot":"0x1029c", "serve_model_call":"0xb085ec",
            "success_to_handoff_instructions":len(end)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service", type=Path)
    print(json.dumps(check(parser.parse_args().service.read_bytes()), indent=2))
