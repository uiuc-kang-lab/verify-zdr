#!/usr/bin/env python3
"""Check linked chat framing writes, capacity guards, copy-loop induction and return ABIs."""

import argparse
import ast
import hashlib
import json
import re
import struct
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT, integration
from check_large_zero import solve
from first_max_machine import app, bv, decode, eq, join
from kv_lifetime_machine import require
from prefill_machine import declarations, uf_declarations
from chat_format_cuts import FMT, LITERAL, format_cuts, vec
from chat_format_bounds import bounds
from chat_input_handoff import evidence, worker_spill
from check_text_decode import proof as check_caller
from text_handoff import caller


def source_fragments():
    text = (ROOT / "src/tokenizer_format.rs").read_text()
    spec = text.split("pub open spec fn format_bytes(", 1)[1].split(
        "pub open spec fn system_bytes(", 1
    )[0]
    words = [ast.literal_eval(b) for b in re.findall(r'b"[^"]*"', spec)]
    source_body = spec.split("Seq<u8> {", 1)[1].strip()
    pattern = (
        r"\(matchsystem\{Some\(s\)=>L@\+s\+L@,None=>Seq::empty\(\),\}\)\+L@\+user\+L@\}"
    )
    grammar = re.sub(r"\s+", "", re.sub(r'b"[^"]*"', "L", source_body))
    require(
        re.fullmatch(pattern, grammar) is not None,
        "source input order or template grammar changed",
    )
    require(
        list(map(len, words)) == [19, 11, 17, 52],
        "source chat literals or lengths changed",
    )
    return words


def query(cases, literals, solver, only=None):
    _, _, _, tail = literals
    names = {f"r{i}" for i in range(31)} | {
        "frame",
        "sys",
        "slen",
        "user",
        "ulen",
        "cap",
        "dst",
        "res",
        "i",
        "start",
        "pkt",
        "wirelen",
        "heap",
        "bytes",
        "strptr",
        "reply",
        "outlen",
        "owner",
    }
    for pre, path, guard, goals in cases.values():
        names.update(
            re.findall(r"call_\w+", " ".join((pre, path, guard, *goals.values())))
        )
    prefix = (
        uf_declarations()
        + "(declare-fun read128 ((_ BitVec 64)) (_ BitVec 128))\n"
        + declarations(names)
    )
    bounds = [app("bvule", n, bv(16384)) for n in ("slen", "ulen")] + [
        app("bvule", "cap", bv(32768)),
        app("bvule", "start", bv(16414)),
    ]
    facts = [eq(app("read128", bv(0x200440)), vec(literals[0][:16]))]
    for n in (0, 16, 32):
        facts.append(eq(app("read128", bv(LITERAL + n)), vec(tail[n : n + 16])))
    for n in range(48, 52):
        facts.append(eq(app("read8", bv(LITERAL + n)), bv(tail[n], 8)))
    for addr, lo, hi in (
        (0x2004B0, 256, 32768),
        (0x200270, 32768, 131072),
        (0x2004F0, 16384, 2048),
    ):
        facts.append(eq(app("read128", bv(addr)), bv(lo + (hi << 64), 128)))
    prefix += f"(assert {join(*bounds, *facts)})\n"
    probes = {}
    for name, (pre, path, guard, goals) in cases.items():
        probes[name + ".feasible"] = join(pre, guard)
        probes[name + ".route"] = join(pre, app("distinct", path, guard))
        for tag, goal in goals.items():
            probes[name + "." + tag] = join(pre, path, app("not", goal))
    if only is not None:
        probes = {only: probes[only]}
    commands = "".join(
        f"(push)\n(assert {p})\n(check-sat)\n(pop)\n" for p in probes.values()
    )
    responses = solve(solver, prefix + commands)
    require(len(responses) == len(probes), "incomplete SMT replay")
    return dict(zip(probes, responses))


MUTATIONS = {
    "corrupt_user_role": (0xB3CB4C, 0x52800ECA, "user_scalar_setup.stores"),
    "drop_system_trailer_character": (
        0xB3CE64,
        0x52800168,
        "system_then_user_header.stores",
    ),
    "misplace_system_payload": (0xB3CD54, 0x91005100, "system_scalar_setup.next"),
    "overcount_user_vector": (0xB3CBFC, 0xB100813C, "user_vector_1.next"),
    "shorten_assistant_suffix": (
        0xB3CD04,
        0x9100CD08,
        "assistant_suffix_and_return.writes",
    ),
    "reject_exact_suffix_room": (
        0xB3CC50,
        0x54001169,
        "assistant_suffix_and_return.route",
    ),
    "clear_error_to_wrong_span": (
        0xB3CE88,
        0xAA1603E2,
        "error_clears_partial_template.clear_args",
    ),
}


def run(elf, solver, negative):
    h = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(h in IMAGES, "unknown service image")
    layout = json.loads((HERE / "chat-input-layout.json").read_text())
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        image = integration.bind_code(elf, root, h, layout)
        raw = {k: (root / (k + ".bin")).read_bytes() for k in layout}
    programs = {k: decode(code, int(layout[k]["pc"], 16)) for k, code in raw.items()}
    code = raw["format_chat"]
    for addr, lo, hi in (
        (0x2004B0, 256, 32768),
        (0x200270, 32768, 131072),
        (0x2004F0, 16384, 2048),
    ):
        require(
            integration.native.elf._linked_data(image, addr, 16, 4)
            == struct.pack("<2Q", lo, hi),
            "changed native allocation or policy literal",
        )
    # Authenticate the established caller and all-length memset evidence,
    # then rerun the normal chat prefix through the real encode BL.
    prior = {}
    selected = {}
    for name in ("text-decode", "generation-cleanup"):
        path = HERE / (name + "-evidence.json")
        contents = path.read_bytes()
        receipt = json.loads(contents)
        require(
            any(row["elf_sha256"] == h for row in receipt["images"].values()),
            "missing pinned predecessor",
        )
        prior[name] = hashlib.sha256(contents).hexdigest()
        if name == "text-decode":
            selected = receipt["common_machine_results"]
            for key in ("format_chat", "chat_bounded", "token_utf8", "token_encode"):
                require(
                    selected["symbols"][key]["sha256"] == layout[key]["sha256"],
                    "caller image changed",
                )
    call_paths = {
        k: v
        for k, v in caller(programs["chat_bounded"]).items()
        if k
        in (
            "entry",
            "input_overflow",
            "input_limit",
            "format_call",
            "format_error",
            "format_overcount_trap",
            "utf8_call",
            "utf8_error",
            "encode_call",
        )
        or k.startswith("clear_")
    }
    caller_result = check_caller(call_paths, solver)
    caller_feasible = check_caller(call_paths, solver, paths=True)
    require(
        all(v == "unsat" for v in caller_result.values())
        and all(v == "sat" for v in caller_feasible.values()),
        "chat argument/limit replay failed",
    )
    literals = source_fragments()
    require(
        integration.native.elf._linked_data(image, 0x200440, 16, 4) == literals[0][:16],
        "system header literal mismatch",
    )
    require(
        integration.native.elf._linked_data(image, LITERAL, 52, 4) == literals[3],
        "assistant suffix literal mismatch",
    )
    cases = format_cuts(decode(code, FMT), literals)
    result = query(cases, literals, solver)
    differences = [
        k
        for k, v in result.items()
        if v != ("sat" if k.endswith(".feasible") else "unsat")
    ]
    require(not differences, "format proof failed: " + str(differences))
    service = query(evidence(programs), literals, solver)
    require(
        all(
            v == ("sat" if k.endswith(".feasible") else "unsat")
            for k, v in service.items()
        ),
        "native allocation or producer handoff failed",
    )
    math = bounds(solver)
    require(all(v == "unsat" for v in math.values()), "template composition failed")
    spill = worker_spill(programs["worker"])
    require(spill["spill_preserved"], "worker overwrites its private producer pointer")
    controls = {}
    if negative:
        for label, (pc, word, goal) in MUTATIONS.items():
            alt = bytearray(code)
            require(
                struct.unpack_from("<I", alt, pc - FMT)[0] != word,
                "ineffective mutation",
            )
            struct.pack_into("<I", alt, pc - FMT, word)
            cases = format_cuts(decode(bytes(alt), FMT), literals)
            controls[label] = query(cases, literals, solver, goal)[goal]
            require(
                controls[label] == "sat", "missing mutation counterexample " + label
            )
        raw_worker = bytearray(raw["worker"])
        base = int(layout["worker"]["pc"], 16)
        pc = 0xB05930
        ins = struct.unpack_from("<I", raw_worker, pc - base)[0]
        require((ins >> 10) & 0xFFF == 5, "moved worker spill site")
        struct.pack_into("<I", raw_worker, pc - base, ins + (1 << 10))
        bad_spill = worker_spill(decode(bytes(raw_worker), base))
        require(not bad_spill["spill_preserved"], "undetected spill overwrite")
        controls["overwrite_saved_producer"] = "direct write overlaps saved pointer"
        for label, name, pc, word, goal in (
            (
                "allocate_short_template",
                "workspace",
                0xB12C98,
                0x528FFFE0,
                "template_allocation.abi",
            ),
            (
                "pack_wrong_template_pointer",
                "session",
                0xB0D32C,
                0xA906D92B,
                "producer_borrows_template.pointer",
            ),
            (
                "allow_zero_generation_budget",
                "serve",
                0xB0E244,
                0x51000128,
                "packet_budget_reject.route",
            ),
            (
                "shift_request_payload",
                "serve",
                0xB0E254,
                0x91004060,
                "producer_utf8_payload.abi",
            ),
            (
                "pass_a_system_pointer",
                "serve",
                0xB0E294,
                0xAA1C03E1,
                "producer_chat_no_system.args",
            ),
            (
                "map_utf8_failure_as_success",
                "token_utf8",
                0xB3C434,
                0xF9000269,
                "utf8_reject.result",
            ),
        ):
            mod = bytearray(raw[name])
            base = int(layout[name]["pc"], 16)
            require(
                struct.unpack_from("<I", mod, pc - base)[0] != word,
                "unchanged linked mutation",
            )
            struct.pack_into("<I", mod, pc - base, word)
            alt = programs | {name: decode(bytes(mod), base)}
            controls[label] = query(evidence(alt), literals, solver, goal)[goal]
            require(
                controls[label] == "sat", "missing native context mutation " + label
            )
    return dict(
        elf_sha256=h,
        dependencies=prior,
        worker_spill=spill,
        caller_cuts=caller_result,
        caller_feasible=caller_feasible,
        service_cuts=service,
        template_composition=math,
        symbols={k: v["sha256"] for k, v in layout.items()},
        source_literals=[b.decode() for b in literals],
        format_cuts=result,
        semantic_controls=controls,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.solver, a.controls), indent=2))
