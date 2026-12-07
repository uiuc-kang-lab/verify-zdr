#!/usr/bin/env python3
"""Check the linked ARM64 one-worker controller with pure call-return stubs."""

import argparse
import hashlib
import json
import struct
import sys
from importlib.metadata import version
from pathlib import Path

from capstone import CS_GRP_JUMP
from capstone.arm64 import ARM64_OP_IMM
from controller import CALLS, GOT, HOOK_SLOT, Failure, require, verify
from fixtures import run as run_fixtures

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "proof/model-decoder"))
from check_decoder import IMAGES, integration
from kv_lifetime_machine import decoded


def sha(data):
    return hashlib.sha256(data).hexdigest()


# Select by linked symbol identity and exact PC. The two ELF identities also bind
# callees whose internal behavior this check deliberately leaves as a contract.
SYMBOLS = {
    "slice_fail": (0xB95330, "16slice_index_fail"),
    "main": (0xB0C7EC, "13nitro_service4main"),
    "controller": (0xB0BE7C, "9lifecycle7execute"),
    "harden": (0xB0C890, "8Platform6harden"),
    "probe": (0xB13728, "3Nsm4open"),
    "drop": (0xB13D20, "3NsmNt"),
    "nsm_exit": (0xB14290, "8nsm_exit"),
    "close": (0xB39D88, "3nix6unistd5close"),
    "pid": (0xB8FD40, "getpid"),
    "ppid": (0xB8FD4C, "getppid"),
    "fork": (0xB89C50, "fork"),
    "_Fork": (0xB89E80, "_Fork"),
    "wait": (0xB89ED8, "waitpid"),
    "errno": (0xB86804, "__errno_location"),
    "sethook": (0xB97EE4, "19set_functions_inner"),
    "kill": (0xB89FDC, "kill"),
    "reboot": (0xB86CEC, "reboot"),
    "park": (0xB6A86C, "4park"),
    "protect": (0xB86CAC, "prctl"),
    "session": (0xB0CA58, "8Platform7session"),
    "exit_rust": (0xB69CC8, "7process4exit"),
    "exit_sys": (0xB6A548, "3sys4exit4exit"),
    "exit": (0xB868FC, "exit"),
    "_Exit": (0xB86920, "_Exit"),
}


def linked(data):
    require(sha(data) in IMAGES, "unrecognized service ELF")
    integration.native.elf.machine.pilot.elf_words(data, {})
    symbols, _ = integration.native.elf.machine.symbols(data)
    code, inventory = {}, {}
    for name, (pc, part) in SYMBOLS.items():
        hits = [
            s
            for s in symbols
            if s["address"] == pc
            and (
                part in s["symbol"]
                if s["symbol"].startswith("_R")
                else part == s["symbol"]
            )
        ]
        require(len(hits) == 1, f"missing/ambiguous {name}")
        entry = hits[0]
        raw = integration.native.elf._linked_data(data, pc, entry["size"], 5)
        code[name] = decoded(raw, pc)
        inventory[name] = {
            "symbol": entry["symbol"],
            "pc": hex(pc),
            "size": len(raw),
            "sha256": sha(raw),
        }
    (pointer,) = struct.unpack(
        "<Q", integration.native.elf._linked_data(data, GOT.offset, 8, 6, relro=True)
    )
    require(pointer == HOOK_SLOT.offset, "errno hook pointer differs")
    for target, op in CALLS.items():
        require(target == SYMBOLS[op][0], "stub target and symbol disagree")
    return code, inventory, symbols


def graph(ins, noreturn=()):
    edges = {}
    for pc, i in ins.items():
        m, args = i.mnemonic, i.operands
        if m == "ret" or m == "bl" and args[0].imm in noreturn:
            out = []
        elif m in ("bl", "blr"):
            # Callee may fail to return. For safety every possible normal return
            # continues at pc+4; callbacks cannot re-enter the controller.
            out = [pc + 4]
        elif i.group(CS_GRP_JUMP):
            require(args[-1].type == ARM64_OP_IMM, "unexpected indirect jump")
            target = args[-1].imm
            if m == "b":
                out = [target]
            else:
                require(
                    m.startswith("b.") or m in ("cbz", "cbnz", "tbz", "tbnz"),
                    "unmodeled conditional branch",
                )
                out = [pc + 4, target]
        else:
            require(
                m not in ("brk", "svc", "eret", "hlt"),
                "unexpected terminating instruction",
            )
            out = [pc + 4]
        require(all(k in ins for k in out), "local graph escapes checked function")
        edges[pc] = out
    return edges


def reaches(edges, starts, excluded=()):
    todo, visited = list(starts), set()
    while todo:
        pc = todo.pop()
        if pc in visited or pc in excluded:
            continue
        visited.add(pc)
        todo.extend(edges[pc])
    return visited


def previous_w0_writes(ins, edges, start, stop):
    """Find every last W0/X0 definition on a path from start to stop."""
    reachable = reaches(edges, [start])
    require(stop in reachable, "no return path to check")
    pred = {p: [] for p in reachable}
    for p in reachable:
        for dest in edges[p]:
            pred[dest].append(p)
    pending, seen, writers = [stop], set(), set()
    while pending:
        pc = pending.pop()
        if pc in seen:
            continue
        seen.add(pc)
        if pc == start:
            raise Failure("return value may depend on the unspecialized input")
        for parent in pred[pc]:
            i = ins[parent]
            registers = {i.reg_name(r) for r in i.regs_access()[1]}
            if registers & {"x0", "w0"} or i.mnemonic in ("bl", "blr"):
                writers.add(parent)
            else:
                pending.append(parent)
    return writers


def check_sites(code, symbols):
    def exact(name, offset, expression):
        pc = SYMBOLS[name][0] + offset
        i = code[name][pc]
        require(
            f"{i.mnemonic} {i.op_str}".strip() == expression,
            f"{name}+{offset:#x} {expression}",
        )

    def sequence(name, start, expressions):
        for i, expression in enumerate(expressions):
            exact(name, start + 4 * i, expression)

    def direct(name, offset, callee, fragment):
        exact(name, offset, f"bl #{callee:#x}")
        require(
            any(s["address"] == callee and fragment in s["symbol"] for s in symbols),
            f"unbound {name}+{offset:#x} callee",
        )

    sequence(
        "main",
        0x18,
        [
            "bl #0xb6a0e0",
            "mov w8, #2",
            "add x0, sp, #4",
            "str wzr, [sp, #4]",
            "strb w8, [sp, #0xc]",
            "bl #0xb0be7c",
            "and w0, w0, #0xff",
            "bl #0xb69cc8",
        ],
    )
    require(
        len(code["main"]) == 14
        and {i.mnemonic for i in list(code["main"].values())[:6]}
        <= {"sub", "stp", "add", "nop", "adr", "mov"},
        "main has unexpected startup control",
    )
    for op, syscall in (("pid", 172), ("ppid", 173)):
        sequence(op, 0, [f"mov x8, #{syscall:#x}", "svc #0", "ret"])
    sequence("errno", 0, ["mrs x0, tpidr_el0", "sub x0, x0, #0xa4", "ret"])
    sequence("sethook", 0, ["nop", "adr x8, #0xbc1718", "str x0, [x8]", "ret"])
    sequence("drop", 0, ["ldr w0, [x0]", "b #0xb14290"])
    sequence(
        "nsm_exit",
        0,
        [
            "sub sp, sp, #0xa0",
            "stp x29, x30, [sp, #0x90]",
            "add x29, sp, #0x90",
            "str w0, [sp]",
            "bl #0xb39d88",
        ],
    )
    direct("close", 8, 0xB8FBCC, "close")

    # Probe constructor's result ABI: both returns move saved x19 to x0;
    # x19 is either the original encoded error or a zero-extended opened fd.
    probe = code["probe"]
    writes19 = {
        i.address - min(probe)
        for i in probe.values()
        if {i.reg_name(r) for r in i.regs_access()[1]} & {"w19", "x19"}
    }
    require(
        writes19 == {0x14, 0x18, 0x84, 0x8C, 0x10C}, "unexpected probe-result writer"
    )
    sequence(
        "probe",
        0x14,
        [
            "mov x19, #0x13",
            "movk x19, #2, lsl #32",
            "bl #0xb143b8",
            "tbnz w0, #0x1f, #0xb137b0",
        ],
    )
    direct("probe", 0x1C, 0xB143B8, "8nsm_init")
    direct("probe", 0x3C, 0xB13ED0, "19nsm_process_request")
    sequence("probe", 0x34, ["mov w20, w0", "str x21, [sp, #0x40]", "bl #0xb13ed0"])
    sequence(
        "probe",
        0x24,
        [
            "mov x21, #4",
            "mov x8, sp",
            "add x1, sp, #0x40",
            "movk x21, #0x8000, lsl #48",
        ],
    )
    sequence(
        "probe",
        0x40,
        [
            "ldr x1, [sp]",
            "tbnz x1, #0x3f, #0xb137c8",
            "ldr w8, [sp, #0x30]",
            "cmp w8, #1",
            "b.ne #0xb137c8",
            "ldr x8, [sp, #0x10]",
            "cbz x8, #0xb137c8",
            "ldrh w8, [sp, #0x3a]",
            "cmp w8, #3",
            "b.lo #0xb137c8",
        ],
    )
    sequence("probe", 0x84, ["mov w19, w20", "mov x0, x19"])
    exact("probe", 0x108, "mov x0, x19")
    pg = graph(probe)
    require(
        not {min(probe) + 0x84} & reaches(pg, [min(probe)], {min(probe) + 0x3C}),
        "open-success path bypasses NSM request",
    )
    require(
        {i.address - min(probe) for i in probe.values() if i.mnemonic == "ret"}
        == {0x9C, 0x11C},
        "unbound probe return",
    )

    fg = graph(code["fork"])
    fb = min(fg)
    calls = {
        pc
        for pc, i in code["fork"].items()
        if i.mnemonic == "bl" and i.operands[0].imm == 0xB89E80
    }
    require(calls == {fb + 0x4C, fb + 0xD8}, "musl fork call sites")
    rets = {pc for pc, i in code["fork"].items() if i.mnemonic == "ret"}
    require(
        rets and not rets & reaches(fg, [fb], calls), "fork can return without _Fork"
    )
    require(all(not calls & reaches(fg, fg[c]) for c in calls), "_Fork can repeat")
    sequence("_Fork", 0x24, ["mov x8, #0xdc", "mov x0, #0x11", "mov x1, #0", "svc #0"])
    sequence(
        "wait",
        0,
        [
            "sxtw x3, w2",
            "mov x2, x1",
            "sxtw x1, w0",
            "stp x29, x30, [sp, #-0x10]!",
            "mov x6, #0",
            "mov x5, #0",
            "mov x4, #0",
            "mov x29, sp",
            "mov x0, #0x104",
            "bl #0xb8dab0",
        ],
    )
    direct("wait", 0x24, 0xB8DAB0, "__syscall_cp")
    sequence(
        "kill",
        0,
        [
            "stp x29, x30, [sp, #-0x10]!",
            "mov x8, #0x81",
            "sxtw x0, w0",
            "mov x29, sp",
            "sxtw x1, w1",
            "svc #0",
        ],
    )
    sequence(
        "reboot",
        0,
        [
            "stp x29, x30, [sp, #-0x10]!",
            "sxtw x2, w0",
            "mov x1, #0x1969",
            "mov x0, #0xdead",
            "mov x29, sp",
            "movk x1, #0x2812, lsl #16",
            "movk x0, #0xfee1, lsl #16",
            "mov x8, #0x8e",
            "svc #0",
        ],
    )
    exact("protect", 0x18, "mov x8, #0xa7")
    exact("protect", 0x30, "svc #0")

    worker = code["session"]
    # slice_index_fail has three branches to std's nonreturning panic formatting
    # entry. Treating a failed bounds check as a normal return would spuriously
    # fall into the following (unrelated) accept-success block in this layout.
    panic = 0xB946C0
    require(
        any(s["address"] == panic and "9panic_fmt" in s["symbol"] for s in symbols),
        "Rust panic contract does not bind",
    )
    fail = graph(code["slice_fail"], {panic})
    stops = {p for p in reaches(fail, [min(fail)]) if not fail[p]}
    require(
        stops == {min(fail) + off for off in (0x40, 0x80, 0xB0)}
        and all(
            code["slice_fail"][p].mnemonic == "bl"
            and code["slice_fail"][p].operands[0].imm == panic
            for p in stops
        ),
        "bounds failure has a non-panic exit",
    )
    wg = graph(worker, {SYMBOLS["slice_fail"][0]})
    direct_targets = {i.operands[0].imm for i in worker.values() if i.mnemonic == "bl"}
    forbidden = {
        SYMBOLS[key][0] for key in ("main", "controller", "session", "fork", "_Fork")
    }
    require(
        not forbidden & direct_targets,
        "worker directly starts another session/controller",
    )
    require(
        {p - min(worker) for p, i in worker.items() if i.mnemonic == "blr"} == {0x428},
        "unreviewed worker indirect call",
    )
    start = min(wg)
    bind, accept, serve, done = (start + off for off in (0x720, 0x798, 0x924, 0x464))
    for pc, target, label in (
        (bind, 0xB0F214, "18bind_with_cid_port"),
        (accept, 0xB0F2E8, "6accept"),
        (serve, 0xB05778, "25serve_model_static_sha256"),
    ):
        direct("session", pc - start, target, label)
        sites = [
            p
            for p, i in worker.items()
            if i.mnemonic == "bl" and i.operands[0].imm == target
        ]
        require(
            sites == [pc]
            and pc in reaches(wg, [start])
            and pc not in reaches(wg, wg[pc]),
            f"worker can repeat or omit reachable {label} site",
        )
    require(
        accept not in reaches(wg, [start], {bind})
        and serve not in reaches(wg, [start], {accept}),
        "serve reachable before bind/accept",
    )
    sequence(
        "session",
        0x38,
        [
            "ldrb w8, [x0, #8]",
            "mov w10, #2",
            "ldr w9, [x0, #4]",
            "strb w10, [x0, #8]",
            "cmp w8, #2",
            "b.eq #0xb0ce98",
        ],
    )
    require(
        {p for p, i in worker.items() if i.mnemonic == "ret"} == {done},
        "worker return changed",
    )
    exact("session", 0x928, "cbz x0, #0xb0d42c")
    success = start + 0x9D4
    for offset, target, label in (
        (0x9DC, 0xB3F660, "7Decoder"),
        (0x9E8, 0xB0C41C, "9Workspace"),
        (0x9F0, 0xB8FBCC, "close"),
        (0x9FC, 0xB0C744, "21AuthenticatedArtifact"),
        (0xA04, 0xB8FBCC, "close"),
        (0xA28, 0xB13D20, "3NsmNt"),
    ):
        direct("session", offset, target, label)
        require(
            done not in reaches(wg, [success], {start + offset}),
            f"worker success bypasses {label}",
        )
    require(done in reaches(wg, [success]), "no successful serve return route")
    exact("session", 0xA2C, "mov w0, #1")
    require(
        previous_w0_writes(worker, wg, start, done)
        == {start + off for off in (0x440, 0x468, 0xA2C)},
        "worker may return a non-Boolean",
    )
    exact("session", 0x440, "mov w0, wzr")
    exact("session", 0x468, "mov w0, #1")
    require(
        previous_w0_writes(worker, wg, success, done) == {start + 0xA2C},
        "successful protocol path can return failure",
    )

    for name, cleanup, target, symbol in (
        ("exit_rust", 0xB696A4, 0xB6A548, "3sys4exit4exit"),
        ("exit_sys", 0xB6A4EC, 0xB868FC, "exit"),
    ):
        sequence(
            name,
            0xC,
            ["mov w19, w0", f"bl #{cleanup:#x}", "mov w0, w19", f"bl #{target:#x}"],
        )
        direct(name, 0x18, target, symbol)
        require(len(code[name]) == 7, "exit continuation changed")
    sequence(
        "exit",
        0x0C,
        [
            "mov w19, w0",
            "bl #0xb868bc",
            "bl #0xb868c0",
            "bl #0xb8a9fc",
            "mov w0, w19",
            "bl #0xb86920",
        ],
    )
    sequence(
        "_Exit",
        0,
        [
            "sxtw x1, w0",
            "mov x8, #0x5e",
            "mov x0, x1",
            "svc #0",
            "mov x0, x1",
            "mov x8, #0x5d",
            "svc #0",
            "b #0xb86930",
        ],
    )


def controls(code, symbols):
    base = SYMBOLS["controller"][0]

    def branch(pc, target):
        return 0x14000000 | (((target - pc) // 4) & 0x3FFFFFF)

    # Alter decoded executable words after identity binding. Re-run the proof
    # itself; the expected rejections are semantic diagnostics, never hash mismatches.
    changes = [
        (
            "worker-ignores-parent-change",
            "controller",
            0x14C,
            0xD503201F,
            "missing entry trace",
        ),
        (
            "wrong-parent-death-signal",
            "controller",
            0x120,
            0x52800101,
            "protect argument",
        ),
        ("wait-for-zero", "controller", 0xB0, 0x2A1F03E0, "wait argument"),
        ("initialized-hook-retries-EIO", "controller", 0xE0, 0x710016DF, "wait guard"),
        ("new-hook-retries-EIO", "controller", 0xF4, 0x710016DF, "wait guard"),
        ("wrong-stop-signal", "controller", 0x100, 0x52800101, "kill argument"),
        ("skip-failed-wait-stop", "controller", 0x104, 0xD503201F, "wait guard"),
        ("wrong-poweroff-command", "controller", 0x108, 0x52800020, "reboot argument"),
        (
            "wake-reboots-again",
            "controller",
            0x118,
            branch(base + 0x118, base + 0x108),
            "unexpected park trace",
        ),
        (
            "fork-failure-wake-restarts",
            "controller",
            0x180,
            branch(base + 0x180, base + 0x74),
            "park permits another fork",
        ),
        (
            "serve-can-accept-again",
            "session",
            0x928,
            branch(0xB0D380, 0xB0D1F0),
            "worker can repeat",
        ),
        (
            "worker-skips-workspace-drop",
            "session",
            0x9E4,
            branch(0xB0D43C, 0xB0D444),
            "worker success bypasses",
        ),
    ]
    results = []
    for label, name, offset, word, reason in changes:
        pc = SYMBOLS[name][0] + offset
        mutated = dict(code, **{name: code[name].copy()})
        mutated[name].update(decoded(struct.pack("<I", word), pc))
        try:
            if name == "controller":
                verify(mutated[name])
            else:
                check_sites(mutated, symbols)
        except Failure as e:
            require(reason in str(e), f"{label}: unexpected diagnostic {e}")
            results.append({"mutation": label, "rejection": str(e)})
        else:
            raise Failure(f"mutation survived: {label}")
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--original", type=Path, required=True)
    parser.add_argument("--framed", type=Path, required=True)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    expected_sources = {
        "tee/boundary/src/lifecycle.rs": "fb419380e12564929478bad295ea7e0d446b5864c34db2f6c32f20fb801d2413",
        "tee/nitro/src/bin/service.rs": "b94c6c109ab6c0ca61aaf663dc58be0d056a706c1a13ea5c0531e1389d3b7969",
        "tee/nitro/src/nsm.rs": "b957faa25426cef6824d8b4e8ca6e4c6835376bb4235e206cde1c096b637d931",
    }
    sources = {p: sha((ROOT / p).read_bytes()) for p in expected_sources}
    require(sources == expected_sources, "checked lifecycle source mapping changed")
    profiles = {}
    for label, path, identity in zip(
        ("original", "framed"), (args.original, args.framed), IMAGES
    ):
        data = path.read_bytes()
        require(sha(data) == identity, f"wrong {label} image")
        code, inventory, symbols = linked(data)
        check_sites(code, symbols)
        raw = b"".join(bytes(i.bytes) for i in code["controller"].values())
        profiles[label] = {
            "fixtures": run_fixtures(raw, args.clang, args.lld, args.qemu),
            "elf_sha256": identity,
            "symbols": inventory,
            "cuts": verify(code["controller"]),
            "controls": controls(code, symbols),
        }
    results = {
        key: value for key, value in profiles["original"].items() if key != "elf_sha256"
    }
    require(
        all(profiles["framed"][key] == value for key, value in results.items()),
        "linked profiles differ in code or checks",
    )
    result = {
        "schema": 1,
        "elf_sha256": {p: v["elf_sha256"] for p, v in profiles.items()},
        "each_image": results,
        "versions": {p: version(p) for p in ("capstone", "cvc5")},
        "sources": sources,
    }
    output = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(output)
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
