#!/usr/bin/env python3
"""Replay the ordinary teardown, Linux close wrapper, and public observer refinement."""

import argparse
import hashlib
import importlib.util
import json
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DECODER = ROOT / "proof/model-decoder"
HARDEN = ROOT / "proof/native-lifecycle"
LIFECYCLE = ROOT / "proof/machine/lifecycle"
ORDER = ROOT / "proof/client-p384-order"
sys.path[:0] = [str(DECODER), str(HARDEN), str(LIFECYCLE), str(ORDER)]
from importlib.metadata import version

import capstone
import check_accepted_socket as accepted
import check_decoder
import check_hardening
import check_large_zero as zero
import kv_lifetime_owner as owner
from binding import Calls
from kv_lifetime_machine import decoded, require
from native import all_paths, service_returns, session_arm
from triton import SOLVER

PRIOR = ROOT / "proof/ideal-attestation/stopped_public_observer.rs"
sha = lambda data: hashlib.sha256(data).hexdigest()


def load_file(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def instructions(code):
    return {pc: bytes(i.bytes) for pc, i in code.items()}


def errno_argument(code, engine):
    # This is the new return edge between the raw syscall and __syscall_ret.
    # Every 64-bit value of x0 is allowed; the native function truncates to int.
    vs = Calls(instructions(code))
    vs.t.setSolver(engine)
    result = vs.reg("x0", 0, True)
    vs.start(0xB8FBF8)
    vs.until(0xB8FC04)
    low = vs.a.extract(31, 0, result)
    wanted = vs.a.ite(low == 2**32 - 4, vs.a.bv(0, 64), vs.a.sx(32, low))
    vs.check(vs.reg("x0") == wanted)
    accepted.at(code, 0xB8FC04, "bl", "#0xb86b54")
    accepted.at(code, 0xB8FC08, "ldp", "x29, x30, [sp], #0x10")
    accepted.at(code, 0xB8FC0C, "ret", "")


def syscall_return(code, engine, direct):
    # Enter just after the AIO hook returned the descriptor. The parent proves
    # both AIO cases at this exact cut. Only the simulated syscall is abstract.
    m = Calls(instructions(code))
    m.t.setSolver(engine)
    sp0, tls0 = 0x5000000, 0x7000000
    stack = m.reg("sp", sp0, True)
    tls = m.reg("tpidr_el0", tls0, True)
    fd = m.reg("x0", 11, True)
    width_fd = m.a.extract(31, 0, fd)
    previous19 = m.reg("x19", 0x111, True)
    previous20 = m.reg("x20", 0x222, True)
    disabled = m.mem(tls0 - 152, 1, 2 if direct else 0, "disable flag")
    pending = m.mem(tls0 - 156, 4, 0, "cancel pending")
    m.domain += [
        m.a.bvule(width_fd, m.a.bv(2**31 - 1, 32)),
        disabled != 0 if direct else disabled == 0,
    ]
    if not direct:
        m.domain.append(pending == 0)
    m.start(0xB8FBD8)
    trap = 0xB8DF3C if direct else 0xB8E08C
    m.until(trap)
    accepted.at(code, trap, "svc", "#0")
    m.check(
        m.reg("x8") == 57,
        m.reg("x0") == m.a.zx(32, width_fd),
        *(m.reg("x" + str(k)) == 0 for k in range(1, 6)),
    )
    raw = m.reg("x0", 0, True)
    m.start(trap + 4)
    if not direct:
        # Triton lacks this CCMN encoding. Implement its architected fallback
        # on the guarded close path: preceding CMP sets Z, so NE is false
        # and the instruction installs its immediate NZCV without using X0.
        m.until(0xB8DEF4)
        m.check(m.reg("z") == 1)
        op = code[0xB8DEF4]
        imm = op.operands[2].imm
        require(
            0 <= imm < 16
            and op.mnemonic == "ccmn"
            and op.op_str == f"x0, #4, #{imm}, ne",
            "unexpected CCMN fallback",
        )
        for j, flag in enumerate(("v", "c", "z", "n")):
            m.put(flag, (imm >> j) & 1)
        m.start(0xB8DEF8)
        m.step(0xB8DEF8)
        m.check(m.reg("pc") == 0xB8DF40)
    m.until(0xB8FBF8)
    m.check(
        m.reg("x0") == raw,
        m.reg("sp") == stack,
        m.reg("x19") == previous19,
        m.reg("x20") == previous20,
    )
    expected = [(tls - 152, 1)] + ([] if direct else [(tls - 156, 4)])
    expected += [(stack - 16, 16), (stack - 32, 16)]
    stores = [(stack - 32, 16), (stack - 16, 16)]
    # Verify the symbolic translations of every effective address. Hence the
    # witness bases used for Triton's memory also represent each disjoint layout.
    for seen, want in ((m.reads, expected), (m.writes, stores)):
        require(
            [n for _, n in seen] == [n for _, n in want],
            f"close-dispatch frame widths {[n for _, n in seen]} != {[n for _, n in want]}",
        )
        m.check(*(x == y for (x, _), (y, _) in zip(seen, want, strict=True)))


def word_change(code, pc, word):
    return code | decoded(struct.pack("<I", word), pc)


def mutations(code, vtable, close):
    ret = {}
    mutant = lambda pc: int.from_bytes(code[pc].bytes, "little")
    for label, pc, word, ok, expected in (
        (
            "success closes adjacent unknown slot",
            0xB0D444,
            mutant(0xB0D444) - (1 << 10),
            True,
            "wrong stream close argument",
        ),
        (
            "error closes adjacent unknown slot",
            0xB0D40C,
            mutant(0xB0D40C) - (1 << 10),
            False,
            "wrong stream close argument",
        ),
        (
            "reset is skipped on error",
            0xB0D3FC,
            0xD503201F,
            False,
            "wrong cleanup order",
        ),
        (
            "success exports the error status",
            0xB0D484,
            0x52800000,
            True,
            "wrong ordinary session status",
        ),
        (
            "error bypasses workspace destruction",
            0xB0D408,
            0xD503201F,
            False,
            "wrong cleanup order",
        ),
        (
            "error exports success",
            0xB0CE98,
            0x52800020,
            False,
            "wrong ordinary session status",
        ),
        (
            "missing explicit success status",
            0xB0D484,
            0xD503201F,
            True,
            "wrong ordinary session status",
        ),
    ):
        try:
            session_arm(word_change(code, pc, word), vtable, ok, (0, 0, 0, 0))
        except ValueError as e:
            require(str(e) == expected, f"unrelated rejection of {label}: {e}")
            ret[label] = {"pc": hex(pc), "diagnostic": expected}
        else:
            raise ValueError("surviving instruction mutant " + label)
    # Replace CSEL by MOV W0,W0: a satisfiable counterexample is raw -EINTR.
    from width import Counterexample

    try:
        errno_argument(word_change(close, 0xB8FBFC, 0x2A0003E0), SOLVER.Z3)
    except Counterexample:
        ret["close propagates EINTR"] = {
            "pc": "0xb8fbfc",
            "diagnostic": "SAT counterexample",
        }
    else:
        raise ValueError("surviving close EINTR mutant")
    return ret


def image(elf, solver):
    from check_decoder import integration

    data = elf.read_bytes()
    digest = sha(data)
    require(digest in check_decoder.IMAGES, "unknown service ELF")
    layout = json.loads(accepted.LAYOUT.read_text())
    fields = json.loads((DECODER / "kv-lifetime-layout.json").read_text())
    layout.update({n: fields[n] for n in ("decoder_reset", "workspace_drop")})
    layout["memset"] = json.loads(integration.LAYOUT.read_text())["memset"]
    musl = json.loads((HARDEN / "harden-layout.json").read_text())
    layout.update({n: musl[n] for n in ("close", "cp", "cancel_dispatch")})
    with tempfile.TemporaryDirectory() as t:
        integration.bind_code(elf, Path(t), digest, layout)
        raw = {k: (Path(t) / (k + ".bin")).read_bytes() for k in layout}
    code = {k: decoded(v, int(layout[k]["pc"], 16)) for k, v in raw.items()}
    vtable = struct.unpack(
        "<QQQ", integration.native.elf._linked_data(data, 0xBABF30, 24, 6, relro=True)
    )
    require(vtable == (0xB0C794, 8, 8), "changed GNU_RELRO boxed error vtable")
    asm_pc = 0xB8E068
    asm = integration.native.elf._linked_data(data, asm_pc, 48, 5)
    require(
        sha(asm) == "723fdbb0082f10230781a8b760737cbbb865f5edf3d8552e5f90abb013d51cea",
        "changed cancellation assembly",
    )
    close_code = (
        code["close"] | code["cp"] | code["cancel_dispatch"] | decoded(asm, asm_pc)
    )
    accept = accepted.proof(code)
    service = service_returns(code["worker"], code["session"])
    outcomes, event_traces = all_paths(code["session"], vtable)
    reset = owner.reset(raw["decoder_reset"])
    workspace = owner.workspace(raw["workspace_drop"], solver)
    groups = zero.verify(raw["memset"], solver)
    require(
        zero.product_sizes(solver)
        and all(v == "unsat" for g in groups.values() for v in g.values()),
        "memset result or domain",
    )
    for engine in (SOLVER.Z3, SOLVER.BITWUZLA):
        errno_argument(code["close"], engine)
        for direct in (False, True):
            syscall_return(close_code, engine, direct)
    abi = check_hardening.static(elf, solver, False)
    close_obligations = {
        k: v for k, v in abi["results"].items() if k.startswith(("close.", "sysret."))
    }
    for branch in (
        "close.linux.args",
        "close.direct.args",
        "close.cancellable.args",
        "sysret.pass.result",
        "sysret.minus_one.result",
    ):
        require(
            close_obligations.get(branch) == "unsat",
            "missing syscall obligation " + branch,
        )
    controller = load_file("native_lifecycle_replay", LIFECYCLE / "check.py")
    cx, inventory, symbols = controller.linked(data)
    controller.check_sites(cx, symbols)
    cuts = controller.verify(cx["controller"])
    neg = mutations(code["session"], vtable, code["close"])
    from width import Counterexample

    pc = 0xB8DEF4
    bad = word_change(
        close_code, pc, int.from_bytes(close_code[pc].bytes, "little") | 4
    )
    try:
        syscall_return(bad, SOLVER.Z3, False)
    except Counterexample:
        neg["close takes cancellation path after SVC"] = {
            "pc": hex(pc),
            "diagnostic": "SAT counterexample",
        }
    else:
        raise ValueError("surviving post-SVC close branch mutant")
    bad = word_change(code["worker"], 0xB05B9C, 0xD503201F)
    try:
        service_returns(bad, code["session"])
    except ValueError as e:
        require(
            str(e) == "service did not return caller's stream base and frame", str(e)
        )
        neg["service fails to restore caller stream base"] = {
            "pc": "0xb05b9c",
            "diagnostic": str(e),
        }
    else:
        raise ValueError("surviving borrowed-base restoration mutant")
    return {
        "elf_sha256": digest,
        "symbols": {k: sha(v) for k, v in raw.items()},
        "controller_sha256": inventory["controller"]["sha256"],
        "controller_cuts": cuts,
        "application_connection": accept,
        "all_protocol_returns": service,
        "post_service_ordinary_paths": outcomes,
        "reset": reset,
        "workspace": workspace,
        "memset_unsat_queries": {k: len(g) for k, g in groups.items()},
        "close_syscall_proof": close_obligations,
        "syscall_return_edges": {
            "disabled": "0xb8df3c",
            "enabled_no_pending": "0xb8e08c",
            "resumed": "0xb8fbf8",
            "asm_sha256": sha(asm),
        },
        "close_errno_join_solvers": ["Z3", "Bitwuzla"],
        "native_controls": neg,
    }, event_traces


def run_verus(verus, work, src, positive, compile_it=False, target=None):
    file = work / "observer.rs"
    file.write_text("use vstd::prelude::*;\n" + PRIOR.read_text() + src)
    cmd = [
        str(verus),
        "--no-cheating",
        "--triggers-mode",
        "silent",
        "--crate-name",
        "lifetime",
        "--crate-type",
        "lib",
        str(file),
    ]
    if target is not None:
        cmd.remove(
            "--no-cheating"
        )  # Verus prohibits this option in selected-function runs.
        cmd += [
            "--verify-only-module",
            "lifetime_observer",
            "--verify-function",
            "*" + target,
        ]
    if compile_it:
        cmd += ["--compile", "-o", str(work / "liblifetime.rlib")]
    run = subprocess.run(
        cmd,
        cwd=work,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        check=False,
    )
    if positive:
        require(run.returncode == 0, run.stdout[-3000:])
        m = re.search(r"verification results:: (\d+) verified, 0 errors", run.stdout)
        require(m is not None, "missing checked result")
        return int(m.group(1))
    require(
        run.returncode != 0
        and "postcondition not satisfied" in run.stdout
        and "aborting due to 1 previous error" in run.stdout,
        run.stdout[-3000:],
    )
    return "postcondition not satisfied"


def observer(verus, rustc, paths):
    src = (HERE / "observer.rs").read_text()
    changes = {
        "zero-length read implies peer EOF": (
            "*connection==cookie && *requested>0 && *result==0",
            "*connection==cookie && *result==0",
        ),
        "other connections can end the selected session": (
            "*connection==cookie && *requested>0 && *result==0",
            "*requested>0 && *result==0",
        ),
        "read error implies peer EOF": ("*result==0", "*result<=0"),
        "non-read observations end the stream": (
            "Public::Other(_) => false,\n        };",
            "Public::Other(_) => true,\n        };",
        ),
    }
    with tempfile.TemporaryDirectory() as t:
        w = Path(t)
        count = run_verus(verus, w, src, True, True)
        (w / "public_fixture.rs").write_bytes((HERE / "public_fixture.rs").read_bytes())
        # Compile the very traces classified by the image replay into the Linux fixture.
        tables = [
            "vec!["
            + ",".join("Record::Local(Milestone::" + m + ")" for m in path)
            + "]"
            for path in paths
        ]
        generated = (
            "fn checked_native_paths()->Vec<Vec<Record<Vec<u8>>>>{vec!["
            + ",".join(tables)
            + "]}"
        )
        (w / "native_paths.rs").write_text(generated)
        subprocess.run(
            [
                str(rustc),
                "--edition=2021",
                str(w / "public_fixture.rs"),
                "--extern",
                "lifetime=" + str(w / "liblifetime.rlib"),
                "-L",
                "dependency=" + str(verus.parent),
                "-o",
                str(w / "fixture"),
            ],
            check=True,
            cwd=w,
        )
        fixture = subprocess.check_output(
            [str(w / "fixture")], text=True, cwd=w
        ).splitlines()
        controls = {}
        for label, (a, b) in changes.items():
            require(src.count(a) == 1, "ambiguous observer mutant")
            controls[label] = run_verus(
                verus, w, src.replace(a, b), False, target="observe"
            )
        a = "Record::Local(_) => before,"
        b = "Record::Local(_) => if before.len()>0 { before.push(Item{token:before.last().token,terminal:true}) } else {before},"
        require(src.count(a) == 1, "ambiguous cleanup mutation")
        controls["private cleanup invents public terminal"] = run_verus(
            verus, w, src.replace(a, b), False, target="push_record"
        )
    return {
        "extracted_traces": len(paths),
        "extracted_trace_source_sha256": sha(generated.encode()),
        "strict_verus_verified": count,
        "controls": controls,
        "synthetic_public_tests": fixture,
    }


def transport(verus):
    sys.path.insert(0, str(PRIOR.parent))
    import check_stopped_public_observer as prior

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        entry = prior.stage(work)
        for name in ("observer.rs", "transport.rs"):
            entry.with_name(name).write_bytes((HERE / name).read_bytes())
            with entry.open("a") as f:
                f.write(f'include!("{name}");\n')
        result = prior.verify(work, str(verus), entry)
        require(result.returncode == 0, result.stdout[-3000:])
        matched = re.search(
            r"verification results:: (\d+) verified, 0 errors", result.stdout
        )
        require(matched is not None, "missing joint-environment result")
        path = entry.with_name("transport.rs")
        src = path.read_text()
        controls = {}
        for label, fn, before, after, diagnostic in [
            (
                "discard actual read signal",
                "complete_round",
                "annotation:Annotation::Round(signal,annotation)",
                "annotation:Annotation::Round(Seq::empty(),annotation)",
                "postcondition not satisfied",
            ),
            (
                "waive reference-arm observation linkage",
                "shutdown_bound",
                "realizes(r,kr,rule,tr,ar,cookie),",
                "true,",
                "precondition not satisfied",
            ),
        ]:
            require(src.count(before) == 1, "ambiguous joint proof mutation")
            path.write_text(src.replace(before, after))
            out = prior.verify(work, str(verus), entry, ("lifetime_transport", fn))
            require(
                out.returncode != 0
                and "error: " + diagnostic in out.stdout
                and re.search(
                    r"verification results:: \d+ verified, 1 errors?", out.stdout
                ),
                out.stdout[-3000:],
            )
            controls[label] = diagnostic
        return {"strict_verus_verified": int(matched.group(1)), "controls": controls}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", action="append", required=True, type=Path)
    parser.add_argument("--z3", type=Path, required=True)
    parser.add_argument("--verus", type=Path, required=True)
    parser.add_argument("--rustc", default="rustc")
    args = parser.parse_args()
    pairs = [image(p, args.z3) for p in args.elf]
    imgs = [p[0] for p in pairs]
    paths = [trace for _, traces in pairs for trace in traces]
    require(
        sorted(p["elf_sha256"] for p in imgs) == sorted(check_decoder.IMAGES),
        "need both selected images",
    )
    parents = [
        DECODER / "accepted-socket-evidence.json",
        DECODER / "kv-lifetime-evidence.json",
        DECODER / "large-zero-evidence.json",
        HARDEN / "hardening-evidence.json",
        LIFECYCLE / "receipt.json",
        PRIOR.parent / "stopped_public_observer_evidence.json",
    ]
    sources = (
        [
            PRIOR.parent / n
            for n in (
                "joint_environment.rs",
                "joint_routing.rs",
                "stopped_public_observer_law.rs",
                "check_stopped_public_observer.py",
            )
        ]
        + [ROOT / "tee/boundary/src/finite_oracle.rs"]
        + [p for p in HERE.iterdir() if p.suffix in (".py", ".rs")]
        + [
            PRIOR,
            DECODER / "accepted_socket_machine.py",
            DECODER / "check_accepted_socket.py",
            DECODER / "kv_lifetime_owner.py",
            DECODER / "kv_lifetime_machine.py",
            DECODER / "check_large_zero.py",
            DECODER / "large_zero.py",
            HARDEN / "check_hardening.py",
            HARDEN / "harden_linux.py",
            HARDEN / "harden_machine.py",
            LIFECYCLE / "check.py",
            LIFECYCLE / "controller.py",
            ORDER / "width.py",
            ORDER / "binding.py",
        ]
    )
    print(
        json.dumps(
            {
                "schema": 1,
                "images": imgs,
                "observer": observer(args.verus, args.rustc, paths),
                "joint_observer": transport(args.verus),
                "parent_evidence_sha256": {
                    str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in parents
                },
                "source_sha256": {
                    str(p.relative_to(ROOT)): sha(p.read_bytes())
                    for p in sorted(sources)
                },
                "tools": {
                    "capstone": capstone.__version__,
                    "triton-library": version("triton-library"),
                    "verus": subprocess.check_output(
                        [str(args.verus), "--version"], text=True
                    ).strip(),
                    "z3": subprocess.check_output(
                        [str(args.z3), "--version"], text=True
                    ).strip(),
                },
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
