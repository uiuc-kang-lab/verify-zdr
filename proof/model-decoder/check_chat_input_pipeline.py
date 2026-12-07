#!/usr/bin/env python3
"""Compose the two linked UTF-8 returns, exact format bytes and encoder ABI, using vstd's valid_utf8."""

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path
from check_decoder import HERE, ROOT
from kv_lifetime_machine import require
from input_utf8_spec import production
from check_input_utf8 import run as native_utf8
from check_chat_format import run as native_chat


def source_replay(verus, negative):
    fmt = (ROOT / "src/tokenizer_format.rs").read_text()
    spec = fmt[
        fmt.index("pub open spec fn format_bytes(") : fmt.index(
            "pub open spec fn system_bytes("
        )
    ].strip()
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        (d / "lib.rs").write_text(
            "#![no_std]\nmod production;\nmod input_utf8_induction;\nmod chat_format_utf8;\nmod chat_input_pipeline;\n"
        )
        (d / "production.rs").write_text(
            "use vstd::prelude::*;\nverus! {\n"
            + "\n".join(v[0] for v in production().values())
            + "\n}\n"
        )
        shutil.copyfile(HERE / "input_utf8_induction.rs", d / "input_utf8_induction.rs")
        fm = (HERE / "chat_format_utf8.rs").read_text()
        (d / "chat_format_utf8.rs").write_text(
            fm.replace("verus! {", "verus! {\n" + spec + "\n", 1)
        )
        proof = (HERE / "chat_input_pipeline.rs").read_text()

        def check(text):
            (d / "chat_input_pipeline.rs").write_text(text)
            return subprocess.run(
                [
                    verus,
                    "--no-cheating",
                    "--num-threads",
                    "1",
                    "--triggers-mode",
                    "silent",
                    "--crate-type",
                    "lib",
                    "lib.rs",
                ],
                cwd=d,
                env=os.environ | {"RUST_MIN_STACK": "67108864"},
                capture_output=True,
                text=True,
                timeout=240,
            )

        good = check(proof)
        require(
            good.returncode == 0
            and "verified, 0 errors" in good.stdout
            and "partial verification" not in good.stdout,
            good.stdout + good.stderr,
        )
        controls = []
        if negative:
            for label, old, bad in [
                (
                    "allow_invalid_scalar_to_be_accepted",
                    "|| head(bytes[index..]) != 4",
                    "|| true",
                ),
                (
                    "shorten_emitted_template_at_handoff",
                    "second == user.len() + 69",
                    "second == user.len() + 68",
                ),
            ]:
                require(proof.count(old) == 1, "source mutation mismatch")
                p = check(proof.replace(old, bad))
                require(
                    p.returncode
                    and any(
                        s in p.stderr + p.stdout
                        for s in (
                            "precondition not satisfied",
                            "postcondition not satisfied",
                        )
                    ),
                    "undetected pipeline mutation " + label,
                )
                controls.append(label)
    return dict(
        verification=next(
            line for line in good.stdout.splitlines() if "verified, 0 errors" in line
        ),
        controls=controls,
    )


def run(elf, solver):
    h = hashlib.sha256(elf.read_bytes()).hexdigest()
    results = {}
    auth = {}
    for name, checker in (("chat-input", native_chat), ("input-utf8", native_utf8)):
        raw = (HERE / (name + "-evidence.json")).read_bytes()
        receipt = json.loads(raw)
        require(
            any(im["elf_sha256"] == h for im in receipt["images"].values()),
            "receipt does not select this ELF",
        )
        observed = checker(elf, solver, False)
        require(observed.pop("elf_sha256") == h, "image mismatch")
        expected = receipt["common_machine_results"].copy()
        for obj in (observed, expected):
            obj.pop("semantic_controls")
        # JSON serialisation normalises the integer class-table keys in the UTF verifier.
        require(
            json.loads(json.dumps(observed)) == expected,
            "upstream machine proof changed: " + name,
        )
        results[name] = expected
        auth[name] = hashlib.sha256(raw).hexdigest()
    fmt, core = results["chat-input"], results["input-utf8"]
    sym = core["symbol"]
    require(
        sym["sha256"] == fmt["symbols"]["core_utf8"]
        and int(sym["pc"], 16) == 0xB950C0
        and sym["bytes"] == 624,
        "different core validator",
    )
    for k in (
        "producer_utf8_payload.abi",
        "producer_chat_no_system.args",
        "utf8_calls_core.abi",
        "utf8_accept.result",
        "utf8_reject.result",
    ):
        require(
            fmt["service_cuts"][k] == "unsat", "missing wrapper/record boundary " + k
        )
    for k in ("utf8_call", "encode_call"):
        require(
            fmt["caller_feasible"][k] == "sat"
            and fmt["caller_cuts"][k + ".args"] == "unsat",
            "unclosed public handoff " + k,
        )
    for k in (
        "entry.return.success_record",
        "boundary.return.success_record",
        "ascii.return.success_record",
        "multibyte.return.error_record",
    ):
        require(core["native_goals"][k] == "unsat", "missing core return layout " + k)
    return dict(
        elf_sha256=h,
        predecessors=auth,
        core_symbol=sym,
        covered_instructions=core["covered_instructions"],
        ordinary_chat_entry="0xb0b57c",
        producer_utf8_call="0xb0e260",
        format_call="0xb0b6e8",
        template_utf8_call="0xb0b7fc",
        encode_call="0xb0b82c",
        production_overhead=69,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path, nargs="?")
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    p.add_argument(
        "--verus", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/verus"
    )
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(
        json.dumps(
            run(a.elf, a.solver) if a.elf else source_replay(a.verus, a.controls),
            indent=2,
        )
    )
