#!/usr/bin/env python3
"""Replay the candidate's native components and join one BF16 step to the source model."""

import argparse
import hashlib
import json
import os
import struct
import tempfile
from pathlib import Path

from check_numerical import HERE, ROOT, bind, changed, require
import check_numerical, check_native, check_rotary, check_attention, check_decoder_tail
from check_decoder import integration
from kv_lifetime_machine import decoded
from step_join import join, publication_registers
from step_source import run as induction


def stable(value):
    # Independently published negative controls are rerun by their respective
    # --controls entry points. Compare every positive field recursively.
    if isinstance(value, dict):
        return {
            str(k): stable(v)
            for k, v in value.items()
            if k not in ("controls", "mutations")
        }
    if isinstance(value, (list, tuple)):
        return [stable(x) for x in value]
    return value


def second_checks(framed, elf, solver, verus):
    plans = [
        ("native", "native", lambda: check_native.run(framed, elf, solver, False)),
        ("numerical", "formal", lambda: check_numerical.run(elf, solver, False)),
        ("rotary", "primary_replay", lambda: check_rotary.run(elf, solver, False)),
        (
            "attention",
            "primary_replay",
            lambda: check_attention.run(framed, elf, solver, verus, False),
        ),
        ("tail", "primary_replay", lambda: check_decoder_tail.run(elf, solver, False)),
    ]
    answers = {}
    for name, section, replay in plans:
        file = HERE / (name + "-evidence.json")
        original = json.loads(file.read_text())
        actual = replay()
        symbolic = actual.pop("symbols", None)
        if name in ("native", "numerical"):
            require(symbolic is not None, "unbound " + name)
        if name == "numerical":
            require(
                symbolic == json.loads((HERE / "numerical-layout.json").read_text()),
                "wrong linked numerical routines",
            )
        if name == "native":
            require(
                symbolic["images"]
                == [
                    check_attention.FRAMED,
                    json.loads((HERE / "layout.json").read_text())["sha256"],
                ],
                "wrong native images",
            )
        positive = stable(actual)
        require(
            stable(original[section]) == positive, "different positive replay " + name
        )
        answers[name] = {
            "receipt_sha256": hashlib.sha256(file.read_bytes()).hexdigest(),
            "positive_replay_sha256": hashlib.sha256(
                json.dumps(positive, sort_keys=True, separators=(",", ":")).encode()
            ).hexdigest(),
        }
    return answers


def controls(raw, e, publish, pc, solver):
    def alter(blob, off, mask, repl):
        w = struct.unpack_from("<I", blob, off)[0]
        return changed(blob, off, (w & ~mask) | repl)

    step = int(e["model_step"]["pc"], 16)
    out = {}
    for name, off, mask, repl, why in [
        ("lose_position_index", 0x12DC, 31, 26, "lost permanent header register"),
        (
            "overwrite_original_logit_pointer",
            0x126C,
            127 << 15,
            2 << 15,
            "suffix clobbers permanent header slot",
        ),
    ]:
        alt = alter(raw["model_step"], off, mask, repl)
        try:
            join(
                decoded(alt, step),
                decoded(publish, pc),
                {**raw, "model_step": alt},
                e,
                pc,
                solver,
            )
        except ValueError as exc:
            require(why in str(exc), str(exc))
        else:
            raise ValueError("surviving " + name)
        out[name] = why
    # Change the destination of the physical publisher's increment; an
    # outer-header register ceases to be callee-preserved.
    alt = alter(publish, 128, 31, 26)
    try:
        publication_registers(decoded(alt, pc))
    except ValueError as exc:
        require("publisher clobbers decoder register" in str(exc), str(exc))
    else:
        raise ValueError("surviving publisher clobber")
    out["publisher_changes_position_index"] = "publisher clobbers decoder register"
    return out


def run(framed, elf, source, solver, verus, negative):
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        digest, e, raw = bind(elf, d)
        la = json.loads((HERE / "layout.json").read_text())
        integration.bind_code(elf, d, digest, la["entries"])
        publish = (d / "publish.bin").read_bytes()
    for key in (
        "norm",
        "matvec",
        "silu",
        "sqrtf",
        "embedding",
        "attention",
        "model_step",
    ):
        require(e[key]["bytes"] == len(raw[key]), "incomplete symbol")
    pc = int(la["entries"]["publish"]["pc"], 16)
    step = int(e["model_step"]["pc"], 16)
    transitions = join(
        decoded(raw["model_step"], step), decoded(publish, pc), raw, e, pc, solver
    )
    # The modified cache code comes from the reconstructed tree. Bind the
    # unchanged numerical source equations used by the machine checks to it.
    source_files = [
        "attention_kernels",
        "decoder",
        "decoder_attention",
        "decoder_model",
        "float_bits",
        "native_float",
        "output",
        "qwen3",
        "rope",
        "rope_data",
        "transformer",
        "weights",
    ]
    for name in source_files:
        f = Path("src") / (name + ".rs")
        require(
            (source / f).read_bytes() == (ROOT / f).read_bytes(),
            f"different opt-in numerical source {f}",
        )
    parts = second_checks(framed, elf, solver, verus)
    checked_sources = induction(source, verus, negative)
    rows = []
    for i in range(28):
        base = 311164928 + i * 31461888
        next_pc = step + (0x1E4 if i < 27 else 0x1558)
        rows.append(
            {
                "layer": i,
                "first_weight_byte": base,
                "end_weight_byte": base + 31461888,
                "native_successor": hex(next_pc),
            }
        )
    require(rows[-1]["end_weight_byte"] == 1192099840 - 2048, "wrong terminal scale")
    return {
        "elf_sha256": digest,
        "source_tree": checked_sources["tree"],
        "candidate_source": checked_sources,
        "component_positive_replays": parts,
        "joined_physical_invariant": transitions,
        "layers": rows,
        "normal_public_exit": {
            "logits": 151936,
            "cache_words_appended": 57344,
            "prior_raw_cache_unchanged": True,
            "position_increment": 1,
            "pending_layer": 0,
            "status": 255,
            "return_instruction": hex(step + 0x1600),
            "callee_saved_gprs": list(range(19, 31)),
        },
        "join_mutations": controls(raw, e, publish, pc, solver) if negative else {},
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("framed", type=Path)
    p.add_argument("elf", type=Path)
    p.add_argument("source", type=Path)
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    p.add_argument("--verus", default=os.environ.get("ZDR_VERUS", "verus"))
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(
        json.dumps(
            run(
                a.framed,
                a.elf,
                a.source.resolve(),
                a.solver.resolve(),
                a.verus,
                a.controls,
            ),
            indent=2,
        )
    )
