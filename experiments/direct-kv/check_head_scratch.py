#!/usr/bin/env python3
"""Check the successful candidate's final head-scratch lifetime while executing Decoder::step."""

import argparse
import json
import struct
import tempfile
from pathlib import Path

from check_numerical import HERE, ROOT, bind, changed, require
from rotary_machine import execute, profile, seed, stack
from attention_caller import Status
from tail_arithmetic import canonical, residual
from check_norm_body import spec
from head_path import HEAD, K_WEIGHT, QUERY, Terms, substitute
from kv_lifetime_machine import decoded
from decoder_tail import Machine
from capstone.arm64 import ARM64_OP_MEM


def last_head(state):
    terms = state.t
    g = Terms()
    _, _, out = spec(g, HEAD)
    final_key = QUERY + 23 * 512
    x = [terms.make("projection", final_key + 4 * i) for i in range(128)]
    expected = substitute(g, [out[i] for i in range(128)], terms, x, K_WEIGHT)
    actual = [state.words[stack(288 + 4 * i)] for i in range(128)]
    require(
        actual == expected, "last normalized key head differs in its physical scratch"
    )
    return expected


class Suffix(Machine, Status):
    """Decode both the caller's bit-test and native status-mask instructions."""


def suffix(ins, step, e, pub):
    # Trace every non-vector interval on the successful final-layer path.
    # The two eight-word residual stages and the public logit scan have their
    # own complete repeated-store proofs over separated destination arrays.
    norm, mat, attention, silu = (
        int(e[n]["pc"], 16) for n in ("norm", "matvec", "attention", "silu")
    )
    segments = [
        (0x1258, pub, [False, False, False]),
        (0x129C, attention, [False, False]),
        (0x130C, mat, [False]),
        (0x1334, step + 0x133C, []),
        (0x1364, norm, [False, True]),
        (0x1450, mat, [False]),
        (0x14A8, mat, []),
        (0x14D0, silu, []),
        (0x14E4, mat, []),
        (0x150C, step + 0x1518, []),
        (0x1540, step + 0x1558, [False]),
        (0x1558, norm, [False, True, False]),
        (0x1670, mat, [False, True, False]),
        (0x16E4, step + 0x170C, []),
        (0x1700, step + 0x170C, [False]),
        (0x1700, step + 0x15E4, [True]),
        (0x15E4, step + 0x1600, []),
    ]
    writes = []
    outside = []
    for offset, target, choices in segments:
        s = Suffix(ins, step + offset)
        s.trace(target, choices)
        for pc in s.pcs:
            i = ins[pc]
            if not i.mnemonic.startswith("st"):
                continue
            addr = next(a for a in i.operands if a.type == ARM64_OP_MEM)
            rn = i.reg_name(addr.mem.base)
            require(
                not addr.mem.index and not i.writeback, "unknown suffix store address"
            )
            if rn != "sp":
                outside.append((pc - step, rn, addr.mem.disp))
                continue
            reg = i.reg_name(i.operands[0].reg)
            require(
                reg.startswith("x") and i.mnemonic in ("str", "stp"),
                "unaccounted suffix store width",
            )
            writes.append((addr.mem.disp, 16 if i.mnemonic == "stp" else 8))
    require(
        outside == [(0x12CC, "x10", 0), (0x12D8, "x19", 48)],
        "unproved non-stack caller write",
    )
    require(
        ins[step + 0x1600].mnemonic == "ret" and not ins[step + 0x1600].operands,
        "wrong final return",
    )
    return writes


def check(elf, solver, controls):
    with tempfile.TemporaryDirectory() as tmp:
        digest, e, raw = bind(elf, Path(tmp))
    la = json.loads((HERE / "layout.json").read_text())
    pub = int(la["entries"]["publish"]["pc"], 16)
    m = profile(e)
    ins = decoded(raw["model_step"], m.STEP)
    state, props = execute(e, raw["model_step"], raw["norm"])
    require(all(props.values()), "unqualified head return")
    last_head(state)

    class Observe(m.Heads):
        snapshot = None

        def norm_call(self, pc):
            super().norm_call(pc)
            if len(self.calls) == 24:
                self.snapshot = [self.words[stack(288 + 4 * i)] for i in range(128)]

        def store_word(self, address, value):
            require(
                self.snapshot is None or address.region != "stack",
                "head caller overwrote scratch after final normalization",
            )
            return super().store_word(address, value)

    observed = Observe(seed(m), raw["model_step"], raw["norm"]).run()
    require(
        observed.snapshot is not None and observed.snapshot == last_head(observed),
        "wrong physical head snapshot",
    )

    for first, last in ((0x133C, 0x1364), (0x1518, 0x1540)):
        full = residual(raw["model_step"], first, last, solver)
        require(set(full.values()) == {"unsat"}, "residual destination frame")
    output = canonical(raw["model_step"])
    require(output["class_masks"] == 256, "unproved public store footprint")

    def frame(code):
        physical = suffix(code, m.STEP, e, pub)
        return sorted(
            {j for k, n in physical for j in range(k, k + n) if 288 <= j < 800}
        )

    clobbered = frame(ins)
    require(clobbered == list(range(288, 320)), "different retained-byte boundary")
    controls_seen = {}
    if controls:
        # Move a real reachable pair-store deeper into scratch. The computed
        # interval must grow to include that specific pair in source lanes 8–11.
        off = 0x1270
        word = struct.unpack_from("<I", raw["model_step"], off)[0]
        altered = changed(
            raw["model_step"], off, (word & ~(127 << 15)) | ((320 // 8) << 15)
        )
        bad = frame(decoded(altered, m.STEP))
        require(
            set(range(320, 336)).issubset(bad)
            and not set(range(304, 320)).issubset(bad),
            "failed scratch footprint mutation",
        )
        controls_seen["extend_pair_store"] = (
            "overwrites the first sixteen claimed retained bytes"
        )
    return {
        "elf_sha256": digest,
        "decoder_sha256": e["model_step"]["sha256"],
        "last_normalized_key_head": 7,
        "scratch_physical_sp_offsets": [288, 800],
        "suffix_written_scratch_offsets": [288, 320],
        "architectural_bytes_at_success_return": [320, 800],
        "source_lanes_half_open": [8, 128],
        "words": 120,
        "bytes": 480,
        "head_model_matches_all_128": True,
        "rotary_stack_stores_after_final_norm": 0,
        "scope": "numeric scratch bytes in the former Decoder::step frame through normal architectural RET with separated caller allocations",
        "mutations": controls_seen,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(check(a.elf, a.solver, a.controls), indent=2))
