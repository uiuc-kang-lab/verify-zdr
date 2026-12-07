"""Identify the read-only vocabulary in both ELFs and follow the native push range checks."""

import hashlib
import itertools
import json
import struct

from check_decoder import ROOT, integration
from first_max_machine import app, bv, indexed, join
from kv_lifetime_machine import require
from prefill_cuts import facts
from prefill_machine import ZERO, Stack, bits, narrow, plus, rd, widen
from text_machine import PUSH, TextTrace, call_arguments, store_list

OFFSETS = 0x941ECC
BYTES = 0x9D60A4
N = 151669
SIZE = 976309


def actual_tables(blob):
    public = ROOT / "models/tokenizer"
    data = {}
    manifest = json.loads((public / "manifest.json").read_text())
    for fname, addr, n in [
        ("offsets.bin", OFFSETS, 4 * (N + 1)),
        ("bytes.bin", BYTES, SIZE),
    ]:
        raw = integration.native.elf._linked_data(blob, addr, n, 4)
        require(raw == (public / fname).read_bytes(), "different linked table " + fname)
        digest = hashlib.sha256(raw).hexdigest()
        require(digest == manifest["files"][fname], "changed pinned tokenizer table")
        data[fname] = {"address": hex(addr), "size": n, "sha256": digest}
        if fname == "offsets.bin":
            offsets = struct.unpack(f"<{N + 1}I", raw)
            lengths = [b - a for a, b in itertools.pairwise(offsets)]
            require(
                offsets[0] == 0 and offsets[-1] == SIZE and min(lengths) > 0,
                "unordered vocabulary",
            )
            data["checked_entries"] = len(lengths)
            data["byte_lengths"] = [min(lengths), max(lengths)]
    return data


def pushes(program):
    t = TextTrace(program, PUSH)
    t.sp = Stack(96)
    t.x[:5] = ["state", "id", "dest", "capacity", bv(1)]
    t.x[8] = "decode_result"
    g = {}

    def add(name, t, pre, want, **checks):
        g[name] = (t, pre, want, checks)

    for empty in (True, False):
        q = t.at(PUSH).walk({0xB3D864}, (empty,))
        add(
            "push_setup_" + str(int(empty)),
            q,
            "true",
            app("=" if empty else "distinct", "capacity", bv(0)),
            args=facts(
                [
                    (q.x[19], "decode_result"),
                    (q.x[20], "state"),
                    (q.x[21], "capacity"),
                    (q.x[22], "dest"),
                    (q.x[23], widen(narrow("id", 32), 32)),
                    (q.x[24], bv(1)),
                ]
            ),
            clear=call_arguments(
                q, [] if empty else [(ZERO, ["dest", bv(0), "capacity"])]
            ),
            direct_writes=store_list(q, []),
        )
    base = q
    id32 = narrow("id", 32)
    valid = app("bvult", id32, bv(N, 32))
    spec = join(app("bvuge", id32, bv(151643, 32)), app("bvult", id32, bv(151657, 32)))
    offset = indexed(bv(OFFSETS), widen(id32, 32))
    lo, hi = rd(offset, 32), rd(plus(offset, 4), 32)
    lookup = join(app("bvult", lo, hi), app("bvule", hi, bv(SIZE, 32)))
    for label, decisions, stop, pre, guard in [
        ("skip_special", (False,), None, "true", spec),
        ("padded_or_invalid_id", (True, False), None, "true", app("not", valid)),
        (
            "ordinary_token_bytes",
            (True, True, False, False, True),
            0xB3D964,
            lookup,
            join(valid, app("not", spec)),
        ),
    ]:
        q = base.at(0xB3D864).walk({stop}, decisions)
        if stop is None:
            writes = (
                [(plus("decode_result", 8), 64, bv(0)), ("decode_result", 8, bv(0, 8))]
                if label == "skip_special"
                else [
                    (plus("state", 8), 32, bv(0, 32)),
                    ("state", 64, bv(0)),
                    ("decode_result", 16, bv(0x301, 16)),
                ]
            )
            checks = {
                "published": store_list(q, writes),
                "returned": facts(
                    [
                        (q.sp, Stack(96)),
                        (q.ret, "r30"),
                        *[(q.x[i], f"r{i}") for i in range(19, 31)],
                    ]
                ),
            }
        else:
            checks = {
                "byte_kernel_constants": facts(
                    [
                        (q.x[19], "decode_result"),
                        (q.x[20], "state"),
                        (q.x[21], "capacity"),
                        (q.x[22], "dest"),
                        (q.x[12], app("bvor", bits(Stack(8)), bv(3))),
                        (q.x[16], Stack(8)),
                        (q.x[15], app("bvneg", "capacity")),
                        (q.x[17], bv(1)),
                        (q.x[18], bv(0xEF)),
                        (q.x[1], bv(0xBDBF)),
                        (q.x[2], bv(16)),
                        (q.x[3], bv(2)),
                        (q.x[4], bv(4)),
                        (q.x[5], bv(0xBFEF)),
                        (q.x[6], bv(0xBD)),
                    ]
                ),
                "token_span": facts(
                    [
                        (q.x[9], widen(app("bvsub", hi, lo), 32)),
                        (q.x[13], app("bvadd", bv(BYTES), widen(lo, 32))),
                        (q.x[10], bv(0)),
                        (q.x[11], bv(0)),
                        (q.x[14], plus("state", 8)),
                        (q.x[0], rd("state", 64)),
                    ]
                ),
                "only_table_and_state_loads": facts(
                    [
                        (a, b)
                        for (a, _), b in zip(
                            q.loads, [offset, plus(offset, 4), "state"]
                        )
                    ]
                )
                if [n for _, n in q.loads] == [32, 32, 64]
                else "false",
                "direct_writes": store_list(q, []),
            }
        add(label, q, pre, guard, **checks)
    return g
