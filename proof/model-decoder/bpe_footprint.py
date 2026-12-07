"""Constrain every non-stack load, including overlap order for the in-place shift."""

from bpe_init import B, S
from bpe_machine import INITIAL, MERGES, add, scaled, shr
from first_max_machine import bv, eq, join
from prefill_machine import minus, plus, rd, widen


def footprints(cuts):
    mid = add("low", shr(minus("high", "low"), 1))
    row = scaled(bv(MERGES), mid, 4)
    matched = scaled(bv(MERGES), "record", 4)
    for name, (state, _, _, props) in cuts.items():
        want = []
        if name.startswith("pair_") and name != "pair_entry":
            size = 4 if name.startswith("pair_left") else 8
            want = [(plus(row, k), 8) for k in range(size)]
        elif name.startswith("initial_four_") or name in (
            "initial_scalar_again",
            "initial_scalar_end",
        ):
            n = 4 if name.startswith("initial_four_") else 1
            dst = [add(B, plus("i", k)) for k in range(n)]
            want = [(d, 8) for d in dst] + [
                (scaled(bv(INITIAL), widen(rd(d, 8), 8)), 32) for d in dst
            ]
        elif name == "adjacent_pair_call":
            want = [(scaled(S, plus("j", k)), 32) for k in range(2)]
        elif name.startswith("lookup_") and name != "lookup_absent":
            want = [(plus(matched, 8), 32)] + (
                [(plus(matched, 12), 32)] if name == "lookup_improved" else []
            )
        elif name.startswith("shift_eight_"):
            source = scaled(S, add(plus("at", 2), "i"))
            want = [(source, 128), (plus(source, 16), 128)]
        elif name.startswith("shift_one_"):
            want = [(scaled(S, plus("j", 1)), 32)]
        elif name.startswith("publish_eight_"):
            p = scaled(S, "i")
            want = [(p, 128), (plus(p, 16), 128)]
        elif name.startswith("publish_one_"):
            want = [(scaled(S, "i"), 32)]
        props["exact_external_loads"] = (
            join(*(eq(a, b) for (a, _), (b, _) in zip(state.loads, want)))
            if [n for _, n in state.loads] == [n for _, n in want]
            else "false"
        )
        if name.startswith(("shift_eight_", "publish_eight_")):
            props["both_reads_before_copy"] = (
                "true" if state.events == list("RRWW") else "false"
            )
