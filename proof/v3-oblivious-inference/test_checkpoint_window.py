"""Offline regression for all checkpoint cut positions, including repeated RIPs."""
from collections import defaultdict
import re
import unittest

import check_checkpoint_window as window


def reconstruct():
    ordered = [None] * 4081
    pattern = r"^\s*(0x[0-9a-f]+)=>([0-9]+|seq!\[[0-9,]+\]),$"
    for pc, literal in re.findall(pattern, window.TABLE.read_text(), re.M):
        for value in re.findall(r"\d+", literal):
            rank = int(value) - 1
            if not 0 <= rank < len(ordered) or ordered[rank] is not None:
                raise ValueError("overlapping native positions")
            ordered[rank] = int(pc, 16)
    if None in ordered:
        raise ValueError("missing native position")
    return ordered


def replay(rows, positions):
    seen = defaultdict(int)
    previous = 0
    for site in rows:
        i = seen[site]
        seen[site] += 1
        if i >= len(positions[site]) or positions[site][i] != previous + 1:
            raise ValueError("non-consecutive native visit")
        previous = positions[site][i]
        yield previous


class CheckpointWindow(unittest.TestCase):
    def test_native_prefixes(self):
        master = reconstruct()
        native = {}
        for cached in (False, True):
            for match in (False, True):
                cls = ("cached" if cached else "lookup") + ("_match" if match else "_miss")
                pcs = master[:4076] if cached else master[:4057] + master[4076:]
                if not match:
                    pcs = pcs[:1125] + pcs[1139:]
                native[cls] = pcs
                positions = defaultdict(list)
                for j, pc in enumerate(pcs, start=1):
                    positions[pc].append(j)
                self.assertEqual(list(replay(pcs, positions)), list(range(1, len(pcs)+1)))
                self.assertEqual(positions[0xdbe7d8], [1125, 1923 if match else 1909])
                self.assertEqual(positions[pcs[-1]], [len(pcs)])
                # Same endpoints and same size do not validate a reordered interior.
                mutation = pcs.copy()
                mutation[1], mutation[2] = mutation[2], mutation[1]
                with self.assertRaises(ValueError):
                    list(replay(mutation, positions))
        self.assertEqual(window.render(native), window.TABLE.read_text())
