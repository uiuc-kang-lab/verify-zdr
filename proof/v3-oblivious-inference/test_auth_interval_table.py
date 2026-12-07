"""Reconstruct the native vectors from the committed inverse tables without guest artifacts."""
import re
import unittest

import check_auth_interval_table as intervals


def reconstruct(path, size):
    ordered = [None] * size
    pattern = r"^\s*(0x[0-9a-f]+)=>([0-9]+|seq!\[[0-9,int]+\]),$"
    for address, entries in re.findall(pattern, path.read_text(), re.M):
        positions = re.findall(r"(\d+)int", entries) if entries.startswith("seq!") else [entries]
        for item in positions:
            index = int(item) - 1
            if not 0 <= index < size or ordered[index] is not None:
                raise ValueError(f"overlapping or out-of-range position {item}")
            ordered[index] = int(address, 16)
    if None in ordered:
        raise ValueError("incomplete native vector")
    return ordered


class AuthIntervalTable(unittest.TestCase):
    def test_entry_vectors(self):
        match = reconstruct(intervals.TABLE, 1845)
        miss = match[:994] + match[1008:]
        self.assertEqual(intervals.render({"match": match, "miss": miss}), intervals.TABLE.read_text())
        self.assertEqual(miss[-1], 0xa7a02d)

    def test_first_read_classes(self):
        match = reconstruct(intervals.FIRST_TABLE, 3520)
        cold = {"match": match, "miss": match[:994] + match[1027:]}
        warm = {}
        for name, pcs in cold.items():
            self.assertEqual(pcs.count(0xd568fa), 1)
            self.assertEqual(pcs[-1], 0xdb4ec0)
            self.assertNotIn(0xdb4ec5, pcs)
            warm[name] = [pc for pc in pcs if pc != 0xd568fa]
        table = intervals.FIRST_TABLE.read_text()
        self.assertEqual(intervals.render_first(cold), table)
        self.assertEqual(intervals.render_first(warm, warm=True), table)
        with self.assertRaises(ValueError):
            intervals.render_first(warm)

        # Moving one PC across a cut preserves length, but invalidates native order.
        changed = {key: pcs.copy() for key, pcs in warm.items()}
        changed["match"][0], changed["match"][1] = changed["match"][1], changed["match"][0]
        with self.assertRaises(ValueError):
            intervals.render_first(changed, warm=True)
