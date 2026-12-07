"""Check the committed seven ordered libc schedules against the native vector digest."""
import re
import unittest

import check_prepare_scalar_pcs as scalar


class ScalarPcs(unittest.TestCase):
    def test_reconstruct_native_vectors(self):
        text = scalar.TABLE.read_text()
        cases = re.findall(r"^        (\d+)=>\n((?:            seq!\[[^\n]+\n)+)", text, re.M)
        data = {fee: [int(pc, 16) for pc in re.findall(r"(0x[0-9a-f]+)u64", rows)]
                for fee, rows in cases}
        self.assertEqual(len(data), 7)
        self.assertEqual(scalar.render(data), text)
        # A trace at the right price can execute a different instruction sequence.
        data["50"][0], data["50"][1] = data["50"][1], data["50"][0]
        with self.assertRaises(ValueError):
            scalar.render(data)
