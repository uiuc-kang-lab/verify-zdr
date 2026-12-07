"""Check linked SHA256 table selection independently of theorem replay."""
import struct
import unittest
from unittest.mock import patch

import elf


class DispatchTests(unittest.TestCase):
    def setUp(self):
        self.data = bytearray(0x6000)
        struct.pack_into("<Q", self.data, 32, 64)
        struct.pack_into("<HH", self.data, 54, 56, 4)
        for i, (kind, flags, addr, off, length) in enumerate([
                (1, 4, 0x200dc0, 320, 1),
                (1, 6, 0xbab508, 512, 0x4000),
                (0x6474e552, 4, 0xbab508, 512, 0x4000),
                (1, 4, 0x202f10, 0x5000, 32)]):
            struct.pack_into("<IIQQQQQQ", self.data, 64 + i * 56,
                             kind, flags, off, addr, addr, length, length, 8)
        struct.pack_into("<8I", self.data, 0x5000, 0x6a09e667, 0xbb67ae85, 0x3c6ef372,
                         0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19)
        self.nsm = 512 + 0xbab888 - 0xbab508
        self.table = 512 + 0xbadc28 - 0xbab508
        struct.pack_into("<Q", self.data, self.nsm, 0xb12e70)
        struct.pack_into("<9Q", self.data, self.table, 0, 112, 8, 0, 0, 0,
                         0xb420c4, 0xb41fe8, 0xb420e8)
        addresses = dict(constructor=0xb406d8, nsm=0xb12e70, resolver=0xb41264,
                         reset=0xb420c4, input=0xb41fe8, result=0xb420e8, alloc=0xb0e334)
        self.metadata = {name: {"address": addr} for name, addr in addresses.items()}

    def extract(self, data):
        words = {name: [] for name in self.metadata}
        with patch.object(elf, "_sized_functions", return_value=(self.metadata, words)):
            return elf.extract_hash_dispatch(data, {"hash_dependency": {"metadata": {"address": 0xb40c54}}})

    def test_reads_concrete_method_table(self):
        self.assertEqual(self.extract(self.data)["table_prefix"][6:], [0xb420c4, 0xb41fe8, 0xb420e8])

    def test_changed_tag_slot_layout_or_relro_rejected(self):
        for pos in (320, 0x5000, self.nsm, self.table + 8, self.table + 16,
                    self.table + 48, self.table + 56, self.table + 64,
                    64 + 2 * 56, 64 + 2 * 56 + 8):
            with self.subTest(pos=pos):
                mutated = self.data.copy()
                mutated[pos] ^= 1
                with self.assertRaises(ValueError):
                    self.extract(mutated)
