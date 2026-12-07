#!/usr/bin/env python3
"""Small adversarial ELF fixtures for the packaging permission gate."""
import hashlib
from pathlib import Path
import struct
import tempfile
import unittest

from build_manifest import inspect_elf


class ElfPermissions(unittest.TestCase):
    def fixture(self, *, machine=62, section_flags=2, segment_flags=4,
                alias_flags=None):
        data = bytearray(8192 + 64 + 3 * 64)
        names = b'\0.shstrtab\0.qwen_weights\0'
        data[4096:4100] = b'abcd'
        data[8192:8192+len(names)] = names
        programs = [(1, segment_flags, 4096, 0x401000, 0, 4, 4, 4096)]
        if alias_flags is not None:
            programs.append((1, alias_flags, 4096, 0x801000, 0, 4, 4, 4096))
        header = (b'\x7fELF\x02\x01\x01' + b'\0' * 9, 3, machine, 1,
                  0, 64, 8256, 0, 64, 56, len(programs), 64, 3, 1)
        struct.pack_into('<16sHHIQQQIHHHHHH', data, 0, *header)
        for index, program in enumerate(programs):
            struct.pack_into('<IIQQQQQQ', data, 64+index*56, *program)
        sections = [(0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
                    (1, 3, 0, 0, 8192, len(names), 0, 0, 1, 0),
                    (11, 1, section_flags, 0x401000, 4096, 4, 0, 0, 4096, 0)]
        for index, section in enumerate(sections):
            struct.pack_into('<IIQQQQIIQQ', data, 8256+index*64, *section)
        return data

    def inspect(self, data, expected_size=4, digest=None):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'fixture.elf'
            path.write_bytes(data)
            return inspect_elf(path, expected_size,
                               digest or hashlib.sha256(b'abcd').hexdigest())

    def test_read_only_x86_and_arm(self):
        for machine, name in [(62, 'x86_64'), (183, 'aarch64')]:
            report = self.inspect(self.fixture(machine=machine))
            self.assertTrue(report['passed'])
            self.assertEqual(report['architecture'], name)

    def test_writable_or_executable_section_rejected(self):
        for flags in [0, 3, 6, 7]:
            with self.assertRaises(ValueError):
                self.inspect(self.fixture(section_flags=flags))

    def test_writable_or_executable_segment_rejected(self):
        for flags in [0, 5, 6, 7]:
            with self.assertRaises(ValueError):
                self.inspect(self.fixture(segment_flags=flags))

    def test_other_writable_mapping_of_weight_bytes_rejected(self):
        for flags in [5, 6, 7]:
            with self.assertRaises(ValueError):
                self.inspect(self.fixture(alias_flags=flags))

    def test_changed_weight_content_or_size_rejected(self):
        with self.assertRaises(ValueError):
            self.inspect(self.fixture(), digest='0' * 64)
        with self.assertRaises(ValueError):
            self.inspect(self.fixture(), expected_size=8)

    def test_truncated_or_unsupported_elf_rejected(self):
        for data in [self.fixture()[:63], self.fixture()[:-1],
                     self.fixture(machine=3)]:
            with self.assertRaises(ValueError):
                self.inspect(data)

    def test_virtual_address_alias_rejected(self):
        data = self.fixture(alias_flags=6)
        # Different file bytes but the same virtual mapping still grant write.
        struct.pack_into('<IIQQQQQQ', data, 120, 1, 6, 4200,
                         0x401000, 0, 4, 4, 4096)
        with self.assertRaises(ValueError):
            self.inspect(data)

    def test_adjacent_writable_bytes_in_same_page_rejected(self):
        data = self.fixture(alias_flags=6)
        # Disjoint byte ranges still overlap at the loader's page granularity.
        struct.pack_into('<IIQQQQQQ', data, 120, 1, 6, 4104,
                         0x401008, 0, 4, 4, 4096)
        with self.assertRaises(ValueError):
            self.inspect(data)


if __name__ == '__main__':
    unittest.main()
