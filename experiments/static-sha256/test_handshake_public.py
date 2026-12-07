import struct
import unittest

import check_handshake_public as checker
import check_writer_public as writer


class PublicGetterBinding(unittest.TestCase):
    def setUp(self):
        self.layout = {"snow_pubkey": {"pc": "0xb41ce0"}}
        self.image = bytearray(0x1800)
        struct.pack_into("<Q", self.image, 32, 64)
        struct.pack_into("<HH", self.image, 54, 56, 2)
        for offset, kind, flags in [(64, 1, 6), (120, 0x6474e552, 4)]:
            struct.pack_into("<II6Q", self.image, offset, kind, flags, 0x1000, 0xbae000,
                             0xbae000, 0x800, 0x800, 0x1000)
        struct.pack_into("<Q", self.image, 0x1428, 0xb41ce0)

    def test_getter_slot(self):
        slot = checker.linked_constants(self.image, self.layout)["snow_pubkey_slot"]
        self.assertEqual(slot["address"], "0xbae428")
        self.assertEqual(slot["sha256"], "bfb2f66d4478b24ad70897c9cb43bc0ff1b62dddd9aa88d6f2f43b459aec01a9")
        self.assertTrue(slot["relro"])

    def test_wrong_pointer(self):
        self.image[0x1428] ^= 4
        with self.assertRaisesRegex(ValueError, "wrong linked Snow"):
            checker.linked_constants(self.image, self.layout)

    def test_short_relro_memory_range(self):
        struct.pack_into("<Q", self.image, 120 + 40, 0x42f)
        with self.assertRaisesRegex(ValueError, "mapped ELF memory range"):
            checker.linked_constants(self.image, self.layout)

    def test_missing_relro(self):
        struct.pack_into("<I", self.image, 120, 0)
        with self.assertRaisesRegex(ValueError, "GNU_RELRO"):
            checker.linked_constants(self.image, self.layout)


class FixedBaseImageBinding(unittest.TestCase):
    def setUp(self):
        self.image = bytearray(0x1010)
        struct.pack_into("<Q", self.image, 32, 64)
        struct.pack_into("<HH", self.image, 54, 56, 1)
        struct.pack_into("<II6Q", self.image, 64, 1, 4, 0x1000, 0x200510,
                         0x200510, 16, 16, 0x1000)
        struct.pack_into("<Q", self.image, 0x1000, 1)
        self.addCleanup(setattr, writer, "FIXED_IMAGES", writer.FIXED_IMAGES)
        writer.FIXED_IMAGES = tuple(row for row in writer.FIXED_IMAGES if row[0] == "choice")

    def test_linked_choice_constant(self):
        record = writer.fixed_images(self.image)["writer_fixed_choice"]
        self.assertEqual((record["address"], record["bytes"]), ("0x200510", 16))

    def test_changed_constant(self):
        self.image[-1] ^= 1
        with self.assertRaisesRegex(ValueError, "wrong linked Dalek choice"):
            writer.fixed_images(self.image)

    def test_complete_runtime_extent(self):
        struct.pack_into("<Q", self.image, 64 + 40, 15)
        with self.assertRaisesRegex(ValueError, "incomplete runtime mapping"):
            writer.fixed_images(self.image)


if __name__ == "__main__":
    unittest.main()
