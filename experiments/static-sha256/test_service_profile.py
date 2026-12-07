import struct
import unittest

from check_service_profile import loaded_images


def small_executable():
    image = bytearray(256)
    image[:7] = b"\x7fELF\x02\x01\x01"
    struct.pack_into("<HHIQQQ", image, 16, 2, 183, 1, 0x2000C0, 64, 0x120)
    struct.pack_into("<HHHHHH", image, 52, 64, 56, 2, 64, 4, 3)
    struct.pack_into("<IIQQQQQQ", image, 64, 1, 4, 0, 0x200000, 0x200000, 192, 192, 4096)
    struct.pack_into("<IIQQQQQQ", image, 120, 1, 5, 192, 0x2000C0, 0x2000C0, 64, 128, 4096)
    return image


class LoadEquality(unittest.TestCase):
    def test_only_section_table_metadata_may_change(self):
        source = small_executable()
        stripped = source.copy()
        struct.pack_into("<Q", stripped, 40, 0x130)
        struct.pack_into("<HH", stripped, 60, 2, 1)
        self.assertEqual(len(loaded_images(source, stripped)), 2)

    def test_code_data_and_entry_changes_are_rejected(self):
        source = small_executable()
        for offset in (24, 179, 228):
            with self.subTest(offset=offset):
                changed = source.copy()
                changed[offset] ^= 1
                with self.assertRaisesRegex(ValueError, "changed loaded bytes"):
                    loaded_images(source, changed)

    def test_permissions_and_zero_fill_extents_are_preserved(self):
        source = small_executable()
        for offset in (124, 160):
            with self.subTest(offset=offset):
                changed = source.copy()
                changed[offset] ^= 1
                with self.assertRaisesRegex(ValueError, "changed the program headers"):
                    loaded_images(source, changed)


if __name__ == "__main__":
    unittest.main()
