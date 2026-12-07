#!/usr/bin/env python3
"""Negative tests for cleanup source selection and loader/code authentication."""
import importlib.util
import hashlib
from pathlib import Path
import struct
import unittest

SPEC = importlib.util.spec_from_file_location("native_wipe_elf", Path(__file__).with_name("elf.py"))
elf = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(elf)

BASE, TEXT, STRINGS, SYMTAB, SECTIONS = 0x400000, 0x200, 0x400, 0x500, 0x700
HELPER = "_RNvNtCs123_12confined_tee6memory11clear_bytes"
ADAPTER = ("_RNvXs1_NtCs123_12confined_tee5noiseNtB5_10Primitives"
           "NtNtCs456_17confined_boundary8noise_nk10Primitives4wipe")
HMAC = ("_RINvNtCs456_17confined_boundary8noise_nk4hmac"
        "NtNtCs123_12confined_tee5noise10PrimitivesECs789_13nitro_service")
HASH = ADAPTER[:-len("4wipe")] + "4hash"
HMAC_TEXT = 0x200
HMAC_HELPER = HMAC_TEXT + 225704
HMAC_HASH = HMAC_TEXT + 228208
HMAC_ADAPTER = HMAC_TEXT + 228848
HMAC_STRINGS, HMAC_SYMTAB, HMAC_SECTIONS = 0x39000, 0x39400, 0x39800


def hmac_fixture(extra_symbols=(), base=BASE, linux=False):
    """Fixed full caller layout; hash code is deliberately an unproved stub."""
    data = bytearray(HMAC_SECTIONS + 256)
    data[:16] = b"\x7fELF\x02\x01\x01" + bytes(9)
    struct.pack_into("<HHIQQQIHHHHHH", data, 16,
                     2, 183, 1, base + HMAC_TEXT, 64, HMAC_SECTIONS, 0, 64, 56, 1, 64, 4, 0)
    struct.pack_into("<IIQQQQQQ", data, 64, 1, 5, 0, base, base, len(data), len(data), 65536)
    struct.pack_into("<73I", data, HMAC_TEXT, *elf.HMAC_WORDS)
    shift = 3556 if linux else 0
    if linux:
        for offset, word in [(84, 0x9400e240), (112, 0x9400e239),
                             (128, 0x9400e2d5), (144, 0x9400e2d1)]:
            struct.pack_into("<I", data, HMAC_TEXT + offset, word)
    struct.pack_into("<6I", data, (HMAC_HELPER + shift), *elf.HELPER_WORDS)
    struct.pack_into("<3I", data, (HMAC_ADAPTER + shift), *elf.ADAPTER_PREFIX, 0x17fffcec)
    struct.pack_into("<41I", data, (HMAC_HASH + shift), 0xd65f03c0, *([0xd503201f] * 40))
    entries = [(HMAC, base + HMAC_TEXT, 292, 0x02),
               (HELPER, base + (HMAC_HELPER + shift), 24, 0x12),
               (ADAPTER, base + (HMAC_ADAPTER + shift), 12, 0x12),
               (HASH, base + (HMAC_HASH + shift), 164, 0x12), *extra_symbols]
    strings = b"\0"
    for i, (name, address, size, info) in enumerate(entries, 1):
        index = len(strings)
        strings += name.encode("ascii") + b"\0"
        struct.pack_into("<IBBHQQ", data, HMAC_SYMTAB + 24 * i, index, info, 0, 1, address, size)
    assert len(strings) <= HMAC_SYMTAB - HMAC_STRINGS
    data[HMAC_STRINGS:HMAC_STRINGS + len(strings)] = strings
    struct.pack_into("<IIQQQQIIQQ", data, HMAC_SECTIONS + 64,
                     0, 1, 6, base + HMAC_TEXT, HMAC_TEXT,
                     HMAC_ADAPTER + shift + 12 - HMAC_TEXT, 0, 0, 4, 0)
    struct.pack_into("<IIQQQQIIQQ", data, HMAC_SECTIONS + 128,
                     0, 3, 0, 0, HMAC_STRINGS, len(strings), 0, 0, 1, 0)
    struct.pack_into("<IIQQQQIIQQ", data, HMAC_SECTIONS + 192,
                     0, 2, 0, 0, HMAC_SYMTAB, 24 * (len(entries) + 1), 2, 1, 8, 24)
    return data


def fixture(extra_symbols=()):
    """Small static ELF with one executable load and genuine A64 cleanup code."""
    data = bytearray(0x800)
    data[:16] = b"\x7fELF\x02\x01\x01" + bytes(9)
    struct.pack_into("<HHIQQQIHHHHHH", data, 16,
                     2, 183, 1, BASE + TEXT, 64, SECTIONS, 0, 64, 56, 1, 64, 4, 0)
    struct.pack_into("<IIQQQQQQ", data, 64, 1, 5, 0, BASE, BASE, len(data), len(data), 65536)
    # CBZ X1; SUBS X1,1; STRB WZR,[X0]; ADD X0,1; B.NE; RET X30.
    struct.pack_into("<6I", data, TEXT,
                     0xb40000a1, 0xf1000421, 0x3900001f, 0x91000400, 0x54ffffa1, 0xd65f03c0)
    # MOV X0,X1; MOV X1,X2; B helper.
    struct.pack_into("<3I", data, TEXT + 32, 0xaa0103e0, 0xaa0203e1, 0x17fffff6)
    # A diagnostic caller: BL helper; RET X30. It is deliberately not a proof
    # fixture for caller behavior (this block does not preserve incoming LR).
    struct.pack_into("<2I", data, TEXT + 64, 0x97fffff0, 0xd65f03c0)
    entries = [(HELPER, BASE + TEXT, 24, 0x12),
               (ADAPTER, BASE + TEXT + 32, 12, 0x12),
               ("diagnostic_caller", BASE + TEXT + 64, 8, 0x12), *extra_symbols]
    strings = b"\0"
    for i, (name, address, size, info) in enumerate(entries, 1):
        idx = len(strings)
        strings += name.encode("ascii") + b"\0"
        struct.pack_into("<IBBHQQ", data, SYMTAB + 24 * i, idx, info, 0, 1, address, size)
    assert len(strings) <= SYMTAB - STRINGS
    data[STRINGS:STRINGS + len(strings)] = strings
    struct.pack_into("<IIQQQQIIQQ", data, SECTIONS + 64,
                     0, 1, 6, BASE + TEXT, TEXT, 0x100, 0, 0, 4, 0)
    struct.pack_into("<IIQQQQIIQQ", data, SECTIONS + 128,
                     0, 3, 0, 0, STRINGS, len(strings), 0, 0, 1, 0)
    struct.pack_into("<IIQQQQIIQQ", data, SECTIONS + 192,
                     0, 2, 0, 0, SYMTAB, 24 * (len(entries) + 1), 2, 1, 8, 24)
    return data


class ExtractTests(unittest.TestCase):
    def test_real_instruction_shapes_and_actual_branch_target(self):
        result = elf.extract(fixture())
        self.assertEqual(result["symbols"]["helper"]["address"], BASE + TEXT)
        self.assertEqual(result["symbols"]["helper"]["file_offset"], TEXT)
        self.assertEqual(result["symbols"]["noise_adapter"]["size"], 12)
        self.assertEqual(result["words"]["helper"][2], 0x3900001f)
        self.assertEqual(result["words"]["noise_adapter"][-1], 0x17fffff6)
        self.assertTrue(result["direct_callers_are_diagnostic_only"])
        self.assertEqual([(x["address"], x["instruction"], x["target"])
                          for x in result["direct_callers"]],
                         [(BASE + TEXT + 40, "B", "helper"),
                          (BASE + TEXT + 64, "BL", "helper")])

    def test_each_helper_instruction_change_is_rejected(self):
        for i in range(6):
            with self.subTest(instruction=i):
                data = fixture()
                data[TEXT + i * 4] ^= 1
                with self.assertRaisesRegex(ValueError, "unsupported.*helper"):
                    elf.extract(data)

    def test_adapter_wrong_arguments_wrong_target_and_call_are_rejected(self):
        for position, word in [(32, 0xaa0203e0), (36, 0xaa0103e1),
                               (40, 0x17fffff7), (40, 0x97fffff6)]:
            with self.subTest(position=position, word=hex(word)):
                data = fixture()
                struct.pack_into("<I", data, TEXT + position, word)
                with self.assertRaisesRegex(ValueError, "adapter"):
                    elf.extract(data)

    def test_missing_and_wrong_source_path_are_rejected(self):
        for old, new in [(b"clear_bytes", b"clear_bytex"),
                         (b"confined_tee", b"confined_tex"),
                         (b"noise_nk", b"noise_nx")]:
            with self.subTest(old=old):
                data = bytes(fixture()).replace(old, new)
                with self.assertRaisesRegex(ValueError, "exactly one"):
                    elf.extract(data)

    def test_different_crate_instances_are_rejected(self):
        data = bytes(fixture()).replace(ADAPTER.encode(), ADAPTER.replace("Cs123", "Cs789").encode())
        with self.assertRaisesRegex(ValueError, "different.*crate"):
            elf.extract(data)


class HmacExtractTests(unittest.TestCase):
    def test_full_caller_and_calls_bound_to_selected_dependencies(self):
        data = hmac_fixture()
        result = elf.extract_hmac(data)
        self.assertEqual(result["caller"]["size"], 292)
        self.assertEqual(result["caller"]["file_offset"], HMAC_TEXT)
        self.assertEqual(result["words"], elf.HMAC_WORDS)
        self.assertEqual(result["relative_offsets"], elf.HMAC_RELATIVE_OFFSETS)
        self.assertEqual([(entry["offset"], entry["target"], entry["target_address"])
                          for entry in result["calls"]],
                         [(84, "noise_hash", BASE + HMAC_HASH),
                          (112, "noise_hash", BASE + HMAC_HASH),
                          (128, "noise_adapter", BASE + HMAC_ADAPTER),
                          (144, "noise_adapter", BASE + HMAC_ADAPTER)])
        self.assertEqual(result["stack_layout"]["digest"], {"offset": 128, "size": 32})
        self.assertTrue(result["conditional_on_hash_contract"])
        self.assertTrue(result["decoder_is_not_a_proof"])
        self.assertFalse(result["hash_dependency"]["proved"])

    def test_linux_layout_requires_all_four_matching_branches(self):
        data = hmac_fixture(linux=True)
        result = elf.extract_hmac(data)
        self.assertEqual(result["relative_offsets"], elf.HMAC_LINUX_OFFSETS)
        for offset in (84, 112, 128, 144):
            with self.subTest(offset=offset):
                mixed = data.copy()
                struct.pack_into("<I", mixed, HMAC_TEXT + offset, elf.HMAC_WORDS[offset // 4])
                with self.assertRaisesRegex(ValueError, "unsupported production HMAC instructions"):
                    elf.extract_hmac(mixed)

    def test_shared_base_relocation_preserves_relative_binding(self):
        result = elf.extract_hmac(hmac_fixture(base=0x800000))
        self.assertEqual(result["caller"]["address"], 0x800000 + HMAC_TEXT)
        self.assertEqual(result["relative_offsets"], elf.HMAC_RELATIVE_OFFSETS)

    def test_each_caller_instruction_change_is_rejected(self):
        # Includes stores, argument setup, every call, and return/stack restore.
        for i in range(73):
            with self.subTest(instruction=i):
                data = hmac_fixture()
                data[HMAC_TEXT + 4 * i] ^= 1
                with self.assertRaisesRegex(ValueError, "unsupported production HMAC instructions"):
                    elf.extract_hmac(data)

    def test_redirected_call_and_indirect_call_are_rejected(self):
        for offset, word in [(84, 0x9400dec8), (112, 0xd63f0200),
                              (128, 0x9400df5b), (144, 0x1400df58)]:
            with self.subTest(offset=offset):
                data = hmac_fixture()
                struct.pack_into("<I", data, HMAC_TEXT + offset, word)
                with self.assertRaises(ValueError):
                    elf.extract_hmac(data)

    def test_hash_bytes_are_recorded_without_claiming_a_hash_proof(self):
        before = elf.extract_hmac(hmac_fixture())["hash_dependency"]
        data = hmac_fixture()
        data[HMAC_HASH] ^= 1
        after = elf.extract_hmac(data)["hash_dependency"]
        self.assertNotEqual(before["words"], after["words"])
        self.assertNotEqual(before["sha256"], after["sha256"])
        self.assertEqual(after["sha256"], hashlib.sha256(data[HMAC_HASH:HMAC_HASH + 164]).hexdigest())
        self.assertFalse(after["proved"])

    def test_wrong_source_paths_and_crate_instances_are_rejected(self):
        for name, changed in [(HMAC, HMAC.replace("4hmac", "4hmab")),
                              (HMAC, HMAC.replace("Cs123", "Cs124")),
                              (HMAC, HMAC.replace("Cs456", "Cs457")),
                              (HMAC, HMAC.replace("nitro_service", "nitro_servicx")),
                              (HASH, HASH.replace("4hash", "4hasx")),
                              (HASH, HASH.replace("Cs123", "Cs124"))]:
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                elf.extract_hmac(bytes(hmac_fixture()).replace(name.encode(), changed.encode()))

    def test_duplicate_and_zero_size_duplicate_symbols_are_rejected(self):
        for name, address, size in [(HMAC, BASE + HMAC_TEXT, 292),
                                    (HMAC, BASE + HMAC_TEXT, 0),
                                    (HASH, BASE + HMAC_HASH, 164),
                                    (HASH, BASE + HMAC_HASH, 0)]:
            with self.subTest(name=name, size=size), self.assertRaises(ValueError):
                elf.extract_hmac(hmac_fixture([(name, address, size, 0x12)]))

    def test_aliases_and_crossing_overlap_are_rejected(self):
        for target in (HMAC_TEXT, HMAC_HASH):
            for delta, size, info in [(0, 4, 0x12), (4, 0, 0x12), (-4, 8, 0x12), (0, 0, 0x10)]:
                with self.subTest(target=target, delta=delta, size=size), self.assertRaisesRegex(ValueError, "alias/overlap"):
                    elf.extract_hmac(hmac_fixture([("caller_alias", BASE + target + delta, size, info)]))

    def test_wrong_dependency_layout_is_rejected(self):
        # Both cleanup functions move together, retaining their own valid B,
        # but the caller's fixed BL displacement no longer selects them.
        data = hmac_fixture()
        for index, offset, size in ((2, HMAC_HELPER, 24), (3, HMAC_ADAPTER, 12)):
            raw = bytes(data[offset:offset + size])
            data[offset - 4:offset - 4 + size] = raw
            struct.pack_into("<Q", data, HMAC_SYMTAB + 24 * index + 8, BASE + offset - 4)
        with self.assertRaisesRegex(ValueError, "dependency layout"):
            elf.extract_hmac(data)
        data = hmac_fixture()
        struct.pack_into("<Q", data, HMAC_SYMTAB + 24 * 4 + 8, BASE + HMAC_HASH + 4)
        with self.assertRaisesRegex(ValueError, "dependency layout"):
            elf.extract_hmac(data)

    def test_selected_function_attributes_and_bounds_fail_closed(self):
        for index in (1, 4):
            for offset, fmt, value in [(4, "B", 0x12 if index == 1 else 2), (5, "B", 2), (6, "H", 0xffff),
                                       (8, "Q", BASE + HMAC_TEXT + 1), (16, "Q", 0),
                                       (16, "Q", 288 if index == 1 else 160)]:
                with self.subTest(index=index, offset=offset, value=value):
                    data = hmac_fixture()
                    struct.pack_into("<" + fmt, data, HMAC_SYMTAB + 24 * index + offset, value)
                    with self.assertRaises(ValueError):
                        elf.extract_hmac(data)

    def test_larger_selection_loader_mapping_is_checked(self):
        # Point just HMAC at a new section with a divergent file mapping. The
        # original helper/adapter selection remains valid in its old section.
        data = hmac_fixture()
        data.extend(bytes(64))
        struct.pack_into("<H", data, 60, 5)
        struct.pack_into("<IIQQQQIIQQ", data, HMAC_SECTIONS + 256,
                         0, 1, 6, BASE + HMAC_TEXT, HMAC_TEXT + 4, 292, 0, 0, 4, 0)
        struct.pack_into("<H", data, HMAC_SYMTAB + 24 + 6, 4)
        with self.assertRaisesRegex(ValueError, "mapping"):
            elf.extract_hmac(data)

    def test_malformed_images_are_rejected_by_both_extractors(self):
        for change in ("arch", "truncated", "dynamic", "load-pages"):
            data = hmac_fixture()
            if change == "arch":
                struct.pack_into("<H", data, 18, 62)
            elif change == "truncated":
                del data[-1:]
            else:
                struct.pack_into("<H", data, 56, 2)
                if change == "dynamic":
                    struct.pack_into("<IIQQQQQQ", data, 120, 2, 0, 0, 0, 0, 0, 0, 0)
                else:
                    struct.pack_into("<IIQQQQQQ", data, 120,
                                     1, 5, 0x100, BASE + 0x100, BASE + 0x100, 4, 4, 65536)
            with self.subTest(change=change), self.assertRaises(ValueError):
                elf.extract_hmac(data)

    def test_duplicate_selected_symbol_is_rejected(self):
        data = fixture([(HELPER, BASE + TEXT, 24, 0x12)])
        with self.assertRaisesRegex(ValueError, "exactly one"):
            elf.extract(data)

    def test_zero_size_selected_duplicate_is_rejected(self):
        data = fixture([(HELPER, BASE + TEXT, 0, 0x12)])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            elf.extract(data)

    def test_alias_and_overlapping_functions_are_rejected(self):
        for address, size, info in [(BASE + TEXT, 24, 0x12),
                                    (BASE + TEXT + 4, 0, 0x12),
                                    (BASE + TEXT - 4, 8, 0x12),
                                    (BASE + TEXT, 0, 0x10)]:
            with self.subTest(address=address, size=size, info=info):
                data = fixture([("cleanup_alias", address, size, info)])
                with self.assertRaisesRegex(ValueError, "alias/overlap"):
                    elf.extract(data)

    def test_wrong_architecture_endian_and_dynamic_loader_are_rejected(self):
        variants = []
        data = fixture(); struct.pack_into("<H", data, 18, 62); variants.append(data)
        data = fixture(); data[5] = 2; variants.append(data)
        data = fixture(); struct.pack_into("<H", data, 56, 2)
        struct.pack_into("<IIQQQQQQ", data, 120, 2, 0, 0, 0, 0, 0, 0, 0)
        variants.append(data)
        for i, data in enumerate(variants):
            with self.subTest(variant=i), self.assertRaises(ValueError):
                elf.extract(data)

    def test_section_loader_disagreement_is_rejected(self):
        data = fixture()
        struct.pack_into("<Q", data, SECTIONS + 64 + 24, TEXT + 4)
        with self.assertRaisesRegex(ValueError, "mapping"):
            elf.extract(data)

    def test_later_load_page_alias_is_rejected(self):
        data = fixture(); data.extend(bytes(0x104))
        struct.pack_into("<H", data, 56, 2)
        struct.pack_into("<IIQQQQQQ", data, 120,
                         1, 5, 0x900, BASE + 0x900, BASE + 0x900, 4, 4, 65536)
        with self.assertRaisesRegex(ValueError, "overlapping ELF load pages"):
            elf.extract(data)

    def test_local_hidden_zero_sized_and_oversized_selection_is_rejected(self):
        for offset, fmt, value in [(SYMTAB + 24 + 4, "B", 2),
                                   (SYMTAB + 24 + 5, "B", 2),
                                   (SYMTAB + 24 + 16, "Q", 0),
                                   (SYMTAB + 24 + 16, "Q", 68)]:
            with self.subTest(offset=offset, value=value):
                data = fixture(); struct.pack_into("<" + fmt, data, offset, value)
                with self.assertRaises(ValueError):
                    elf.extract(data)

    def test_truncated_and_invalid_table_inputs_fail_closed(self):
        for length in [0, 63, 200, SECTIONS + 255]:
            with self.subTest(length=length), self.assertRaises(ValueError):
                elf.extract(fixture()[:length])
        data = fixture(); struct.pack_into("<Q", data, SECTIONS + 192 + 24, len(data) + 1)
        with self.assertRaises(ValueError):
            elf.extract(data)


if __name__ == "__main__":
    unittest.main()
