"""Exercise exact rank extraction and whole-stream rejection."""

from hashlib import sha256
from io import BytesIO, StringIO
from pathlib import Path
import runpy
import unittest


DECODE = runpy.run_path(str(Path(__file__).with_name("words.py")))["decode_ranks"]


class ShortReads(BytesIO):
    def read(self, size):
        return super().read(min(size, 3))

    def seek(self, *args):
        raise AssertionError("a signed entropy stream must be verified in one pass")


class EntropyWordsTest(unittest.TestCase):
    def decode(self, data, population, draws):
        return DECODE(BytesIO(data), population, draws)

    def test_no_entropy_is_consumed_for_a_single_remaining_unit(self):
        self.assertEqual(self.decode(b"", 1, 1), [0])
        self.assertEqual(self.decode(b"", 0, 0), [])
        self.assertEqual(self.decode(b"", 1, 0), [])
        with self.assertRaisesRegex(ValueError, "trailing"):
            self.decode(b"\x00", 1, 1)

    def test_population_boundary_256_and_257(self):
        # 256 divides the word space, so its largest word is accepted.
        self.assertEqual(self.decode(b"\xff" * 17, 256, 1), [255])
        # 256**18 leaves a remainder of one modulo 257.
        self.assertEqual(self.decode(b"\xff" * 17 + b"\xfe", 257, 1), [256])
        with self.assertRaisesRegex(ValueError, "rejection cutoff"):
            self.decode(b"\xff" * 18, 257, 1)
        with self.assertRaisesRegex(ValueError, "short"):
            self.decode(b"\x00" * 17, 257, 1)

    def test_shrinking_width_and_big_endian_ranks(self):
        # The first draw uses 18 bytes at 257, then 17 bytes at 256.
        data = (256).to_bytes(18, "big") + (1).to_bytes(17, "big")
        self.assertEqual(self.decode(data, 257, 2), [256, 1])
        self.assertEqual(DECODE(ShortReads(data), 257, 2), [256, 1])

    def test_accepts_last_word_below_cutoff_and_rejects_without_retry(self):
        population, width = 100, 17
        space = 256**width
        cutoff = (space // population) * population
        self.assertEqual(self.decode((cutoff - 1).to_bytes(width, "big"), population, 1), [99])
        for rejected in (cutoff, space - 1):
            with self.subTest(rejected=rejected):
                data = rejected.to_bytes(width, "big") + b"\x00" * width
                with self.assertRaisesRegex(ValueError, "rejection cutoff"):
                    self.decode(data, population, 1)
        # A rejected second word aborts the campaign after a valid first word.
        data = b"\x00" * 17 + b"\xff" * 17
        with self.assertRaisesRegex(ValueError, "rejection cutoff"):
            self.decode(data, 4, 2)

    def test_short_and_trailing_bytes_reject_complete_stream(self):
        for data, error in ((b"\x00" * 16, "short"), (b"\x00" * 18, "trailing")):
            with self.subTest(size=len(data)), self.assertRaisesRegex(ValueError, error):
                self.decode(data, 2, 2)
        self.assertEqual(self.decode(b"\x00" * 16 + b"\x01", 2, 2), [1, 0])
        with self.assertRaisesRegex(ValueError, "trailing"):
            self.decode(b"\x00", 100, 0)

    def test_large_implicit_population(self):
        population, width = 2**256 + 1, 49
        space = 1 << (8 * width)
        cutoff = space - space % population
        self.assertEqual(self.decode((cutoff - 1).to_bytes(width, "big"), population, 1),
                         [population - 1])
        with self.assertRaisesRegex(ValueError, "rejection cutoff"):
            self.decode(cutoff.to_bytes(width, "big"), population, 1)

    def test_rejects_wrong_counts_and_nonbinary_streams(self):
        for remaining, draws in ((0, 1), (2, 3), (2, -1), (-1, 0), (True, 0), (2, False)):
            with self.subTest(remaining=remaining, draws=draws), self.assertRaisesRegex(ValueError, "integer draws"):
                self.decode(b"", remaining, draws)
        with self.assertRaisesRegex(ValueError, "binary"):
            DECODE(StringIO(""), 1, 0)
        with self.assertRaisesRegex(ValueError, "binary"):
            DECODE(b"", 1, 0)

    def test_matches_digest_in_one_pass_including_empty_stream(self):
        data = (256).to_bytes(18, "big") + (1).to_bytes(17, "big")
        pin = sha256(data).hexdigest()
        self.assertEqual(DECODE(ShortReads(data), 257, 2, expected_sha256=pin), [256, 1])
        self.assertEqual(DECODE(ShortReads(b""), 5, 0, expected_sha256=sha256(b"").hexdigest()), [])
        with self.assertRaisesRegex(ValueError, "differs from the selected digest"):
            DECODE(ShortReads(data[:-1] + b"\x00"), 257, 2, expected_sha256=pin)
        with self.assertRaisesRegex(ValueError, "differs from the selected digest"):
            DECODE(ShortReads(b""), 0, 0, expected_sha256=pin)
        with self.assertRaisesRegex(ValueError, "lowercase SHA-256"):
            DECODE(ShortReads(data), 257, 2, expected_sha256=pin.upper())


if __name__ == "__main__":
    unittest.main()
