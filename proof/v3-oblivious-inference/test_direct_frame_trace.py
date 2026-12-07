import unittest

from genuine_frame_decoder import completed_frame_writes


def write(cursor, width, result):
    return f"write(0x7, {0x1000+cursor:#x}, {width:#x}) = {result}"


class DirectFrameTraceTest(unittest.TestCase):
    def test_every_short_cursor_is_independent_of_interruptions(self):
        interrupted = "-1 EINTR (Interrupted system call)"
        for n in range(1,17):
            lines = [write(0,17,interrupted), write(0,17,hex(n)),
                     write(n,17-n,interrupted), write(n,17-n,hex(17-n))]
            self.assertEqual(completed_frame_writes(lines,7),
                             dict(interrupted=2,short_writes=1,loop_instructions=31))

    def test_rejects_substituted_cursor_or_incomplete_write(self):
        first = write(0,17,"0x8")
        for lines in ([first], [first,write(7,9,"0x9")], [first,write(8,10,"0x9")],
                      [first,write(8,9,"0xa")], [write(0,17,"0")],
                      [write(0,17,"0x11"),first], [first,"close(7) = 0",write(8,9,"0x9")]):
            with self.subTest(lines=lines), self.assertRaises(ValueError):
                completed_frame_writes(lines,7)
