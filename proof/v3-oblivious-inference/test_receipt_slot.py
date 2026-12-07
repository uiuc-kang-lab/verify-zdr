"""Exercise duplicate registration and consumption at the enrolled owner."""
import itertools
import unittest

from trusted_mailbox_epoch import ReceiptSlot


class ReceiptSlotTest(unittest.TestCase):
    def test_first_timely_record(self):
        first = b"V3A1" + bytes(12)
        second = b"V3A1" + bytes(range(12))
        for times in itertools.combinations_with_replacement((9,10,11),2):
            for ticket, status in itertools.product((0,1),repeat=2):
                with self.subTest(times=times,ticket=ticket,status=status):
                    slot = ReceiptSlot(10)
                    buffer = bytearray(first)
                    self.assertEqual(slot.register(buffer,times[0]),times[0]<10)
                    buffer[-1] = 255
                    self.assertFalse(slot.register(second,times[1]))
                    ready = times[0]<10 and ticket==1
                    self.assertEqual(slot.cutoff(bytes([ticket]),max(times[-1],10)),bytes([ready]))
                    self.assertFalse(slot.register(second,12))
                    self.assertEqual(slot.take_joined_record(status),first if ready and status==0 else None)
                    self.assertIsNone(slot.take_joined_record(0))

    def test_invalid_candidate_does_not_consume_slot(self):
        slot = ReceiptSlot(10)
        for invalid in (b"V3A1",bytes(16)):
            with self.assertRaises(ValueError):
                slot.register(invalid,1)
        self.assertTrue(slot.register(b"V3A1"+bytes(12),2))
