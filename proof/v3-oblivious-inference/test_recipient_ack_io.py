import os
from pathlib import Path
import socket
import struct
from tempfile import TemporaryDirectory
import unittest

from check_recipient_ack_kernel import ACK_BYTES, check as kernel_check, check_body
from check_recipient_ack_io import check, loop_cost
from check_recipient_stream_dialogue import check as dialogue
from check_recipient_thread_state import check as thread_state, flag_writers, probe


def change_instruction(image, address, old, replacement, out):
    data = bytearray(image.read_bytes())
    phoff, = struct.unpack_from("<Q",data,32)
    stride, count = struct.unpack_from("<HH",data,54)
    for index in range(count):
        kind,flags,off,vaddr,_,size = struct.unpack_from("<IIQQQQ",data,phoff+index*stride)
        if kind == 1 and flags & 1 and vaddr <= address < vaddr + size:
            at = off + address - vaddr
            assert data[at:at+len(old)] == old and len(old) == len(replacement)
            data[at:at+len(old)] = replacement
            out.write_bytes(data)
            return
    raise ValueError("instruction outside executable segment")


class AckIO(unittest.TestCase):
    def test_exclusive_socketpair(self):
        sender, receiver = socket.socketpair()
        with sender, receiver:
            sender.settimeout(2)
            receiver.settimeout(2)
            for value in (0, 1, 255):
                record = bytes([value])*ACK_BYTES
                self.assertEqual(sender.send(record,socket.MSG_NOSIGNAL), ACK_BYTES)
                self.assertEqual(receiver.recv(ACK_BYTES),record)
                # A separate test-class with two writes deliberately separated
                # by reads exercises every positive two-part suffix position.
                for cut in range(1,ACK_BYTES):
                    self.assertEqual(sender.send(record[:cut]),cut)
                    self.assertEqual(receiver.recv(ACK_BYTES),record[:cut])
                    self.assertEqual(sender.send(record[cut:]),ACK_BYTES-cut)
                    self.assertEqual(receiver.recv(ACK_BYTES-cut),record[cut:])


    @unittest.skipUnless(os.getenv("V3_ACK_ORIGIN") and os.getenv("V3_ACK_LIBC"), "set V3_ACK_ORIGIN and V3_ACK_LIBC")
    def test_enrolled_runtime_and_cursor_control(self):
        origin = Path(os.environ["V3_ACK_ORIGIN"])
        result = check(origin, Path(os.environ["V3_ACK_LIBC"]))
        expected = {"fixed":25, "per_positive_return":{
            "single_thread":62, "disabled":64, "exiting":66, "enabled":93}}
        self.assertEqual(result, {"send":expected, "recv":expected})
        with TemporaryDirectory() as tmp:
            modified = Path(tmp)/"origin"
            change_instruction(origin,0x1aa23d,b"\x49\x01\xd6",b"\x49\x29\xd6",modified)
            with self.assertRaisesRegex(ValueError,"unexpected 1aa23d"):
                loop_cost(modified,0x1aa190,0x5388c0,0x38e709)

    @unittest.skipUnless(os.getenv("V3_ACK_KERNEL"), "set V3_ACK_KERNEL")
    def test_enrolled_kernel_and_chunk_control(self):
        kernel = Path(os.environ["V3_ACK_KERNEL"])
        self.assertEqual(kernel_check(kernel)["successful_ack_skb_bytes"], 27)
        with TemporaryDirectory() as tmp:
            modified = Path(tmp)/"kernel"
            change_instruction(kernel,0xffffffff81909ba0,b"\x83\xe8\x40",b"\x83\xe8\x41",modified)
            with self.assertRaisesRegex(ValueError,"unexpected ffffffff81909ba0"):
                check_body(modified,modified.read_bytes())

    @unittest.skipUnless(all(os.getenv(key) for key in ("V3_ACK_ORIGIN","V3_ACK_LIBC","V3_ACK_KERNEL")),
                         "set V3_ACK_ORIGIN, V3_ACK_LIBC and V3_ACK_KERNEL")
    def test_protected_dialogue(self):
        result = dialogue(*(Path(os.environ[key]) for key in ("V3_ACK_ORIGIN","V3_ACK_LIBC","V3_ACK_KERNEL")))
        self.assertEqual(result["frame_maxima"],[32,4,16560,48,48,4505,4,16384,27])
        self.assertEqual(result["endpoint_cost_at_constant_state"]["enabled"],1062)
        self.assertEqual(result["required_sndbuf"],33248)


    @unittest.skipUnless(all(os.getenv(key) for key in ("V3_ACK_ORIGIN","V3_ACK_LIBC","V3_ACK_LOADER","V3_ACK_KERNEL")),
                         "set V3_ACK_ORIGIN, V3_ACK_LIBC, V3_ACK_LOADER and V3_ACK_KERNEL")
    def test_role_thread_state(self):
        origin, libc, loader, kernel = (Path(os.environ[key]) for key in
                ("V3_ACK_ORIGIN","V3_ACK_LIBC","V3_ACK_LOADER","V3_ACK_KERNEL"))
        costs = thread_state(origin,libc,loader,kernel)
        self.assertEqual((costs["ack_pair"],costs["nine_frame_pair"]),(205,1845))
        self.assertEqual(probe(libc,loader)[-1],"fresh_exec 1 0")
        with TemporaryDirectory() as tmp:
            modified = Path(tmp)/"libc"
            change_instruction(libc,0x930b6,b"\x00",b"\x01",modified)
            with self.assertRaisesRegex(ValueError,"different directly addressed writes"):
                flag_writers(modified)
