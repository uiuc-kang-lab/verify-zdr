import subprocess
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path
from unittest.mock import patch

import dispatcher_reads
from addressed_reference import DispatchReceiptReference


class ForwardedReaderTest(unittest.TestCase):
    def test_public_reader_before_decoder_start_and_delivery(self):
        # The stdout pipe exists before the private process. Its parent
        # writer prevents false EOF during that startup interval.
        for decision, expected in ((b"\x01", b"ok"), (b"\x00", b"")):
            with self.subTest(decision=decision), tempfile.TemporaryDirectory() as tmp:
                ref = DispatchReceiptReference(Path(tmp)/"notification", 1, None,
                    private_read_chunks=True, count_before_wait=True)
                entered = threading.Event()
                ioctl = dispatcher_reads.fcntl.ioctl
                def counted(*args):
                    value = ioctl(*args)
                    entered.set()
                    return value
                with patch.object(dispatcher_reads.fcntl, "ioctl", counted):
                    reader = threading.Thread(target=ref.collect_forwarded, args=(time.monotonic()+5,))
                    reader.start()
                    try:
                        self.assertTrue(entered.wait(2))
                        self.assertTrue(reader.is_alive())
                        script = ("import sys; data=sys.stdin.buffer.read(); "
                                  "sys.stdout.buffer.write(b'ok' if len(data)==16 else b'')")
                        ref.decoder_child = subprocess.Popen([sys.executable,"-c",script],
                            stdin=subprocess.PIPE,stdout=ref.forward_writer,stderr=subprocess.PIPE)
                        ref.forward_writer.close()
                        ref.public_received.publish(decision, time.monotonic_ns())
                        if decision == b"\x01":
                            ref.ready_record = bytes(16)
                            ref.tx.send(ref.ready_record)
                            ref.events["private_send_return_ns"] = time.monotonic_ns()
                        ref.announced.set()
                        ref.consume()
                        reader.join(2)
                        self.assertFalse(reader.is_alive())
                        self.assertEqual(ref.private_answer, expected)
                        rows = ref.read_report["private_output_reads"]
                        self.assertEqual(rows[0]["queued_before_wait"],0)
                        self.assertLess(rows[0]["count_start_ns"],ref.message[1])
                        self.assertEqual(b"".join(bytes.fromhex(r["data"]) for r in rows), expected)
                    finally:
                        ref.__exit__(None,None,None)
                        reader.join(5)
