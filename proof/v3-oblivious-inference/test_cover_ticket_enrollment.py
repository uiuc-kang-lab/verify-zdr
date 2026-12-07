import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from addressed_reference import DispatchReceiptReference, LocalReceiptReference
import checkpoint_observer
import ticket_endpoint


class CoverTicketEnrollmentTests(unittest.TestCase):
    def setUp(self):
        root=tempfile.TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.root=Path(root.name)
        reader=DispatchReceiptReference(self.root/"ready",1,None,start_ns=0,direct_joined_handoff=True)
        self.addCleanup(reader.__exit__,None,None,None)
        self.reader=reader
        if os.uname().machine == "aarch64":
            from check_arm64_direct_checkpoint import arm_process_inode
            inode=arm_process_inode
        else:
            inode=checkpoint_observer.enrolled_inode
        probe=patch.object(checkpoint_observer,"enrolled_inode",wraps=inode)
        self.probe=probe.start()
        self.addCleanup(probe.stop)

    def child(self, stdin, program="import os; os.read(0,1)"):
        proc=subprocess.Popen([sys.executable,"-c",program,str(self.reader.path)],stdin=stdin)
        def finish():
            if proc.poll() is None:
                proc.kill()
            proc.wait(5)
        self.addCleanup(finish)
        return proc

    def test_matching_stdin_authorizes_actual_ticket_and_positive_notification(self):
        reader=self.reader
        child=self.child(reader.client_end,"""
import os, socket, sys
assert os.read(0,1) == b"s"
os.write(0,bytes([1]))
bit=os.read(0,1)
with socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM) as public:
    public.sendto(bit,sys.argv[1])
""")
        reader.public_received=checkpoint_observer.ReceiptPublication(checkpoint_observer.PUBLICATION_DELAY_NS)
        reader.use_sender_exit_read_set()
        reader.record=b"V3A1"+bytes(12)
        reader.mark_prepared(reader.deadline-1)
        reader.thread.start()
        reader.enroll_client(child.pid)
        self.assertEqual([c.args for c in self.probe.call_args_list].count((child.pid,)),1)
        row=json.loads((self.root/"ticket-endpoint.json").read_bytes())
        self.assertEqual(ticket_endpoint.check(row,child.pid,reader.enrolled_inode)["inherited_stream_inode"],
                         os.fstat(reader.client_end.fileno()).st_ino)
        worker=reader.supply(child,self.root,watch_pending=False)
        reader.port.sendall(b"s")
        self.assertEqual(child.wait(5),0)
        worker.join(5)
        reader.thread.join(5)
        self.assertFalse(worker.is_alive() or reader.thread.is_alive())
        self.assertEqual(reader.take_record(),reader.record)
        self.assertEqual(checkpoint_observer.CheckpointObserver.result(reader,1)["sender_inode"],reader.enrolled_inode)

    def test_zero_ticket_with_prepared_record_cannot_publish_positive_notification(self):
        reader = self.reader
        child = self.child(reader.client_end, """
import os, socket, sys
assert os.read(0, 1) == b"s"
os.write(0, bytes([0]))
assert os.read(0, 1) == bytes([0])
with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as public:
    public.sendto(bytes([1]), sys.argv[1])
""")
        reader.record = b"V3A1" + bytes(12)
        reader.mark_prepared(reader.deadline - 1)
        reader.thread.start()
        reader.enroll_client(child.pid)
        worker = reader.supply(child, self.root, watch_pending=False)
        reader.port.sendall(b"s")
        self.assertEqual(child.wait(5), 0)
        worker.join(5)
        reader.thread.join(5)
        self.assertFalse(worker.is_alive() or reader.thread.is_alive())
        self.assertIs(reader.ready_record, reader.record)
        self.assertTrue(reader.invalid_packet)
        self.assertIsNone(reader.message)
        self.assertIsNone(reader.take_record())
        self.assertNotIn("slot_published_ns", reader.events)

    def test_cutoff_ticket_uses_strict_preparation_deadline(self):
        for ticket in (0, 1):
            for offset in (None, -1, 0, 1):
                with self.subTest(ticket=ticket, offset=offset):
                    path = self.root / f"receipt-{ticket}-{offset}"
                    reader = LocalReceiptReference(path, 1, None, start_ns=0)
                    self.addCleanup(reader.__exit__, None, None, None)
                    reader.record = b"V3A1" + bytes(12)
                    if offset is not None:
                        reader.mark_prepared(reader.deadline + offset)
                    with reader.client_end.dup() as peer:
                        peer.settimeout(5)
                        peer.sendall(bytes([ticket]))
                        worker = reader.supply(SimpleNamespace(pid=os.getpid()), self.root, watch_pending=False)
                        expected = int(ticket == 1 and offset == -1)
                        self.assertEqual(peer.recv(1), bytes([expected]))
                        worker.join(5)
                        self.assertFalse(worker.is_alive())
                        self.assertIs(reader.ready_record, reader.record)
                        self.assertEqual(reader.bit(), expected)
                        self.assertIsNone(reader.joined_slot)

    def test_wrong_socket_stdin_cannot_enroll_or_start_exchange_then_correct_child_can(self):
        reader=self.reader
        wrong_socket, peer = socket.socketpair()
        with wrong_socket, peer:
            wrong=self.child(wrong_socket)
            with self.assertRaisesRegex(ValueError,"child stdin differs"):
                reader.enroll_client(wrong.pid)
            with self.assertRaises(ValueError):
                reader.supply(wrong,self.root,watch_pending=False)
        self.assertIsNone(reader.client_pid)
        self.assertIsNone(reader.enrolled_inode)
        self.assertIsNone(reader.child)
        self.assertFalse((self.root/"ticket-endpoint.json").exists())
        good=self.child(reader.client_end)
        reader.enroll_client(good.pid)
        self.assertEqual(reader.client_pid,good.pid)
        with self.assertRaises(ValueError):
            reader.enroll_client(wrong.pid)
        self.assertEqual(reader.client_pid,good.pid)

    def test_evidence_write_failure_does_not_commit_or_allow_supply(self):
        reader=self.reader
        child=self.child(reader.client_end)
        original=Path.write_text
        def failed_write(path,data,*args,**kwargs):
            if path.name=="ticket-endpoint.json":
                self.assertIsNone(reader.client_pid)
                self.assertIsNone(reader.enrolled_inode)
                raise OSError("injected ticket evidence write failure")
            return original(path,data,*args,**kwargs)
        with patch.object(Path,"write_text",failed_write), self.assertRaises(OSError):
            reader.enroll_client(child.pid)
        with self.assertRaises(ValueError):
            reader.supply(child,self.root,watch_pending=False)
        self.assertIsNone(reader.client_pid)
        self.assertIsNone(reader.enrolled_inode)
        reader.enroll_client(child.pid)
        self.assertEqual(reader.client_pid,child.pid)
        self.assertIsNotNone(reader.enrolled_inode)


if __name__=="__main__":
    unittest.main()
