"""Exercise cleanup while the addressed epoch still owns live workers."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch
from types import SimpleNamespace

from addressed_reference import DispatchReceiptReference, GATED_EXIT, check_early_decoder


class DirectEpochTeardownTest(unittest.TestCase):
    def test_failed_wake_still_quiesces_producer_and_closes_decoder_after_consumer(self):
        with tempfile.TemporaryDirectory() as scratch:
            path = Path(scratch)/"ready"
            observer = DispatchReceiptReference(path,1,None,start_ns=0,direct_joined_handoff=True,
                                                private_read_chunks=True)
            observer.socket.settimeout(.08)
            producer_release = threading.Event()
            consumer_active = threading.Event()
            consumer_release = threading.Event()
            decoder = subprocess.Popen([sys.executable,"-c","import sys; sys.stdin.buffer.read()"],
                                       stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            observer.decoder_child=decoder
            code_fd = os.memfd_create("private-prepare-code")
            def prepare():
                try:
                    producer_release.wait()
                    observer.record=b"V3A1"+bytes(12)
                finally:
                    os.close(code_fd)
            def consume():
                consumer_active.set()
                consumer_release.wait()
                decoder.communicate(timeout=5)
            observer.producer=threading.Thread(target=prepare)
            observer.consumer=threading.Thread(target=consume)
            observer.producer.start()
            observer.consumer.start()
            observer.thread.start()
            self.assertTrue(consumer_active.wait(2))
            closing = threading.Event()
            failures=[]
            def failed_wake(*args):
                closing.set()
                raise RuntimeError("injected request cleanup error")
            def close():
                try:
                    observer.__exit__(None,None,None)
                except RuntimeError as exc:
                    failures.append(str(exc))
            try:
                with patch.object(observer.request_wake,"__exit__",side_effect=failed_wake):
                    closer=threading.Thread(target=close)
                    closer.start()
                    self.assertTrue(closing.wait(2))
                    self.assertTrue(closer.is_alive())
                    self.assertIsNone(decoder.poll())
                    self.assertFalse(decoder.stdin.closed)
                    self.assertFalse(observer.forward_reader.closed)
                    self.assertIsNotNone(os.fstat(code_fd))
                    producer_release.set()
                    consumer_release.set()
                    closer.join(5)
                self.assertFalse(closer.is_alive())
                self.assertEqual(failures,["injected request cleanup error"])
                self.assertFalse(any(t.is_alive() for t in (observer.producer,observer.consumer,observer.thread)))
                self.assertTrue(observer.forward_reader.closed)
                self.assertTrue(decoder.stdin.closed)
                self.assertEqual(decoder.returncode,0)
                self.assertIsNone(observer.record)
                with self.assertRaises(OSError):
                    os.fstat(code_fd)
                self.assertFalse(path.exists())
                # Repeated cleanup of the old owner cannot unlink a fresh epoch.
                new = DispatchReceiptReference(path,1,None,start_ns=0,direct_joined_handoff=True)
                try:
                    observer.__exit__(None,None,None)
                    self.assertTrue(path.exists())
                    with self.assertRaises(ValueError):
                        observer.__enter__()
                finally:
                    new.__exit__(None,None,None)
            finally:
                producer_release.set()
                consumer_release.set()
                if decoder.poll() is None:
                    decoder.kill()
                    decoder.wait()
                observer.__exit__(None,None,None)

    def test_prelaunched_decoder_reaped_without_request_or_client(self):
        with tempfile.TemporaryDirectory() as scratch:
            observer=DispatchReceiptReference(Path(scratch)/"ready",1,None,direct_joined_handoff=True,
                                              private_read_chunks=True)
            observer.socket.settimeout(.05)
            observer.addressed_exit_helper = Path(scratch)/"v3-addressed-gate"
            observer.addressed_exit_pin = GATED_EXIT
            observer.addressed_exit_fd = 7
            def waiting(path, output, sealed_fd):
                self.assertEqual(sealed_fd, 7)
                return subprocess.Popen([sys.executable,"-c","import sys; sys.stdin.buffer.read()"],
                                        stdin=subprocess.PIPE,stdout=output,stderr=subprocess.PIPE)
            with patch("addressed_reference.open_exit_helper",side_effect=waiting) as launch:
                with observer:
                    self.assertTrue(observer.prelaunched_sidecar)
                    self.assertIsNone(observer.decoder_child.poll())
                    self.assertFalse(observer.producer.is_alive())
                    self.assertFalse(observer.consumer.is_alive())
                launch.assert_called_once()
            self.assertIsNotNone(observer.decoder_child.returncode)
            self.assertTrue(observer.forward_reader.closed)
            self.assertTrue(observer.decoder_child.stdin.closed)

    def test_prelaunch_requires_decoder_birth_before_workers_and_client(self):
        decoder = "vfork() = 12"
        client = "clone(child_stack=0x123, flags=CLONE_VM|CLONE_VFORK|SIGCHLD) = 16"
        worker = "clone(child_stack=0x123, flags=CLONE_VM|CLONE_THREAD) = 14"
        check_early_decoder([decoder,worker,client],12,16)
        for rows in ([client,decoder],[worker,decoder,client],[decoder,client,decoder],[client],
                     [worker.replace("14","12"),client]):
            with self.assertRaises(ValueError):
                check_early_decoder(rows,12,16)

    def test_duplicate_entry_preserves_live_owner(self):
        with tempfile.TemporaryDirectory() as scratch:
            path=Path(scratch)/"ready"
            observer=DispatchReceiptReference(path,1,None,start_ns=0,direct_joined_handoff=True)
            observer.socket.settimeout(.05)
            with observer:
                with self.assertRaises(ValueError):
                    observer.__enter__()
                self.assertTrue(path.exists())
                self.assertFalse(observer.closing)
                self.assertTrue(observer.request_wake.thread.is_alive())
            self.assertFalse(path.exists())
            self.assertFalse(observer.thread.is_alive())

    def test_retired_grant_cannot_write_a_reused_descriptor(self):
        with tempfile.TemporaryDirectory() as scratch:
            observer=DispatchReceiptReference(Path(scratch)/"ready",1,None,start_ns=0,direct_joined_handoff=True)
            grant_read,grant_write=os.pipe()
            next_read,next_write=os.pipe2(os.O_NONBLOCK)
            try:
                observer.grant_fd=observer.request_wake.grant_fd=grant_write
                observer.__exit__(None,None,None)
                self.assertIsNone(observer.request_wake.grant_fd)
                os.dup2(next_write,grant_write)
                with self.assertRaises(ValueError):
                    observer.request_forwarded()
                observer.__exit__(None,None,None)
                with self.assertRaises(BlockingIOError):
                    os.read(next_read,1)
                os.write(grant_write,b"n")
                self.assertEqual(os.read(next_read,1),b"n")
            finally:
                for fd in (grant_read,grant_write,next_read,next_write):
                    os.close(fd)

    def test_cancelled_slot_is_withheld_and_ticket_worker_joins(self):
        with tempfile.TemporaryDirectory() as scratch:
            root=Path(scratch)
            observer=DispatchReceiptReference(root/"ready",1,None,start_ns=0,direct_joined_handoff=True)
            observer.ready_record=observer.joined_slot=b"V3A1"+bytes(12)
            observer.events["slot_published_ns"]=1
            observer.public_received.publish(b"\x01",1)
            observer.consumer.start()
            # Stand in for the already-forked client on the real ticket stream.
            with observer.client_end.dup() as client:
                observer.client_pid=os.getpid()
                ticket=observer.supply(SimpleNamespace(pid=os.getpid()),root,watch_pending=False)
                self.assertIs(ticket,observer.ticket_worker)
                closer=threading.Thread(target=observer.__exit__,args=(None,None,None))
                closer.start()
                try:
                    client.settimeout(2)
                    self.assertEqual(client.recv(1),b"")
                finally:
                    closer.join(5)
            self.assertFalse(closer.is_alive())
            self.assertFalse(ticket.is_alive())
            self.assertIsNone(observer.authorized)
            self.assertFalse((root/"local-ticket.json").exists())
            self.assertIsNone(observer.joined_slot)
            self.assertIsNone(observer.ready_record)
            self.assertNotIn("slot_taken_ns",observer.events)
            self.assertNotIn("decoded_ns",observer.events)
            with self.assertRaises(ValueError):
                observer.supply(None,root)


if __name__ == "__main__":
    unittest.main()
