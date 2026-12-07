import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch

import checkpoint_observer as observer


class DispatchEpochAuthorityTests(unittest.TestCase):
    def setUp(self):
        directory=tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root=Path(directory.name)
        if os.uname().machine == "aarch64":
            from check_arm64_direct_checkpoint import arm_process_inode
            probe=patch.object(observer, "enrolled_inode", arm_process_inode)
            probe.start()
            self.addCleanup(probe.stop)

    def child(self, code, *args):
        process=subprocess.Popen([sys.executable,"-c",code,*args], stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        def finish():
            if process.poll() is None:
                process.kill()
            process.__exit__(None,None,None)
        self.addCleanup(finish)
        return process

    def test_failed_enrollment_keeps_authority_empty_and_retries_only_joined(self):
        endpoint=observer.DispatcherObserver(self.root/"ready",1,start_ns=0)
        self.addCleanup(endpoint.__exit__,None,None,None)
        child=self.child("import sys; sys.stdin.buffer.read()")
        with patch.object(endpoint,"record_reader",side_effect=OSError("cannot record enrollment")), self.assertRaises(OSError):
            endpoint.enroll_joined_child(child)
        self.assertIsNone(endpoint.client_pid)
        self.assertIsNone(endpoint.enrolled_inode)
        self.assertIsNone(endpoint.joined_child)
        with self.assertRaises(ValueError):
            endpoint.enroll_client(os.getpid())
        endpoint.enroll_joined_child(child)
        for rebind in (lambda: endpoint.enroll_client(os.getpid()),lambda: endpoint.enroll_joined_child(child)):
            with self.assertRaises(ValueError):
                rebind()
        self.assertIs(endpoint.joined_child,child)
        self.assertEqual(endpoint.client_pid,child.pid)

    def test_only_one_concurrent_enrollment_commits(self):
        endpoint=observer.DispatcherObserver(self.root/"ready",1,start_ns=0)
        self.addCleanup(endpoint.__exit__,None,None,None)
        clients=[self.child("import sys; sys.stdin.buffer.read()") for _ in range(2)]
        gate=threading.Barrier(3)
        enrolled=[]
        rejected=[]
        def attempt(child):
            gate.wait(3)
            try:
                endpoint.enroll_joined_child(child)
            except ValueError:
                rejected.append(child)
            else:
                enrolled.append(child)
        threads=[threading.Thread(target=attempt,args=(child,)) for child in clients]
        for thread in threads:
            thread.start()
        gate.wait(3)
        for thread in threads:
            thread.join(3)
        self.assertCountEqual(enrolled+rejected,clients)
        self.assertEqual(enrolled,[endpoint.joined_child])
        self.assertEqual(endpoint.client_pid,enrolled[0].pid)

    def test_live_receipt_and_join_finish_before_endpoint_name_reuse(self):
        path=self.root/"ready"
        endpoint=observer.DispatcherObserver(path,1,start_ns=0)
        endpoint.public_received=observer.ReceiptPublication(observer.PUBLICATION_DELAY_NS)
        endpoint.use_sender_exit_read_set()
        child=self.child("""
import socket, sys
sys.stdin.buffer.read(1)
with socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM) as sender:
    sender.sendto(bytes([1]),sys.argv[1])
sys.stdin.buffer.read(1)
""",str(path))
        endpoint.__enter__()
        try:
            endpoint.enroll_joined_child(child)
            child.stdin.write(b"a")
            child.stdin.flush()
            self.assertTrue(endpoint.public_received.wait(3))
            stopped=threading.Event()
            def close():
                endpoint.__exit__(None,None,None)
                stopped.set()
            closer=threading.Thread(target=close)
            closer.start()
            try:
                self.assertFalse(stopped.wait(.05))
            finally:
                child.communicate(b"b",timeout=5)
                closer.join(5)
            self.assertTrue(stopped.is_set())
            self.assertFalse(endpoint.thread.is_alive())
            self.assertIsNone(endpoint.joined_child)
            self.assertEqual(endpoint.sender_pid,child.pid)
            self.assertEqual(endpoint.sender_inode,endpoint.enrolled_inode)
            with socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM) as next_epoch:
                next_epoch.bind(str(path))
                endpoint.__exit__(None,None,None)
                self.assertTrue(path.exists())
                with self.assertRaises(ValueError):
                    endpoint.enroll_joined_child(child)
                with self.assertRaises(ValueError):
                    endpoint.__enter__()
        finally:
            if child.poll() is None:
                child.kill()
            endpoint.__exit__(None,None,None)
        fresh=observer.DispatcherObserver(self.root/"different",1,start_ns=0)
        try:
            with self.assertRaisesRegex(ValueError,"already reaped"):
                fresh.enroll_joined_child(child)
        finally:
            fresh.__exit__(None,None,None)

    def test_retirement_waits_for_inflight_grant_before_releasing_borrow(self):
        rd,wr=os.pipe2(os.O_NONBLOCK)
        entered,resume,done=threading.Event(),threading.Event(),threading.Event()
        original=observer.grant_worker
        def grant(fd,events):
            entered.set()
            if not resume.wait(3):
                raise TimeoutError("controlled grant did not resume")
            original(fd,events)
        wake=observer.RequestWake(grant_fd=wr)
        try:
            wake.__enter__()
            with patch.object(observer,"grant_worker",side_effect=grant):
                publisher=threading.Thread(target=wake.request_forwarded)
                publisher.start()
                try:
                    self.assertTrue(entered.wait(2))
                    def retire():
                        wake.__exit__(None,None,None)
                        done.set()
                    closer=threading.Thread(target=retire)
                    closer.start()
                    self.assertFalse(done.wait(.05))
                    with self.assertRaises(BlockingIOError):
                        os.read(rd,1)
                finally:
                    resume.set()
                    publisher.join(3)
            closer.join(3)
            self.assertTrue(done.is_set())
            self.assertEqual(os.read(rd,2),bytes([1]))
            with self.assertRaises(ValueError):
                wake.request_forwarded()
            self.assertIsNone(wake.grant_fd)
        finally:
            resume.set()
            wake.__exit__(None,None,None)
            os.close(rd)
            os.close(wr)

    def test_abandoned_request_cannot_grant_on_reused_borrowed_number(self):
        rd,wr=os.pipe2(os.O_NONBLOCK)
        next_rd,next_wr=os.pipe2(os.O_NONBLOCK)
        try:
            with observer.RequestWake(grant_fd=wr) as wake:
                pass
            self.assertIsNone(wake.grant_fd)
            os.dup2(next_wr,wr)
            with self.assertRaises(ValueError):
                wake.request_forwarded()
            with self.assertRaises(ValueError):
                wake.__enter__()
            wake.__exit__(None,None,None)
            with self.assertRaises(BlockingIOError):
                os.read(next_rd,1)
            os.write(wr,b"x")
            self.assertEqual(os.read(next_rd,1),b"x")
        finally:
            for fd in (rd,wr,next_rd,next_wr):
                os.close(fd)


if __name__ == "__main__":
    unittest.main()
