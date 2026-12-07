"""Exercise both directions of the enrolled cover control stream."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import socket
import subprocess
import sys
from threading import Event
import unittest
from unittest.mock import patch

from trusted_mailbox_epoch import ReceiptSlot, collect, preload_client_input


class OwnerTicketTest(unittest.TestCase):
    def test_owner_reads_client_direction(self):
        for ticket in (0,1,None):
            for staged in (False,True):
                with self.subTest(ticket=ticket,staged=staged):
                    self.exercise(ticket,staged)

    def exercise(self,ticket,staged):
        with ExitStack() as stack:
            owner, client = [stack.enter_context(s) for s in socket.socketpair(socket.AF_UNIX,socket.SOCK_STREAM)]
            mailbox, worker = [stack.enter_context(s) for s in socket.socketpair(socket.AF_UNIX,socket.SOCK_DGRAM)]
            client.settimeout(5)
            child = stack.enter_context(subprocess.Popen(["sleep","10"]))
            slot = ReceiptSlot(10)
            if staged:
                slot.register(b"V3A1"+bytes(12),9)
            events = {}
            # Encoding and record production are outside the transport check.
            def encoder(handles,*args):
                return handles.enter_context(subprocess.Popen(
                    [sys.executable,"-c","import os; os.write(1,b'V3Q1'+bytes(1048))"],
                    stdout=subprocess.PIPE))
            stack.enter_context(patch("trusted_mailbox_epoch.start_encoder",encoder))
            preload_client_input(owner,b"\x00\x01PA")
            self.assertEqual(client.recv(65,socket.MSG_WAITALL),b"\x04\x00\x01PA"+bytes(60))
            eof = Event()
            class ObservedOwner:
                fileno = owner.fileno
                sendall = owner.sendall

                def recv(self,n):
                    data = owner.recv(n)
                    if not data:
                        eof.set()
                    return data

            with ThreadPoolExecutor(max_workers=1) as pool:
                task = pool.submit(collect,child,ObservedOwner(),mailbox,None,None,None,slot,events,prepared_mailbox=True)
                try:
                    client.sendall(b"P")
                    self.assertEqual(client.recv(1),b"\x01")
                    if ticket is None:
                        client.shutdown(socket.SHUT_WR)
                        self.assertTrue(eof.wait(5))
                    else:
                        # The two bytes may already be queued together when recv(1) runs.
                        client.sendall(b"A"+bytes([ticket]))
                        self.assertEqual(client.recv(1),bytes([bool(ticket and staged)]))
                finally:
                    child.kill()
                task.result(timeout=5)
            if ticket is None:
                self.assertNotIn("ticket",events)
            else:
                self.assertEqual(events["ticket"],ticket)
                self.assertEqual(events["bit"],int(ticket and staged))
