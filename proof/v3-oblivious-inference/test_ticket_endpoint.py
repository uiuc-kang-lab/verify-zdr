import os
import socket
import subprocess
import sys
import unittest

from notification_receiver import enrolled_inode
from ticket_endpoint import observe, check, check_writes, check_stream


class TicketEndpointTest(unittest.TestCase):
    def test_inherited_stream_and_replay(self):
        client, peer = socket.socketpair()
        program = "import sys;sys.stdin.buffer.read(1)"
        with client, peer, socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM) as notify:
            with subprocess.Popen([sys.executable,"-c",program],stdin=client) as child:
                try:
                    key = enrolled_inode(child.pid)
                    row = observe(child.pid,key,client,peer,notify)
                    self.assertEqual(check(row,child.pid,key)["inherited_stream_inode"],
                                     os.fstat(client.fileno()).st_ino)
                    for changed in (dict(row,child_stdin=row["endpoints"][1]),
                                    dict(row,types=[2,1,2]),dict(row,process_inode=key+1)):
                        with self.assertRaises(ValueError):
                            check(changed,child.pid,key)
                finally:
                    peer.sendall(b"x")

    def test_write_census_rejects_additional_or_redirected_writes(self):
        dispatch = dict(worker_tid=16,dispatcher_tid=17)
        tasks = {"12":[[3,1,1]],"16":[],"17":[]}
        check_writes(tasks,12,dispatch,3)
        for changed in (dict(tasks, **{"12":[[5,1,1]]}),dict(tasks, **{"16":[[3,1,1]]}),
                        dict(tasks, **{"12":[[3,1,False]]})):
            with self.assertRaises(ValueError):
                check_writes(changed,12,dispatch,3)

    def test_stream_checks_identity_order_and_strict_target(self):
        row = dict(bit=0, observed_ns=11, pid=10, inode=42, eof_ns=30)
        ticket = dict(local_receipt=0, sampled_ns=13, supplied_ns=15)
        checkpoint = dict(sender_pid=10, enrolled_inode=42, sender_inode=42,
                          deadline_ns=10, observed_ns=20)
        for target, early in [(10,False),(11,False),(12,True)]:
            result = check_stream(row,ticket,checkpoint,dict(target_ns=target))
            self.assertEqual(result["observed_before_dispatch_target"],early)
        for changed in (dict(row,pid=11),dict(row,inode=43),dict(row,bit=1),
                        dict(row,bit=False),dict(row,observed_ns=9),dict(row,observed_ns=14),
                        dict(row,eof_ns=19),{k:v for k,v in row.items() if k!="eof_ns"}):
            with self.assertRaises(ValueError):
                check_stream(changed,ticket,checkpoint,dict(target_ns=12))

    def test_stream_receipt_uses_kernel_process_identity(self):
        from addressed_reference import DispatchReceiptReference
        from notification_receiver import PASS_PIDFD
        from types import SimpleNamespace
        client, peer = socket.socketpair()
        with client, peer:
            peer.setsockopt(socket.SOL_SOCKET,socket.SO_PASSCRED,1)
            peer.setsockopt(socket.SOL_SOCKET,PASS_PIDFD,1)
            ref = SimpleNamespace(port=peer,client_pid=os.getpid(),
                                  enrolled_inode=enrolled_inode(os.getpid()))
            client.sendall(b"\0")
            self.assertEqual(DispatchReceiptReference.receive_ticket(ref), b"\0")
            self.assertEqual(ref.ticket_receipt["inode"],ref.enrolled_inode)
            ref.enrolled_inode += 1
            client.sendall(b"\1")
            with self.assertRaisesRegex(ValueError,"different process"):
                DispatchReceiptReference.receive_ticket(ref)
            client.sendall(b"\1\1")
            with self.assertRaises(ValueError):
                DispatchReceiptReference.receive_ticket(ref)

    def test_vfs_requires_resolved_file_inside_successful_write(self):
        from ticket_vfs import check as check_vfs
        endpoint = dict(child_stdin=[9,65537],process_inode=137,endpoints=[[9,65537],[9,65538]])
        writes = dict(ticket_fd=3)
        events = [["enter",3,1],["vfs_write",9,65537,1],["exit",1]]
        row = dict(process_inode=137,pinned_stdin=[9,65537],peer_inode=65538,events=events)
        self.assertEqual(check_vfs(row,endpoint,writes)["accepted_bytes"],1)
        for changed in (dict(row,process_inode=136),dict(row,peer_inode=65537),dict(row,pinned_stdin=[9,65538]),
                        dict(row,events=events[::-1]),dict(row,events=events+events),
                        dict(row,events=[events[0],["vfs_write",10,65537,1],events[2]]),
                        dict(row,events=[*events[:2],["exit",0]]),
                        dict(row,events=[*events[:2],["exit",True]])):
            with self.assertRaises(ValueError):
                check_vfs(changed,endpoint,writes)

    def test_dispatch_enqueue_requires_right_thread_socket_and_one_byte(self):
        from dispatch_enqueue import check as check_enqueue
        row = dict(process_inode=222,dispatcher_tid=13,thread_inode=224,sendto=[5,1,0x4040,0,0],
                   returned=1,queued_bytes=1,queue_member_offset=168,receiver=[9,23])
        context = (dict(pid=12,process_inode=222,receiver=[9,23]),
                   dict(dispatcher_tid=13,public_fd=5),dict(sender_pid=12,enrolled_inode=222,sender_inode=222),
                   dict(sole_candidate_tid=13))
        self.assertEqual(check_enqueue(row,*context)["receiver"],[9,23])
        for change in (dict(dispatcher_tid=12),dict(receiver=[9,21]),dict(queued_bytes=0),
                       dict(returned=True),dict(sendto=[5,1,0x4040,1,0]),dict(process_inode=23)):
            with self.assertRaises(ValueError):
                check_enqueue(dict(row,**change),*context)
