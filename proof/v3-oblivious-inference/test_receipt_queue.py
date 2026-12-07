import unittest

from receipt_queue import packet_copy


class ReceiptQueueTest(unittest.TestCase):
    def test_last_insertion_and_selected_copy(self):
        insert = "task-17 [02] test_insert: (skb_queue_tail) packet=0xabc length=1"
        send = "task-17 [02] sys_sendto(fd: 5, buff: 0xff, len: 1, flags: 0x4040, addr: 0, addr_len: 0)"
        enter = "task-11 [00] sys_recvmsg(fd: 4, msg: 0xaa, flags: 0x40000000)"
        socket = "task-11 [00] test_socket: (unix_dgram_recvmsg) ino=23 dev=9"
        copy = "task-11 [00] test_copy: (skb_copy_datagram_iter) packet=0xabc offset=0 len=1"
        earlier = insert.replace("task-17","task-18")
        other = earlier.replace("0xabc","0xdef")
        rows = ["tracing_mark_write: armed",earlier,send,insert,enter,socket,other,copy,"sys_recvmsg -> 0x1"]
        def check(lines):
            return packet_copy(lines,"test",17,11,4,[9,23])
        self.assertEqual(check(rows),dict(queue_insertions=3,matching_insertions=2,send_fd=5,copied=1,returned=1))
        for changed in (rows[:7]+[earlier]+rows[7:],rows[:3]+["sys_sendto -> 0x1"]+rows[3:],
                        rows[:5]+[socket.replace("ino=23","ino=22")]+rows[6:],
                        rows[:3]+["task-17 [02] sched_process_exit:"]+rows[3:],
                        rows[:-1]+["sys_recvmsg -> 0x0"]):
            with self.assertRaises(ValueError):
                check(changed)

    def test_replay_binds_both_thread_lifetimes_and_descriptors(self):
        from receipt_queue import check
        row = dict(receiver=[9,23],sender_thread=51,reader_thread=44,reader_process=43,
                   reader_fd=4,queue_insertions=3,matching_insertions=2,send_fd=5,copied=1,returned=1)
        reader = dict(pid=9,tid=11,fd=4,process_inode=43,thread_inode=44)
        endpoint = dict(receiver=[9,23],process_inode=50)
        enqueue = dict(receiver=[9,23],thread_inode=51,sendto=[5,1,0x4040,0,0])
        self.assertEqual(check(row,reader,endpoint,enqueue)["matching_insertions"],2)
        for change in (dict(reader_thread=45),dict(sender_thread=50),dict(reader_fd=5),
                       dict(send_fd=4),dict(receiver=[9,24]),dict(returned=True),
                       dict(matching_insertions=4)):
            with self.assertRaises(ValueError):
                check(dict(row,**change),reader,endpoint,enqueue)
