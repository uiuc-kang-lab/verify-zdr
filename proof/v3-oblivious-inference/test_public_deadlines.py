"""Keep the public timer ordering bound to the raw setup and release calls."""
from pathlib import Path
import select
import tempfile
import unittest

from check_public_deadlines import check, check_details, check_receipt_timer, recipient_polls


class PublicDeadlineTraceTest(unittest.TestCase):
    def test_enrolled_poll_results_and_interrupted_waits(self):
        poll = "poll([{fd=7, events=POLLIN}], 1, 30) = "
        ready = poll + "1 ([{fd=7, revents=POLLIN}])"
        hup = ready.replace("revents=POLLIN", "revents=POLLHUP")
        restart = poll + "? ERESTART_RESTARTBLOCK (Interrupted by signal)"
        interrupted = poll + "-1 EINTR (Interrupted system call)"
        data = "read(0x7, 0xabc, 0x1) = 0x1"
        eof = "read(0x7, 0xabc, 0x3) = 0"
        masks = [select.POLLIN,select.POLLHUP]
        self.assertEqual(recipient_polls([restart,data,hup,eof],7,masks),[None,select.POLLHUP])
        self.assertEqual(recipient_polls([interrupted,ready,data,hup,eof],7,masks),masks)
        for rows in ([data,hup,eof],[ready,data,ready,eof],[ready,ready,data,hup,eof],
                     [interrupted,data,hup,eof],[ready,data,hup.replace("fd=7","fd=8"),eof],
                     [ready,data,hup,eof,hup]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                recipient_polls(rows,7,masks)

    def test_single_guard_poll_restarts_require_the_original_fd_and_success(self):
        from check_public_deadlines import single_guard_restart
        restart="? ERESTART_RESTARTBLOCK (Interrupted by signal)"
        call=f"poll([{{fd=16, events=POLLIN}}], 1, -1) = {restart}"
        resumed="restart_syscall(<... resuming interrupted poll ...>) = "
        rows=[call,resumed+restart,resumed+"1","close(15) = 0"]
        self.assertEqual(single_guard_restart(rows,16),(0,2))
        for bad in (rows[1:],rows[:2],rows[:2]+[resumed+"0"],[call,call,resumed+"1"],
                    [call.replace("fd=16","fd=17"),*rows[1:]],[call,resumed+"-1 EINTR",resumed+"1"]):
            with self.subTest(rows=bad), self.assertRaises(ValueError):
                single_guard_restart(bad,16)

    def test_setup_wait_and_close_order(self):
        stage = dict(publication_timer_fd=6, retirement_timer_fd=7, retirement_guard_fd=8,
                     closed_source_fd=9, closed_source_tid=21, retirement_tid=22, target_ns=100)
        guard = dict(target_ns=200)
        def setup(fd, tid, ns):
            return (f"timerfd_create(CLOCK_MONOTONIC, TFD_CLOEXEC) = {fd}\n"
                    f"timerfd_settime({fd}, TFD_TIMER_ABSTIME, {{it_interval={{tv_sec=0, tv_nsec=0}}, "
                    f"it_value={{tv_sec=0, tv_nsec={ns}}}}}, NULL) = 0\n"
                    f"clone(flags=CLONE_FILES|CLONE_THREAD) = {tid}\n")
        def poll(fd):
            return f"poll([{{fd={fd}, events=POLLIN}}], 1, -1) = 1 ([{{fd={fd}, revents=POLLIN}}])\n"
        traces = {20: setup(7,22,200)+setup(6,21,100)+"close(6) = 0\nclose(7) = 0\n",
                  21: "read(0x9, 0x4000, 0x401) = 0\nread(0x9, 0x7000, 0x1) = 0\n"+poll(6)+"write(0xa, 0x4000, 0) = 0\n",
                  22: poll(7)+"close(8) = 0\n"}
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)
            def save(tid, text):
                (path/f"checkpoint.timer.{tid}").write_text(text)
            for tid, text in traces.items():
                save(tid,text)
            self.assertFalse(check(path,20,stage,guard))
            pipe = "pipe2([11, 10], O_CLOEXEC) = 0\n"
            duplicate = "fcntl(10, F_DUPFD_CLOEXEC, 0) = 8\n"
            traces[20] = pipe + duplicate + traces[20]
            save(20,traces[20])
            self.assertTrue(check(path,20,stage,guard))
            birth = "vfork() = 19\n"
            save(20,birth+traces[20])
            self.assertTrue(check_details(path,20,stage,guard,prelaunched_decoder_pid=19)["duplicated_pipe_guard"])
            sender = "clone(child_stack=0x9000, flags=CLONE_VM|CLONE_VFORK|SIGCHLD) = 17\n"
            for valid in (sender, "vfork() = 17\n"):
                save(20, birth + valid + traces[20])
                self.assertTrue(check_details(path,20,stage,guard,
                    prelaunched_decoder_pid=19,prelaunched_sender_pid=17)["public_pipe_after_sender_fork"])
            for changed in (birth + traces[20] + sender, birth + sender + traces[20] + "clone(flags=CLONE_FILES) = 17\n",
                            birth + sender.replace("CLONE_VM|", "CLONE_VM|CLONE_FILES|") + traces[20]):
                save(20, changed)
                with self.assertRaisesRegex(ValueError, "sender must fork before"):
                    check_details(path,20,stage,guard,prelaunched_decoder_pid=19,prelaunched_sender_pid=17)
            for changed in (pipe+birth+traces[20][len(pipe):], traces[20], birth+birth+traces[20],
                            "clone(flags=CLONE_FILES) = 19\n"+traces[20]):
                save(20,changed)
                with self.assertRaisesRegex(ValueError, "fork before"):
                    check_details(path,20,stage,guard,prelaunched_decoder_pid=19)
            read = "read(0xb, 0x8000, 0x1) = 0\n"
            close = "close(11) = 0\n"
            parent = traces[20]
            save(20,parent+read+close)
            self.assertTrue(check(path,20,stage,guard,[]))
            for changed in (read.replace("0xb","0xa"), read.replace("0x1)", "0x3)"),
                            read.replace("= 0", "= 0x1"), read+read, close+read):
                save(20,parent+changed+close)
                with self.assertRaises(ValueError):
                    check(path,20,stage,guard,[])
            data = "read(0xb, 0x8100, 0x1) = 0x1\nread(0xb, 0x8200, 0x3) = 0x2\n"
            save(20,parent+data+read.replace("0x1)", "0x400)")+close)
            self.assertTrue(check(path,20,stage,guard,[1,3]))
            with self.assertRaises(ValueError):
                check(path,20,stage,guard,[1,2])
            save(20,parent)
            for tid, old, new in (
                (20,"[11, 10]","[10, 11]"), (20,"fcntl(10,","fcntl(11,"),
                (20,duplicate,duplicate+"close(8) = 0\n"),
                (20,pipe,pipe+"close(10) = 0\n"),
                (20,"tv_nsec=100","tv_nsec=101"), (20,"tv_nsec=200","tv_nsec=199"),
                (20,"TFD_TIMER_ABSTIME","0"), (20,"CLONE_FILES","0"),
                (20,"close(6) = 0",""), (20,"clone(flags=CLONE_FILES|CLONE_THREAD) = 21",
                    "timerfd_settime(6, 0, {}, NULL) = 0\nclone(flags=CLONE_FILES|CLONE_THREAD) = 21"),
                (21,poll(6),poll(7)), (21,"read(0x9","write(0x9"), (22,"close(8)", "close(6)"),
            ):
                with self.subTest(tid=tid, old=old, new=new):
                    save(tid,traces[tid].replace(old,new))
                    with self.assertRaises(ValueError):
                        check(path,20,stage,guard)
                    save(tid,traces[tid])

    def test_receipt_visibility_arm_and_single_wait(self):
        stage = dict(receipt_timer_fd=14, receipt_cancel_fd=11, publication_timer_fd=6,
                     retirement_timer_fd=7, closed_source_fd=9, closed_source_tid=21,
                     receipt_observed_ns=81, receipt_wait_deadline_ns=200)
        reader = dict(pid=20, tid=24, fd=4)
        def arm(ns):
            return (f"timerfd_settime(14, TFD_TIMER_ABSTIME, {{it_interval={{tv_sec=0, tv_nsec=0}}, "
                    f"it_value={{tv_sec=0, tv_nsec={ns}}}}}, NULL) = 0\n")
        setup = "timerfd_create(CLOCK_MONOTONIC, TFD_CLOEXEC) = 14\n"+arm(200)
        start = "clone(flags=CLONE_FILES|CLONE_THREAD) = 21\nclose(14) = 0\n"
        public = "poll([{fd=6, events=POLLIN}], 1, -1) = 1 ([{fd=6, revents=POLLIN}])\n"
        poll = "poll([{fd=14, events=POLLIN}, {fd=11, events=POLLIN}], 2, -1) = 1 ([{fd=14, revents=POLLIN}])\n"
        write = "write(0x8, 0x1200, 0) = 0\n"
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)
            receive = "recvmsg(4, {}, MSG_CMSG_CLOEXEC) = 1\n"
            gate = "clock_nanosleep(CLOCK_MONOTONIC, TIMER_ABSTIME, {tv_sec=0, tv_nsec=100}, NULL) = 0\n"
            def verify(parent, install, thread):
                for tid,rows in ((20,parent),(24,receive+install+gate),(21,thread)):
                    (path/f"checkpoint.timer.{tid}").write_text(rows)
                check_receipt_timer(path,reader,stage,19)
            verify(setup+start,arm(100),public+poll+write)
            verify(setup+arm(100)+start,"",public+poll+write)
            for parent,install,thread in (
                    (setup+start,"",public+poll+write), (setup+start,arm(99),public+poll+write),
                    (setup+start,gate+arm(100),public+poll+write),
                    (setup+arm(100)+start,arm(100),public+poll+write),
                    (setup+start,arm(100),public+poll+poll+write),
                    (setup+start,arm(100),poll+public+write), (setup+start,arm(100),public+write+poll),
                    (setup+start,arm(100),public+poll.replace("fd=11","fd=12")+write)):
                with self.subTest(parent=parent,install=install,thread=thread), self.assertRaises(ValueError):
                    verify(parent,install,thread)
