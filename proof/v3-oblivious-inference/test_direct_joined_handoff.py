import ast
from contextlib import nullcontext
import os
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch

from addressed_reference import AddressedReference, DispatchReceiptReference, LocalReceiptReference
from development_profiles import DISPATCH_COVER, DISPATCH_REAL
import dispatcher_trace
with patch.object(sys, "path", sys.path.copy()):
    import session

HERE = Path(__file__).resolve().parent


class DirectJoinedCaptureTests(unittest.TestCase):
    def test_launch_generates_both_trace_selectors_and_observer_flags(self):
        with tempfile.TemporaryDirectory() as scratch:
            bundle = Path(scratch)
            client = bundle / "client"
            (bundle / "session").mkdir()
            for digest in (DISPATCH_REAL, DISPATCH_COVER):
                profile = next(item for item in session.PROFILES if item.client == digest)
                hashes = {client: digest, bundle/"service.eif":profile.image,
                          bundle/"client-policy.json":profile.policy}
                def inspect(command, **kwargs):
                    source = Path(command[2]).read_text()
                    strings = [node.value for node in ast.walk(ast.parse(source))
                               if isinstance(node, ast.Constant) and isinstance(node.value, str)]
                    trace, = (s[6:].split(",") for s in strings if s.startswith("trace=") and "timerfd_create" in s)
                    raw, = (s[4:].split(",") for s in strings if s.startswith("raw=") and "sendmmsg" in s)
                    outputs = {"write","writev","sendto","sendmsg","sendmmsg"}
                    self.assertEqual(len(set(trace)),len(trace))
                    self.assertEqual(len(set(raw)),len(raw))
                    self.assertTrue(outputs | {"recvmsg","pselect6","exit","exit_group","clone"} <= set(trace))
                    self.assertTrue(outputs <= set(raw))
                    self.assertIn("--kernel-notification-wait",strings)
                    self.assertIn("select",trace)
                    self.assertIn("--direct-joined-handoff",strings)
                    self.assertIn("--sender-exit-read-set",strings)
                opts = dict(gate_publication=True, kernel_notification_wait=True, checkpoint_seconds=30)
                with self.subTest(digest=digest), patch.object(session.native,'sha',side_effect=hashes.__getitem__), \
                        patch.object(session.subprocess,'run',side_effect=inspect) as launched, \
                        patch('direct_joined_trace.extract', return_value={}):
                    if digest == DISPATCH_COVER:
                        with self.assertRaises(ValueError):
                            session.launch(bundle,client,bundle,**opts)
                        opts["addressed_reference"] = bundle / "reference"
                    session.launch(bundle,client,bundle,**opts)
                    launched.assert_called_once()

    def test_prelaunch_raw_snapshot_and_cleanup(self):
        from trusted_mailbox_epoch import preloaded_record
        with tempfile.TemporaryDirectory() as scratch:
            raw = Path(scratch)/"prompt"
            for size in (*range(67), 4096):
                prompt = bytes(i % 256 for i in range(size))
                raw.write_bytes(prompt)
                with self.subTest(size=size), self.assertRaisesRegex(RuntimeError, "abort"):
                    with session.framed_prompt_mount(raw) as path:
                        raw.write_bytes(b"replacement")
                        self.assertEqual(path.read_bytes(), preloaded_record(prompt))
                        self.assertEqual(path.stat().st_mode & 0o777, 0o600)
                        raise RuntimeError("abort")
                self.assertFalse(path.exists())

    def test_adjacent_gate_and_mounted_helper_must_match_the_selected_pin(self):
        from addressed_reference import ADDRESSED_EXIT, GATED_EXIT
        from canonical_candidate_profile import COMMON_REFUSAL_RECIPIENT
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch)
            helper = root/"v3-addressed-gate"
            helper.touch()
            options = dict(candidate_profile=COMMON_REFUSAL_RECIPIENT, canonical_candidate_role="cover",
                           addressed_reference=root/"reference", receipt_gated_output=True)
            with patch("addressed_reference.digest", return_value=ADDRESSED_EXIT):
                with self.assertRaisesRegex(ValueError, "adjacent receipt gate"):
                    session.launch(root, root/"client", root/"out", **options)
                with self.assertRaisesRegex(ValueError, "mounted sidecar"):
                    session.observe(root/"client", root/"policy", 1, root/"out", addressed_exit_helper=helper,
                                    addressed_exit_sha256=GATED_EXIT, **options)

    def test_pending_failed_foreign_early_timeout_zero_and_reaped_sender(self):
        from check_joined_delivery import check
        import checkpoint_observer
        enrollment = nullcontext()
        if os.uname().machine == "aarch64":
            from check_arm64_direct_checkpoint import arm_process_inode
            enrollment = patch.object(checkpoint_observer,"enrolled_inode",arm_process_inode)
        with enrollment:
            for code, opts in ((0, {}), (1, {}), (0, {"early":True}), (0, {"foreign":True}),
                               (0, {"timeout":True}), (0, {"bit":0}), (0, {"reap_before_poll":True})):
                with self.subTest(code=code, opts=opts):
                    check(code, gated=True, direct=True, **opts)

    def test_abandoned_slot_before_publish_returns_no_bytes(self):
        with tempfile.TemporaryDirectory() as scratch:
            observer = DispatchReceiptReference(Path(scratch)/"ready",1,None,start_ns=0,direct_joined_handoff=True)
            try:
                observer.ready_record = b"V3A1" + bytes(12)
                observer.child = Mock()
                observer.child.wait.return_value = 0
                observer.client_pid = observer.child.pid
                with patch.object(observer,"receive_and_wait_for_sender_exit",return_value=True), \
                        patch("addressed_reference.time.monotonic_ns",side_effect=[1,InterruptedError()]), \
                        self.assertRaises(InterruptedError):
                    observer.receive()
                self.assertTrue(observer.announced.is_set())
                self.assertIsNone(observer.take_record())
                self.assertIsNone(observer.joined_slot)
                self.assertNotIn("slot_taken_ns", observer.events)
            finally:
                observer.__exit__(None,None,None)

    def test_kernel_wait_times_out_before_any_disclosure(self):
        import socket
        from checkpoint_observer import DispatcherObserver, ReceiptPublication, PUBLICATION_DELAY_NS
        from notification_receiver import TIMEVAL
        with tempfile.TemporaryDirectory() as scratch:
            observer = DispatcherObserver(Path(scratch)/"ready",1,start_ns=0)
            observer.public_received = ReceiptPublication(PUBLICATION_DELAY_NS)
            observer.socket.settimeout(1)
            observer.use_sender_exit_read_set()
            observer.use_kernel_notification_wait()
            with observer:
                self.assertIsNone(observer.socket.gettimeout())
                self.assertEqual(TIMEVAL.unpack(observer.socket.getsockopt(socket.SOL_SOCKET,
                                 socket.SO_RCVTIMEO, TIMEVAL.size)), (1,0))
                observer.thread.join(4)
                self.assertFalse(observer.thread.is_alive())
                self.assertIsNone(observer.message)
                with self.assertRaisesRegex(ValueError,"missing readiness"):
                    observer.result(None)

    def test_legacy_observers_do_not_accept_direct_slot(self):
        for observer in (AddressedReference,LocalReceiptReference):
            with self.assertRaises(TypeError):
                observer(None,1,None,direct_joined_handoff=True)

    def test_client_archives_include_trace_termination_and_genuine_output(self):
        for fixture in ("dispatcher-real-eof-matched-cpus-fixture", "dispatcher-cover-joined-fixture"):
            with self.subTest(fixture=fixture), tempfile.TemporaryDirectory() as scratch:
                root = Path(scratch) / "session"
                shutil.copytree(HERE / fixture, root)
                report = json.loads((root/"summary.json").read_bytes())
                old = dispatcher_trace.check(root,report)
                report["readiness"]["joined_handoff"] = "direct-slot-v1"
                for name, terminal in (("prearmed.trace",f"exit_group({report['client_exit']})"),
                                       ("dispatcher.trace","exit(0)"),("cover-worker.trace","exit(0)")):
                    path = root / name
                    if path.exists():
                        with path.open('a') as output:
                            output.write(terminal + " = ?\n")
                # This capture traces writes independently of the retirement policy.
                report.pop("eof_retirement",None)
                self.assertEqual(dispatcher_trace.check(root,report),old)
                with (root / "dispatcher.trace").open('a') as output:
                    output.write("exit(0) = ?\n")
                with self.assertRaises(ValueError):
                    dispatcher_trace.check(root,report)


if __name__ == '__main__':
    unittest.main()
