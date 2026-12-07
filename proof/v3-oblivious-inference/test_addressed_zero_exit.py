"""Bind zero-sidecar work to the enrolled sender, completed receipt and live epoch."""
from io import BytesIO
import dis
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import copy
import tempfile
import unittest
from unittest.mock import Mock, patch

from addressed_reference import GATED_EXIT, check_presealed_sidecar, AddressedReference, SidecarCompletion, DispatchReceiptReference, REFUSED_EXIT_RECORD, addressed_exit_accepted, check_refusal_work, read_addressed_report, sidecar_identity_matches
from checkpoint_observer import CheckpointObserver, ReceiptPublication


class ZeroGateTests(unittest.TestCase):
    def test_sidecar_seal_order_and_child_descriptor(self):
        seal = "fcntl(7, F_ADD_SEALS, F_SEAL_SEAL|F_SEAL_SHRINK|F_SEAL_GROW|F_SEAL_WRITE) = 0"
        start = "clone(child_stack=NULL, flags=CLONE_THREAD) = 10"
        child = ["fcntl(7, F_GETFD) = 0x1 (flags FD_CLOEXEC)", "fcntl(7, F_SETFD, 0) = 0"]
        check_presealed_sidecar([seal, start], child, 7)
        for parent, rows, fd in [([start, seal], child, 7), ([seal, seal, start], child, 7),
                                 ([seal, "close(7) = 0", start], child, 7),
                                 ([seal.replace("|F_SEAL_WRITE", ""), start], child, 7),
                                 ([seal, start], child[:1], 7), ([seal, start], child, 8),
                                 ([seal, start], [child[0], child[1].replace("7,", "8,")], 7)]:
            with self.assertRaises(ValueError):
                check_presealed_sidecar(parent, rows, fd)

    def run_case(self, case):
        with tempfile.TemporaryDirectory() as tmp:
            ref = DispatchReceiptReference(Path(tmp)/"ready", 1, None, start_ns=0, direct_joined_handoff=True)
            ref.forward_reader = Mock()
            ref.forward_writer = Mock()
            child = Mock(pid=9999, returncode=65)
            child.communicate.return_value = (None,b"")
            try:
                ref.addressed_exit_helper = Path("sidecar")
                ref.decoder_child = child
                ref.public_received = ReceiptPublication(1)
                ref.authorized = int(case == "wrong ticket")
                ref.client_pid = os.getpid() + int(case == "wrong sender")
                fd = os.pidfd_open(os.getpid())
                try:
                    ref.enrolled_inode = os.fstat(fd).st_ino
                finally:
                    os.close(fd)
                if case == "abandoned":
                    ref.closing = True
                with socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM) as port:
                    port.sendto(b"\0",str(ref.path))
                    ref.receive()
                if case == "failed transport":
                    ref.forwarded_or_closed.set()  # terminal wake without a matched response
                else:
                    ref.forwarded(dict(receipt_matches_observed_response=True),BytesIO(bytes(32)))
                if ref.message is not None:
                    ref.consume_announced()
                self.assertIsNone(ref.joined_slot)
                self.assertNotIn("decoded_ns",ref.events)
                self.assertFalse(ref.private_text_present)
                if case == "authorized":
                    child.communicate.assert_called_once_with(input=REFUSED_EXIT_RECORD,timeout=15)
                    self.assertEqual(ref.sidecar_completion.status,65)
                    self.assertEqual(ref.sidecar_completion.record,REFUSED_EXIT_RECORD)
                    self.assertFalse(ref.sidecar_completion.positive)
                else:
                    child.communicate.assert_not_called()
                    self.assertIsNone(ref.sidecar_completion)
            finally:
                ref.decoder_child = None
                ref.__exit__(None,None,None)

    def test_enrolled_sender_qualifies_both_bits_on_one_receiver_path(self):
        paths = []
        for bit in (0, 1):
            with tempfile.TemporaryDirectory() as tmp:
                ref = DispatchReceiptReference(Path(tmp)/"ready", 1, None, start_ns=0, direct_joined_handoff=True)
                self.addCleanup(ref.__exit__,None,None,None)
                ref.addressed_exit_helper = Path("sidecar")
                ref.public_received = ReceiptPublication(1)
                ref.authorized = bit
                ref.ready_record = b"V3A1" + bytes(12)
                # Hold the sender until the supervisor has enrolled its pidfd.
                script = ("import socket,sys; data=sys.stdin.buffer.read(1); "
                          "socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM).sendto(data,sys.argv[1])")
                with subprocess.Popen([sys.executable,"-c",script,str(ref.path)],stdin=subprocess.PIPE) as child:
                    ref.child = child
                    ref.client_pid = child.pid
                    pidfd = os.pidfd_open(child.pid)
                    try:
                        ref.enrolled_inode = os.fstat(pidfd).st_ino
                    finally:
                        os.close(pidfd)
                    child.stdin.write(bytes([bit]))
                    child.stdin.flush()
                    codes = (CheckpointObserver._receive.__code__,ref.confirm_gate.__func__.__code__)
                    offsets = []
                    def trace(frame,event,arg):
                        if frame.f_code in codes:
                            frame.f_trace_opcodes = True
                            if event == "opcode":
                                offsets.append((frame.f_code.co_name,frame.f_lasti))
                            return trace
                    saved = sys.gettrace()
                    try:
                        sys.settrace(trace)
                        ref.receive()
                    finally:
                        sys.settrace(saved)
                    self.assertEqual(child.wait(timeout=5),0)
                self.assertEqual(ref.qualified_gate,ref.message)
                self.assertEqual(ref.qualified_gate[0],bytes([bit]))
                self.assertIs(ref.joined_slot,ref.ready_record if bit else None)
                self.assertTrue(any(name=="confirm_gate" for name,_ in offsets))
                paths.append(offsets)
        self.assertEqual(*paths)

    def test_positive_sidecar_handoff(self):
        for case in ("answer", "semantic refusal", "missing receipt", "missing slot", "different slot", "copied slot", "wrong gate time", "wrong gate bit", "missing gate", "closing"):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as tmp:
                ref = DispatchReceiptReference(Path(tmp)/"ready", 1, None, start_ns=0, direct_joined_handoff=True)
                record = b"V3A1" + bytes.fromhex("0000000200000011000001e8")
                if case == "semantic refusal":
                    record = REFUSED_EXIT_RECORD
                child = Mock(returncode=65 if case == "semantic refusal" else 0)
                child.communicate.return_value = (None,b"")
                try:
                    ref.addressed_exit_helper = Path("sidecar")
                    ref.decoder_child = child
                    ref.public_received.publish(b"\x01", 50)
                    ref.authorized = 0 if case == "wrong gate bit" else 1
                    if case != "missing gate":
                        ref.confirm_gate(bytes([ref.authorized]), 49 if case == "wrong gate time" else 50)
                    ref.ready_record = record
                    ref.joined_slot = None if case == "missing slot" else record
                    if case == "different slot":
                        ref.joined_slot = bytes(16)
                    if case == "copied slot":
                        ref.joined_slot = memoryview(record).tobytes()
                        self.assertIsNot(ref.joined_slot, record)
                    ref.events["slot_published_ns"] = 60
                    ref.closing = case == "closing"
                    ref.receipt = None if case == "missing receipt" else "ab"*32
                    ref.forwarded_or_closed.set()
                    if case in ("different slot", "copied slot"):
                        with self.assertRaisesRegex(ValueError, "different private delivery"):
                            ref.consume_announced()
                    else:
                        ref.consume_announced()
                    if case in ("answer", "semantic refusal"):
                        child.communicate.assert_called_once_with(input=record,timeout=15)
                        self.assertTrue(ref.sidecar_completion.positive)
                        self.assertEqual(ref.sidecar_completion.record, record)
                        self.assertLessEqual(ref.sidecar_completion.begin, ref.sidecar_completion.end)
                    else:
                        child.communicate.assert_not_called()
                        self.assertIsNone(ref.sidecar_completion)
                    self.assertEqual(ref.private_text_present, case == "answer")
                finally:
                    ref.decoder_child = None
                    ref.__exit__(None,None,None)

    def test_datagram_handoff_checks_independent_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            ref = DispatchReceiptReference(Path(tmp)/"ready", 1, None, start_ns=0)
            self.addCleanup(ref.__exit__, None, None, None)
            ref.ready_record = bytes(range(16))
            ref.tx.send(ref.ready_record)
            record = ref.take_record()
            self.assertIsNot(record, ref.ready_record)
            ref.check_delivery(record)
            for i in range(16):
                changed = bytearray(record)
                changed[i] ^= 1
                with self.subTest(offset=i), self.assertRaisesRegex(ValueError, "different private delivery"):
                    ref.check_delivery(bytes(changed))

    def test_sidecar_consumer_follows_same_supervisor_instructions(self):
        paths = []
        for positive, status, have_slot in ((True, 0, True), (True, 65, True),
                                            (False, 65, False), (False, 65, True)):
            with self.subTest(positive=positive, status=status, have_slot=have_slot), tempfile.TemporaryDirectory() as tmp:
                ref = DispatchReceiptReference(Path(tmp)/"ready", 1, None, start_ns=0, direct_joined_handoff=True)
                self.addCleanup(ref.__exit__, None, None, None)
                ref.addressed_exit_helper = Path("sidecar")
                ref.ready_record = (REFUSED_EXIT_RECORD if positive and status == 65 else
                    b"V3A1" + bytes.fromhex("0000000200000011000001e8"))
                if have_slot:
                    ref.joined_slot = ref.ready_record
                    ref.events["slot_published_ns"] = 51
                ref.receipt = "ab"*32
                ref.public_received.publish(bytes([positive]), 50)
                ref.authorized = int(positive)
                ref.confirm_gate(bytes([positive]), 50)
                ref.forwarded_or_closed.set()
                offsets = []
                def communicate(**kwargs):
                    return None, b""
                ref.decoder_child = Mock(returncode=status, pid=21, communicate=communicate)
                def trace(frame, event, arg):
                    if frame.f_code is DispatchReceiptReference.consume_announced.__code__:
                        frame.f_trace_opcodes = True
                        if event == "opcode":
                            offsets.append(frame.f_lasti)
                        return trace
                saved = sys.gettrace()
                try:
                    sys.settrace(trace)
                    ref.consume_announced()
                finally:
                    sys.settrace(saved)
                    ref.decoder_child = None
                self.assertTrue(offsets)
                self.assertIs(ref.sidecar_completion.record, ref.ready_record if positive else REFUSED_EXIT_RECORD)
                self.assertIs(ref.joined_slot, ref.ready_record if have_slot and not positive else None)
                paths.append(offsets)
        self.assertEqual(paths[0], paths[1])
        self.assertEqual(paths[1], paths[2])
        self.assertEqual(paths[2], paths[3])

    def test_common_slot_publishes_and_consumes_once_on_both_qualified_receipts(self):
        paths = []
        for positive, have_snapshot in ((True,True), (False,True), (False,False)):
            with self.subTest(positive=positive, snapshot=have_snapshot), tempfile.TemporaryDirectory() as tmp:
                ref = DispatchReceiptReference(Path(tmp)/"ready",1,None,start_ns=0,direct_joined_handoff=True)
                self.addCleanup(ref.__exit__,None,None,None)
                ref.addressed_exit_helper = Path("sidecar")
                ref._wait_both_receipts = True
                ref.ready_record = bytes(range(16)) if have_snapshot else None
                ref.authorized = int(positive)
                ref.public_received.publish(bytes([positive]),50)
                ref.confirm_gate(bytes([positive]),50)
                ref.receipt = "ab"*32
                ref.forwarded_or_closed.set()
                child = Mock(returncode=0 if positive else 65, pid=22)
                child.communicate.return_value = (None,b"")
                ref.decoder_child = child
                offsets = []
                functions = (ref.receive.__func__.__code__, ref.publish_sidecar_slot.__func__.__code__,
                             ref.consume_announced.__func__.__code__, sidecar_identity_matches.__code__)
                def trace(frame,event,arg):
                    if frame.f_code in functions:
                        frame.f_trace_opcodes = True
                        if event == "opcode":
                            offsets.append((frame.f_code.co_name,frame.f_lasti))
                        return trace
                saved = sys.gettrace()
                try:
                    with patch.object(ref,"receive_and_wait_for_sender_exit",return_value=positive):
                        sys.settrace(trace)
                        ref.receive()
                        ref.consume_announced()
                    sys.settrace(saved)
                    consumer = ref.consume_announced.__func__.__code__
                    indexed = {op.offset for op in dis.get_instructions(consumer) if "SUBSCR" in op.opname}
                    self.assertFalse(any(name == consumer.co_name and offset in indexed for name, offset in offsets))
                    self.assertTrue(any(name == sidecar_identity_matches.__name__ for name, _ in offsets))
                    self.assertTrue(ref.announced.is_set())
                    self.assertIsNone(ref.joined_slot)
                    record = ref.ready_record if positive else REFUSED_EXIT_RECORD
                    self.assertIs(ref.sidecar_completion.record,record)
                    observed,published = ref.sidecar_slot_times
                    self.assertLessEqual(observed,published)
                    self.assertLessEqual(published,ref.sidecar_completion.taken)
                    ref.consume_announced()
                    child.communicate.assert_called_once_with(input=record,timeout=15)
                    paths.append(offsets)
                finally:
                    sys.settrace(saved)
                    ref.decoder_child = None
        self.assertTrue(paths[0])
        self.assertEqual(paths[0],paths[1])
        self.assertEqual(paths[0],paths[2])

    def test_native_gate_freezes_same_source_and_forwards_qualified_receipt(self):
        frozen = bytes(range(16))
        for bit, snapshot in ((1,frozen), (0,frozen), (0,None)):
            with tempfile.TemporaryDirectory() as tmp:
                ref = DispatchReceiptReference(Path(tmp)/"ready",1,None,start_ns=0,direct_joined_handoff=True)
                try:
                    ref.addressed_exit_helper = Path("gated-sidecar")
                    ref.addressed_exit_pin = GATED_EXIT
                    ref._wait_both_receipts = True
                    if snapshot is not None:
                        ref.record = snapshot
                        ref.mark_prepared(ref.deadline-1)
                    ref.sidecar_snapshot = ref.sidecar_source
                    ref.ready_record = snapshot
                    gate = bytes([bit])
                    ref.authorized = bit
                    ref.public_received.publish(gate, 50)
                    ref.confirm_gate(gate, 50)
                    ref.receipt = "ab"*32
                    ref.forwarded_or_closed.set()
                    ref.publish_sidecar_slot(bool(bit))
                    self.assertIs(ref.joined_slot, ref.sidecar_snapshot)
                    # Later preparation cannot change the source in the slot.
                    ref.record = bytes(reversed(range(16)))
                    ref.mark_prepared(ref.deadline+1)
                    child = Mock(returncode=0 if bit else 65, pid=22)
                    child.communicate.return_value = (None,b"")
                    ref.decoder_child = child
                    ref.consume_announced()
                    child.communicate.assert_called_once_with(input=gate+(snapshot or REFUSED_EXIT_RECORD),timeout=15)
                    self.assertIsNone(ref.joined_slot)
                    self.assertIs(ref.sidecar_completion.record,ref.sidecar_snapshot)
                    ref.consume_announced()
                    self.assertEqual(child.communicate.call_count,1)
                finally:
                    ref.decoder_child = None
                    ref.__exit__(None,None,None)

    def test_identity_check_loads_both_references_without_receipt_indexing(self):
        copy = memoryview(REFUSED_EXIT_RECORD).tobytes()
        self.assertIsNot(copy, REFUSED_EXIT_RECORD)
        for frozen in (None, copy, REFUSED_EXIT_RECORD):
            for record in (copy, REFUSED_EXIT_RECORD, bytes(16)):
                for positive in (True, False):
                    self.assertEqual(sidecar_identity_matches(positive, record, frozen),
                                     record is (frozen if positive else REFUSED_EXIT_RECORD))
        ops = [op.opname for op in dis.get_instructions(sidecar_identity_matches)]
        self.assertEqual(ops.count("IS_OP"), 2)
        self.assertFalse(any("JUMP" in op or "SUBSCR" in op for op in ops))

    def test_common_slot_requires_gate_and_successful_positive_join(self):
        with tempfile.TemporaryDirectory() as tmp:
            ref = DispatchReceiptReference(Path(tmp)/"ready",1,None,start_ns=0,direct_joined_handoff=True)
            self.addCleanup(ref.__exit__,None,None,None)
            ref.ready_record = bytes(range(16))
            for gate, joined, closing in ((None,False,False),((b"\1",50),False,False),
                                          ((b"\0",50),True,False),((b"\1",50),True,True)):
                ref.qualified_gate, ref.closing = gate, closing
                ref.publish_sidecar_slot(joined)
                self.assertIsNone(ref.joined_slot)
                self.assertIsNone(ref.sidecar_slot_times)

    def test_completed_report_is_formatted_after_join(self):
        paths = []
        for positive in (False, True):
            with self.subTest(positive=positive), tempfile.TemporaryDirectory() as tmp:
                ref = DispatchReceiptReference(Path(tmp)/"ready", 1, None, start_ns=0,
                                              private_prompt=b"x", direct_joined_handoff=True)
                self.addCleanup(ref.__exit__,None,None,None)
                ref.record = bytes(range(16)) if positive else REFUSED_EXIT_RECORD
                ref.events.update(forwarded_ns=23, decoder_started_ns=9)
                ref.private_text_present = positive
                ref.forward_reader = Mock()
                ref.forward_writer = Mock()
                ref.receipt = "ab"*32
                ref.private_answer = b"x" if positive else b""
                ref.binary_digest = "cd"*32
                ref.addressed_exit_helper = Path("sidecar")
                completion = SidecarCompletion(positive, ref.record, 99, 0 if positive else 65, 17, 30, 42, 25)
                def joined():
                    ref.sidecar_slot_times = (20,22)
                    ref.sidecar_completion = completion
                with patch.object(ref.producer, "join"), patch.object(ref.consumer, "join", side_effect=joined), \
                     patch.object(CheckpointObserver, "result", return_value={"bit": int(positive)}):
                    offsets = []
                    def trace(frame, event, arg):
                        if frame.f_code is AddressedReference.result.__code__:
                            frame.f_trace_opcodes = True
                            if event == "opcode":
                                offsets.append(frame.f_lasti)
                        return trace
                    previous = sys.gettrace()
                    try:
                        sys.settrace(trace)
                        AddressedReference.result(ref, int(positive))
                    finally:
                        sys.settrace(previous)
                    paths.append(offsets)
                    path = Path(tmp)/"addressed-reference.json"
                    raw = json.loads(path.read_text())
                    self.assertEqual(len(raw["sidecar_report_hex"]), 98)
                    self.assertNotIn("refusal_work",raw)
                    self.assertNotIn("slot_taken_ns",raw["events"])
                    checkpoint = dict(bit=int(positive),observed_ns=17,sender_pid=54)
                    proc_trace = Path(tmp)/"checkpoint.timer.99"
                    proc_trace.write_text(f"exit_group({completion.status}) = ?\n")
                    evidence = read_addressed_report(path,checkpoint,capture=Path(tmp))
                    proc_trace.write_text("exit_group(74) = ?\n")
                    with self.assertRaisesRegex(ValueError,"traced decoder exit"):
                        read_addressed_report(path,checkpoint,capture=Path(tmp))
                    for field, value in (("sidecar_report_hex",raw["sidecar_report_hex"][:-2]),
                                         ("refusal_work", {}), ("sidecar_slot_ns",[20,22,31])):
                        path.write_text(json.dumps(dict(raw, **{field:value})))
                        with self.assertRaises(ValueError):
                            read_addressed_report(path,checkpoint)
                    path.write_text(json.dumps(raw))
                    with self.assertRaises(ValueError):
                        read_addressed_report(path, dict(checkpoint, bit=int(not positive)))
                    self.assertEqual(evidence["sidecar_slot_ns"],[20,22,25])
                    if positive:
                        self.assertEqual(evidence["events"]["client_success_seen_ns"],20)
                        self.assertEqual(evidence["events"]["slot_published_ns"],22)
                        self.assertEqual(evidence["events"]["slot_taken_ns"], 25)
                        self.assertEqual(evidence["events"]["decoded_ns"], 42)
                        self.assertNotIn("refusal_work", evidence)
                    else:
                        self.assertNotIn("slot_taken_ns", evidence["events"])
                        self.assertNotIn("decoded_ns", evidence["events"])
                        self.assertEqual(evidence["refusal_work"], dict(decoder_pid=99,
                            input_hex=ref.record.hex(), exit_code=65, gate_observed_ns=17, begin_ns=30, end_ns=42))
                with patch.object(ref.producer, "join"), patch.object(ref.consumer, "join"), \
                     patch.object(CheckpointObserver, "result", return_value={"bit": int(not positive)}):
                    with self.assertRaisesRegex(ValueError, "mismatched"):
                        AddressedReference.result(ref, int(not positive))

        self.assertTrue(paths[0])
        self.assertEqual(*paths)

    def test_completed_sidecar_statuses_follow_one_bytecode_path(self):
        def path(status, stdout):
            offsets = []
            def trace(frame, event, arg):
                if frame.f_code is addressed_exit_accepted.__code__:
                    frame.f_trace_opcodes = True
                    if event == "opcode":
                        offsets.append(frame.f_lasti)
                    return trace
            old = sys.gettrace()
            try:
                sys.settrace(trace)
                value = addressed_exit_accepted(subprocess.CompletedProcess([],status,stdout,b""))
            finally:
                sys.settrace(old)
            self.assertEqual(value, status == 0)
            self.assertTrue(offsets)
            return offsets
        self.assertEqual(path(0,None),path(65,None))
        self.assertEqual(path(0,b"answer"),path(65,b""))
        for status, out, err, error in ((65,b"partial",b"",subprocess.CalledProcessError),
                (74,b"",b"",subprocess.CalledProcessError),(-9,b"",b"",subprocess.CalledProcessError),
                (0,b"",b"bad",ValueError),(None,None,b"",ValueError)):
            with self.subTest(status=status), self.assertRaises(error):
                addressed_exit_accepted(subprocess.CompletedProcess([],status,out,err))

    def test_replay_refusal_work(self):
        checkpoint = dict(bit=0,sender_pid=7,sender_inode=21,enrolled_inode=21,observed_ns=50,publication_delay_ns=10)
        work = dict(decoder_pid=23,gate_observed_ns=50,begin_ns=62,end_ns=75,exit_code=65,input_hex=REFUSED_EXIT_RECORD.hex())
        record = dict(events=dict(forwarded_ns=61,decoder_started_ns=10),answer="",refusal_work=work)
        trace = "read(0, 0x42, 0x2000) = 0x10\nwrite(0x1, 0x47, 0) = 0\nexit_group(65) = ?\n"
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/"checkpoint.timer.23"
            path.write_text(trace)
            check_refusal_work(record,checkpoint,path.parent)
            for key,value in (("begin_ns",59),("input_hex",bytes(16).hex()),("exit_code",0),("gate_observed_ns",49)):
                bad = copy.deepcopy(record)
                bad["refusal_work"][key] = value
                with self.assertRaises(ValueError):
                    check_refusal_work(bad,checkpoint,path.parent)
            for old,new in (("0x10","0"),("0x47, 0) = 0","0x47, 1) = 1"),("exit_group(65)","exit_group(0)")):
                path.write_text(trace.replace(old,new))
                with self.assertRaises(ValueError):
                    check_refusal_work(record,checkpoint,path.parent)

    def test_zero_gate(self):
        for case in ("authorized","wrong ticket","wrong sender","failed transport","abandoned"):
            with self.subTest(case=case):
                self.run_case(case)
