import json
from concurrent.futures import Future
from pathlib import Path
from subprocess import CompletedProcess
import unittest
from unittest.mock import Mock

from candidate_model_control import ComputedOwnerControl


class ComputedOwnerTest(unittest.TestCase):
    fixture = json.loads((Path(__file__).parent /
        'dispatcher-cover-absolute-wait-fixture/addressed-reference.json').read_bytes())

    def owner(self, prepared, authorized):
        owner = object.__new__(ComputedOwnerControl)
        owner.computation = Future()
        owner.computation.set_result(None)
        owner.admission_ns = 3
        owner.deadline = 10
        owner.events = {"prepared_ns": prepared}
        owner.authorized = authorized
        owner.record = bytes.fromhex(self.fixture["record_hex"])
        owner.ready_record = owner.record
        answer = bytes.fromhex(self.fixture["answer_hex"])
        owner.execute = Mock(return_value=CompletedProcess([], 0, answer, b""))
        return owner

    def test_only_record_ready_strictly_before_cut_can_be_opened(self):
        for prepared, bit in ((9,1), (10,0), (11,0)):
            with self.subTest(prepared=prepared):
                owner = self.owner(prepared, bit)
                self.assertEqual(owner.check_computation(self.fixture), bit)
                if bit:
                    owner.execute.assert_called_once_with("open", owner.ready_record)
                else:
                    owner.execute.assert_not_called()

    def test_zero_client_receipt_withholds_an_already_computed_record(self):
        owner = self.owner(9, 0)
        self.assertEqual(owner.check_computation(self.fixture, 0), 0)
        owner.execute.assert_not_called()
        for invalid in (None, False, -1, 2):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                owner.check_computation(self.fixture, invalid)

    def test_late_record_can_finish_after_ticket_sample(self):
        owner = self.owner(11, 0)
        owner.ready_record = None
        self.assertEqual(owner.check_computation(self.fixture), 0)
        owner.execute.assert_not_called()

    def test_rejects_inconsistent_evidence(self):
        for attr, value in (("record", bytes(16)), ("ready_record", None), ("admission_ns", 10),
                            ("authorized", 0), ("computation", None)):
            with self.subTest(attr=attr):
                owner = self.owner(9, 1)
                setattr(owner, attr, value)
                with self.assertRaises(ValueError):
                    owner.check_computation(self.fixture)
        owner = self.owner(9, 1)
        owner.execute.return_value = CompletedProcess([], 0, b"other", b"")
        with self.assertRaises(ValueError):
            owner.check_computation(self.fixture)
