"""Regression controls for the checked-in full-model, zero-notification capture."""
from copy import deepcopy
import json
from pathlib import Path
import select
import shutil
import tempfile
import unittest

from check_arm64_direct_checkpoint import HERE, load, replay


MISS = HERE / 'arm64-blocking-slot-miss-fixture'


class MissTest(unittest.TestCase):
    def test_archived_outcomes(self):
        miss = replay(MISS, expected_bit=0)
        self.assertEqual((miss['credentialed_local_ticket'], miss['notification_bit']), (1, 0))
        self.assertEqual((miss['answer'], miss['cumulative_read_bytes']), ('', []))
        self.assertEqual((miss['queued_before_wait'], miss['poll_masks']), ([0], [select.POLLHUP]))
        self.assertGreater(miss['late_preparation_after_cutoff_ns'], 0)
        self.assertNotIn('read_set', miss['sender_wait'])
        with self.assertRaisesRegex(ValueError, "different selected"):
            replay(MISS, expected_bit=1)
        for name in ('arm64-direct-checkpoint-fixture', 'arm64-joined-slot-fixture',
                     'arm64-writer-close-fixture', 'arm64-blocking-slot-fixture'):
            with self.subTest(name=name):
                self.assertEqual(replay(HERE / name, expected_bit=1)['answer'], 'Прив')

    def test_shared_writer_outcomes(self):
        for name,bit,answer in (('arm64-shared-writer-fixture',1,'Прив'),
                                ('arm64-shared-writer-miss-fixture',0,'')):
            with self.subTest(name=name):
                result = replay(HERE / name, expected_bit=bit, common_receipt_wait=True)
                self.assertEqual(result['answer'], answer)
                self.assertGreaterEqual(result['checked_after_receipt_ns'], 2_000_000)
        with self.assertRaisesRegex(ValueError, 'shared staged receipt wait required'):
            replay(MISS, expected_bit=0, common_receipt_wait=True)

    def test_counterexamples(self):
        with tempfile.TemporaryDirectory() as tmp:
            run = Path(tmp) / 'capture'
            shutil.copytree(MISS, run)
            control = load(run / 'control.json')
            for keys, value in (
                (('ticket', 'bit'), 1),
                (('ticket', 'local_receipt'), 0),
                (('addressed', 'events', 'prepared_ns'), control['ticket']['sampled_ns']),
                (('addressed', 'events', 'slot_published_ns'), control['checkpoint']['observed_ns']),
                (('addressed', 'answer_hex'), '00'),
                (('addressed', 'private_text_present'), True),
                (('addressed', 'record_hex'), None),
                (('publication', 'bytes'), 1),
                (('retirement', 'begin_ns'), 0),
            ):
                with self.subTest(keys=keys):
                    altered = deepcopy(control)
                    entry = altered
                    for key in keys[:-1]:
                        entry = entry[key]
                    entry[keys[-1]] = value
                    (run / 'control.json').write_text(json.dumps(altered))
                    with self.assertRaises(ValueError):
                        replay(run, expected_bit=0)
            (run / 'control.json').write_text(json.dumps(control))
            tid = load(run / 'session/notification-reader.json')['tid']
            trace = run / f'checkpoint.timer.{tid}'
            original = trace.read_text()
            for changed in (original.replace(r'iov_base="\0"', r'iov_base="\1"'),
                            original.replace('exit(0)', 'pselect6(7, [6], NULL, NULL, NULL, NULL) = 1\nexit(0)')):
                self.assertNotEqual(original, changed)
                trace.write_text(changed)
                with self.assertRaises(ValueError):
                    replay(run, expected_bit=0)


if __name__ == '__main__':
    unittest.main()
