import json
from pathlib import Path
import tempfile
import unittest

from development_profiles import DISPATCH_COVER, DISPATCH_REAL
from replay_shared_writer_launch import HERE, measured_image, session_view
from staged_dispatch import RECEIPT_GATE


class RawLaunchTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.run = self.root/'raw'
        self.raw = self.run/'session'
        self.raw.mkdir(parents=True)
        self.profile = {'image_sha256': 'test image'}
        self.report = {'client_sha256': DISPATCH_REAL, 'staged_publication': {'receipt_gate': RECEIPT_GATE}}
        (self.raw/'summary.json').write_text(json.dumps(self.report))
        (self.run/'result.json').write_text('{"passed":true}')
        (self.raw/'notification-reader.json').write_text('{"pid":51,"tid":52}')
        for pid in (51, 52):
            (self.run/f'checkpoint.timer.{pid}').write_text(f'trace {pid}')

    def view(self, role=DISPATCH_REAL):
        return session_view(self.run, self.root/'view', role, self.profile)

    def test_launch_and_original_receiver_traces_remain_bound(self):
        folder, report = self.view()
        self.assertEqual(report, self.report)
        self.assertEqual((folder/'result.json').resolve(), self.run/'result.json')
        self.assertEqual(json.loads((folder/'image-replay.json').read_bytes()), self.profile)
        self.assertEqual((folder.parent/'checkpoint.timer.52').resolve(), self.run/'checkpoint.timer.52')
        self.assertEqual((folder.parent/'checkpoint.timer.51').resolve(), self.run/'checkpoint.timer.51')
        self.assertFalse((self.raw/'result.json').exists())

    def test_requires_both_raw_traces(self):
        (self.run/'checkpoint.timer.51').unlink()
        with self.assertRaises(FileNotFoundError):
            self.view()

    def test_rejects_conflicting_nested_result(self):
        (self.raw/'result.json').write_text('{"passed":false}')
        with self.assertRaisesRegex(ValueError, 'different nested and outer'):
            self.view()

    def test_rejects_conflicting_nested_image(self):
        (self.raw/'image-replay.json').write_text('{}')
        with self.assertRaisesRegex(ValueError, 'recorded image'):
            self.view()

    def test_rejects_other_role_or_historical_gate(self):
        with self.assertRaisesRegex(ValueError, 'different dispatcher role'):
            self.view(DISPATCH_COVER)
        fixture = HERE/'dispatcher-mailbox-real-peer-fixture'/'summary.json'
        (self.raw/'summary.json').write_bytes(fixture.read_bytes())
        with self.assertRaisesRegex(ValueError, 'different dispatcher role'):
            self.view()

    def test_rejects_unenrolled_image(self):
        with self.assertRaisesRegex(ValueError, 'different EIF'):
            measured_image(self.run/'result.json')


if __name__ == '__main__':
    unittest.main()
