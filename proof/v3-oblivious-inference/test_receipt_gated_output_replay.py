"""Role binding and CLI routing for strict receiver-relative staged output."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from compare_cover_transport import compare
from replay_session import replay
from staged_dispatch import LEGACY_RECEIPT_GATE, RECEIPT_GATE


HERE = Path(__file__).resolve().parent
GENUINE = HERE / 'dispatcher-real-staged-publication-fixture'
COVER = HERE / 'dispatcher-cover-staged-publication-fixture'
STRICT = '--require-receipt-gated-output'


class Tests(unittest.TestCase):
    def test_legacy_stages_and_swapped_writer_reject_before_offer(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            verifier = root / 'test-verifier'
            verifier.write_bytes(b'')
            # These checks precede execution of the offer verifier. The test
            # enrolls its inert file and verifies that nothing executes.
            with patch('replay_session.VERIFIER', hashlib.sha256(b'').hexdigest()), patch('replay_session.subprocess.run') as run:
                for arm, case in ((GENUINE, 'cyrillic'), (COVER, 'hello')):
                    with self.subTest(legacy=arm.name), self.assertRaisesRegex(ValueError, 'receipt-gated staged output evidence required'):
                        replay(verifier, arm, fixture_case=case, require_receipt_gated_output=True)
                archive = root / 'cover'
                archive.mkdir()
                for name in ('policy.json','public-frames.bin','addressed-reference.json'):
                    (archive / name).symlink_to(COVER / name)
                report = json.loads((COVER / 'summary.json').read_bytes())
                report['staged_publication']['receipt_gate'] = LEGACY_RECEIPT_GATE
                (archive / 'summary.json').write_text(json.dumps(report))
                for strict in (False, True):
                    with self.subTest(strict=strict), self.assertRaisesRegex(ValueError, 'enrolled genuine dispatcher'):
                        replay(verifier, archive, require_receipt_gated_output=strict)
                with self.assertRaisesRegex(ValueError, 'shared staged receipt wait required'):
                    replay(verifier, archive, require_common_receipt_wait=True)
                report['staged_publication']['receipt_gate'] = RECEIPT_GATE
                (archive / 'summary.json').write_text(json.dumps(report))
                with self.assertRaisesRegex(ValueError, 'receipt-gated staged output evidence required'):
                    replay(verifier, archive, require_common_receipt_wait=True)
                run.assert_not_called()

    def test_pair_requires_both_arms(self):
        for missing in (GENUINE, COVER):
            seen = []
            def arm_replay(verifier, session, **flags):
                self.assertIs(flags['require_receipt_gated_output'], True)
                self.assertIs(flags['require_direct_joined_handoff'], True)
                self.assertIs(flags['require_common_receipt_wait'], True)
                seen.append(session)
                if session == missing:
                    raise ValueError('missing strict evidence for ' + session.name)
                return {}
            with self.subTest(missing=missing.name), patch('compare_cover_transport.replay', side_effect=arm_replay):
                with self.assertRaisesRegex(ValueError, missing.name):
                    compare(None, GENUINE, COVER, require_common_receipt_wait=True)
            self.assertEqual(seen, [GENUINE] if missing == GENUINE else [GENUINE, COVER])

    def test_pair_rejects_mixed_enrollments(self):
        shared = {'staged_publication': {'receipt_gate': RECEIPT_GATE}}
        for arms in ((shared, {}), ({'staged_publication': {'receipt_gate': LEGACY_RECEIPT_GATE}}, shared)):
            with self.subTest(arms=arms), patch('compare_cover_transport.replay', side_effect=arms):
                with self.assertRaisesRegex(ValueError, 'different staged receipt waits'):
                    compare(None, GENUINE, COVER)

    def test_cli_entry_points(self):
        for script in ('replay_session.py', 'compare_cover_transport.py'):
            proc = subprocess.run([sys.executable, '-B', HERE / script, '--help'], capture_output=True,
                                  text=True, check=True)
            self.assertIn(STRICT, proc.stdout)
            self.assertIn("--require-common-receipt-wait", proc.stdout)
        # Supplying an unpinned file exercises the single CLI dispatch and its
        # verifier pin without executing a test helper as a verifier.
        proc = subprocess.run([sys.executable, '-B', HERE/'replay_session.py', GENUINE/'policy.json',
                               GENUINE, STRICT], capture_output=True, text=True)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn('wrong verifier', proc.stderr)
        # Exercise the actual paired CLI with the two roles reversed. Role
        # validation precedes verifier access, so no ABI-specific tool is needed.
        proc = subprocess.run([sys.executable, '-B', HERE/'compare_cover_transport.py', 'unused-verifier',
                               COVER, GENUINE, STRICT], capture_output=True, text=True)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn('different client role', proc.stderr)


if __name__ == '__main__':
    unittest.main()
