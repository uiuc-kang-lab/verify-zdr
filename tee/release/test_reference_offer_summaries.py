import copy
import json
from unittest import TestCase
from unittest.mock import patch

from gate import ROOT
from exercise_reference_releases import canonical, sha256
import reference_offer_summaries as summaries


class ReferenceOfferSummaryTests(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.published = json.loads((ROOT / 'assurance/evidence/reference-release-profiles.json').read_bytes())
        approval = summaries.read_pinned(ROOT, summaries.APPROVAL, summaries.APPROVAL_SHA)
        observer = summaries.read_pinned(ROOT, summaries.OBSERVED, summaries.OBSERVED_SHA)
        fixture = summaries.read_pinned(ROOT, summaries.FIXTURE, observer['inputs_sha256'][summaries.FIXTURE])
        cls.runs = {name: summaries.retained_run(case, cls.published['qualification']['profiles'][name],
                    approval['profiles'][name], observer['profiles'][name]) for name, case in fixture['profiles'].items()}

    def setUp(self):
        self.archive = copy.deepcopy(self.published)
        self.profiles = self.archive['qualification']['profiles']
        self.observer = self.archive['observer_reference_exercise']
        self.observer['run'] = copy.deepcopy(self.runs)

    def check(self, retained=True):
        summaries.validate(self.archive, self.profiles, ROOT, require_retained=retained)

    def test_reconstructs_both_runs_from_retained_bytes(self):
        # Independently emitted by the Rust approval and TCP proof's --retained-only --run-details.
        self.assertEqual(sha256(canonical(self.runs)), '515bc8f8e1392f3ea4ca2025de8574b2363ae979e59b27ce05bec69c0bf9ef43')
        self.check()
        for key, value in [('total_tcp_returns', 1), ('calls_and_public_bytes_sha256', 'a' * 64),
                           ('signer_point_sha256', '0' * 64), ('document_sha256', self.runs['framed']['document_sha256'])]:
            with self.subTest(key=key), patch.dict(self.observer['run']['original'], {key: value}):
                with self.assertRaisesRegex(ValueError, 'observer run differs'):
                    self.check()

    def test_cannot_relabel_test_authority_or_target(self):
        for record, key, value in [(self.archive['reference_offer_exercise'], 'trust', 'operator'),
                                   (self.observer, 'hardware_observed', 0), (self.observer, 'receipt', summaries.APPROVAL),
                                   (self.observer['scope'], 'live_attestation_checked', True),
                                   (self.observer, 'public_fixture_sha256', 'c' * 64)]:
            with self.subTest(key=key), patch.dict(record, {key: value}), self.assertRaisesRegex(ValueError, 'authority'):
                self.check()
        for key in ('pcrs', 'eif', 'service'):
            with self.subTest(key=key), patch.dict(self.profiles['original'], {key: self.profiles['framed'][key]}):
                with self.assertRaisesRegex(ValueError, 'different measured artifacts'):
                    self.check()

    def test_older_archive_may_record_an_independent_unretained_run(self):
        self.observer['run'] = {'independent': 'old-format detail'}
        self.check(retained=False)
        with self.assertRaisesRegex(ValueError, 'observer run differs'):
            self.check()
        del self.archive['observer_reference_exercise']
        self.check(retained=False)
        with self.assertRaisesRegex(ValueError, 'observer reference authority'):
            self.check()
        del self.archive['reference_offer_exercise']
        self.check(retained=False)
        with self.assertRaisesRegex(ValueError, 'reference offer authority'):
            self.check()
