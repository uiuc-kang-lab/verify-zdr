import contextlib
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import gate
import prepare_original_application as candidate
import validate_application_release as application


class CandidateTest(unittest.TestCase):
    def setUp(self):
        cleanup = contextlib.ExitStack()
        self.addCleanup(cleanup.close)
        root = Path(cleanup.enter_context(tempfile.TemporaryDirectory()))
        self.source, self.work = root / 'proof', root / 'out'
        self.model, self.client = root / 'model', root / 'client'
        self.model.write_bytes(b'weights')
        self.client.write_bytes(b'client')
        self.service = b'selected service'
        service_sha = hashlib.sha256(self.service).hexdigest()
        selection = dict(service_sha256=service_sha, client_sha256=gate.digest(self.client),
                         model=gate.record(self.model))
        self.proof = json.dumps(dict(images=dict(original=service_sha, client=selection['client_sha256']),
                                     strict_no_cheating=214, scope=dict(production_epsilon=None))).encode()
        cleanup.enter_context(patch.object(candidate, 'check_checkout'))
        cleanup.enter_context(patch.object(application, 'selected_profile', return_value=selection))
        cleanup.enter_context(patch.dict(application.RECEIPTS, {
            application.STOPPED_ENTROPY_APPLICATION: hashlib.sha256(self.proof).hexdigest()}))
        cleanup.enter_context(patch.object(candidate, 'run_checker', side_effect=self.write_outputs))
        self.replace_client = False

    def write_outputs(self, source, script, args, log):
        if str(script).endswith('rebuild_selected.py'):
            elf = self.work / 'build' / candidate.SERVICE_ELF
            elf.parent.mkdir(parents=True)
            elf.write_bytes(self.service)
            (self.work / 'build/artifact-receipt.json').write_text('{}')
        else:
            (self.work / 'application-evidence.json').write_bytes(self.proof)
            if self.replace_client:
                self.client.write_bytes(b'different client')

    def prepare(self):
        candidate.prepare(self.source, self.client, self.model, Path('verus'), self.work)

    def test_exact_service_and_receipt(self):
        self.prepare()
        result = json.loads((self.work / 'result.json').read_bytes())
        self.assertEqual(result['verified'], 214)
        self.assertFalse(result['whole_application_proved'])

    def test_other_service(self):
        self.service = b'default service'
        with self.assertRaisesRegex(ValueError, 'fresh build differs'):
            self.prepare()
        self.assertFalse((self.work / 'result.json').exists())

    def test_receipt_with_same_count_but_changed_scope(self):
        self.proof = self.proof.replace(b'null', b'0')
        with self.assertRaisesRegex(ValueError, 'receipt differs'):
            self.prepare()
        self.assertFalse((self.work / 'result.json').exists())

    def test_client_replaced_during_replay(self):
        self.replace_client = True
        with self.assertRaisesRegex(ValueError, 'changed during verification'):
            self.prepare()
        self.assertFalse((self.work / 'result.json').exists())


if __name__ == '__main__':
    unittest.main()
