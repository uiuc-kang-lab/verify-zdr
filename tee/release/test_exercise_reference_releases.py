"""Small deterministic EIF and selector checks for the optional development harness."""
import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import eif_measurements
import eif_payloads
import exercise_reference_releases as exercise
import gate


class ReferenceExerciseTests(unittest.TestCase):
    def test_golden_stream_is_accepted_with_both_payload_checks(self):
        golden = {
            'PCR0': '8d4077d7804e2597696c5798bb0111266ad0d6df166add705a2bb3607d59a8f211deb567a6391646b5e9f1af69a379b5',
            'PCR1': 'a06825436d3bcd93b6155f7a209b5bb5bd8de3159c60e96b921c7769a4a689b156aee108609220435abe451cd05f9c9d',
            'PCR2': 'ab25da45278045a590ef06f5fc4ee37be317d8e06658bc6c01f17eb9fdf89cf364acb4263532811cadaf0c113e0831db',
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            boot, image = root/'boot', root/'image'
            boot.mkdir()
            image.mkdir()
            bootstrap = {'Image': b'\0KERN\xff', 'cmdline': b'console=ttyS0\n', 'init': b'Tiny init', 'nsm.ko': b'Tiny NSM'}
            payloads = {'service': b'Service', 'model.bf16': bytes(range(31)), 'deployment.json': b'{}', 'MODEL-LICENSE': b'License'}
            for directory, contents in ((boot, bootstrap), (image, payloads)):
                for name, data in contents.items():
                    (directory/name).write_bytes(data)
            dest = root/'constructed.eif'
            with patch.object(eif_measurements, 'CHUNK', 3):
                self.assertEqual(exercise.write_eif(boot, image, dest), golden)
                record = gate.record(dest)
                self.assertEqual(record, {'bytes': 2677, 'sha256': '0070e82785cf55976f2ffdebc27bb67162f9da4aad027796b3d6bdc6389a48a5'})
                components = {n: eif_payloads.record(bootstrap[n]) for n in ('init', 'nsm.ko')}
                components.update(kernel=eif_payloads.record(bootstrap['Image']), cmdline=eif_payloads.record(b'console=ttyS0'))
                artifacts = {'image/'+name: eif_payloads.record(data) for name, data in payloads.items()}
                verified = eif_measurements.verify(dest, record, golden, False,
                                                    payload_artifacts=artifacts, bootstrap_profile=components)
            self.assertEqual(verified['bootstrap_components'], components)
            for n in payloads:
                self.assertEqual(verified['customer_ramdisk_files']['rootfs/'+n], artifacts['image/'+n])

    def test_release_profiles_preserve_their_fields_through_json(self):
        for name in ('original', 'framed'):
            with self.subTest(profile=name):
                selected = exercise.validator.selected_profile(name)
                report = json.loads(json.dumps(selected))
                self.assertEqual(exercise.selected_maps(selected, report), exercise.selected_maps(selected, selected))

    def test_witness_selects_the_issued_execution_history(self):
        pointer = '/same_client_session/issued_execution_history/proof_sha256'
        for name in ('original', 'framed'):
            with self.subTest(profile=name):
                selected = exercise.validator.selected_profile(name)
                digest = selected['evidence_sha256'][exercise.validator.ISSUED_EXECUTION_HISTORY]
                self.assertEqual(dict(exercise.proof_fields(selected))[pointer], digest)
                report = copy.deepcopy(selected)
                omitted = report['same_client_session']['issued_execution_history'].pop('proof_sha256')
                self.assertEqual(omitted, digest)
                with self.assertRaises(ValueError):
                    exercise.selected_maps(selected, report)

    def test_recursive_selections_keep_their_original_paths_and_fields(self):
        proof = {'proof_sha256': {'proof/left.json': '1'*64, 'proof/right.json': '2'*64},
                 'child': [{'proof_sha256': '3'*64, 'process': 'abc', 'deployed': False}]}
        selected = {'section': proof, 'evidence_sha256': {'proof/left.json': '1'*64}}
        report = copy.deepcopy(selected)
        report['section']['signed-package-detail'] = 7
        self.assertEqual(exercise.selected_maps(selected, report)['proof_map_count'], 2)
        for path, value in ((('section', 'child', 0, 'deployed'), 0), (('section', 'child', 0, 'process'), 'other'),
                            (('section', 'proof_sha256', 'proof/left.json'), '2'*64),
                            (('evidence_sha256', 'proof/left.json'), '0'*64)):
            altered = copy.deepcopy(report)
            obj = altered
            for part in path[:-1]:
                obj = obj[part]
            obj[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                exercise.selected_maps(selected, altered)

    def test_pair_checks_shared_inputs_and_keeps_profile_specific_proofs(self):
        first = {'service': {'sha256': '1'*64}, 'client': 'c', 'model': 'm', 'tokenizer_sha256': 't',
                 'boot_components': {'init': 'i', 'kernel': 'k', 'cmdline': 'c', 'nsm.ko': 'n'},
                 'proof_map_sha256': 'a'*64}
        second = dict(first, service={'sha256': '2'*64}, proof_map_sha256='b'*64)
        exercise.check_pair({'original': first, 'framed': second})
        for key in ('client', 'model', 'tokenizer_sha256', 'boot_components', 'service'):
            bad = dict(second)
            bad[key] = first[key] if key == 'service' else 'different'
            with self.subTest(key=key), self.assertRaises(ValueError):
                exercise.check_pair({'original': first, 'framed': bad})


if __name__ == '__main__':
    unittest.main()
