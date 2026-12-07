import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import check_reference_selection as replay
import exercise_reference_releases as exercise


class ReferenceSelectionTests(unittest.TestCase):
    def setUp(self):
        digest = 'a' * 64
        self.selected = {}
        profiles = {}
        for name, service in [('original', '1' * 64), ('framed', '2' * 64)]:
            boot = {'init': {'sha256': 'b' * 64, 'bytes': 8}}
            selected = {'public': {'proof_sha256': digest}, 'service_sha256': service,
                        'client_sha256': '3' * 64, 'model': {'sha256': '4' * 64, 'bytes': 12},
                        'tokenizer_sha256': '5' * 64, 'eif_bootstrap_profile': {'components': boot},
                        'evidence_sha256': {'proof/example.json': digest}}
            self.selected[name] = selected
            profiles[name] = {'client': {'sha256': selected['client_sha256']}, 'service': {'sha256': service},
                              'model': selected['model'], 'tokenizer_sha256': selected['tokenizer_sha256'],
                              'boot_components': boot, 'measured_pid1': boot['init'],
                              'pcrs': {k: service[0] * 96 for k in ('PCR0', 'PCR1', 'PCR2')},
                              'eif': {'sha256': service, 'bytes': 100},
                              'opposite_profile_rejected': 'framed' if name == 'original' else 'original',
                              'signed_release_sha256': ('6' if name == 'original' else 'e') * 64,
                              'receipt_signature_sha256': '7' * 64,
                              **exercise.selected_maps(selected, selected)}
        self.rerun = {'schema': 'reference-release-exercise-v1', 'profiles': profiles, 'fixture': {'eif': 'fixture'},
                      'signer_spki_der_sha256': '8' * 64, 'production_release': False,
                      'live_attestation_checked': False, 'whole_application_proved': False}
        self.archive = {'schema': 'reference-application-qualification-v1', 'qualification': copy.deepcopy(self.rerun),
                        'proof_selections': {'example': {'selected_field': 'public', 'receipt': 'proof/example.json',
                                                         'sha256': digest}}}

    def check(self):
        return replay.check(self.archive, self.rerun, self.selected.__getitem__)

    def test_accepts_new_fixture_signer(self):
        self.rerun['signer_spki_der_sha256'] = '9' * 64
        self.rerun['profiles']['original']['receipt_signature_sha256'] = '0' * 64
        self.assertEqual(self.check()['original'], {'proof_map_count': 1, 'evidence_map_count': 1})

    def test_signed_receipt_content_identifies_the_same_profile_across_reruns(self):
        for name in ('original', 'framed'):
            with self.subTest(name=name), patch.dict(self.rerun['profiles'][name], signed_release_sha256='f' * 64):
                with self.assertRaisesRegex(ValueError, name + ' measured artifact or proof report differs'):
                    self.check()
        profiles = self.archive['qualification']['profiles']
        original, framed = (profiles[name]['signed_release_sha256'] for name in ('original', 'framed'))
        with patch.dict(profiles['original'], signed_release_sha256=framed), \
             patch.dict(profiles['framed'], signed_release_sha256=original), \
             self.assertRaisesRegex(ValueError, 'measured artifact or proof report differs'):
            self.check()

    def test_reports_for_distinct_services_cannot_share_one_receipt(self):
        for report in (self.archive['qualification'], self.rerun):
            report['profiles']['framed']['signed_release_sha256'] = report['profiles']['original']['signed_release_sha256']
        with self.assertRaisesRegex(ValueError, 'distinct signed receipt contents'):
            self.check()

    def test_v2_binds_scope_changes_that_leave_receipt_digests_unchanged(self):
        self.archive['schema'] = 'reference-application-qualification-v2'
        self.selected['original']['public']['requires_fresh_issuer'] = True
        self.archive['selected_profile_sha256'] = {
            name: exercise.sha256(exercise.canonical(selected))
            for name, selected in self.selected.items()
        }
        self.check()
        self.selected['original']['public']['requires_fresh_issuer'] = False
        with self.assertRaisesRegex(ValueError, 'assumptions differ'):
            self.check()

    def install_v4_fixture(self):
        self.archive['schema'] = 'reference-application-qualification-v4'
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(patch.object(replay, 'ROOT', root))
        pins = {}
        for slug, field in replay.V4_FIELDS.items():
            path = f'proof/{slug}/evidence.json'
            receipt = {'article': slug}
            if slug == 'native-reference-approval':
                receipt['scope'] = replay.NATIVE_FIXTURE_SCOPE
            raw = exercise.canonical(receipt)
            (root / path).parent.mkdir(parents=True)
            (root / path).write_bytes(raw)
            pins[path] = exercise.sha256(raw)
            label = slug.replace('-', '_')
            self.archive['proof_selections'][label] = {
                'receipt': path, 'sha256': pins[path], 'selected_field': field}
            parent, leaf = field.split('.')
            for selected in self.selected.values():
                obj = {'proof_sha256': pins[path]}
                if 'scope' in receipt:
                    obj['scope'] = copy.deepcopy(receipt['scope'])
                selected.setdefault(parent, {})[leaf] = obj
                selected['evidence_sha256'][path] = pins[path]
        self.enterContext(patch.dict(replay.validator.RECEIPTS, pins))
        self.refresh_v4_fixture()
        return root

    def refresh_v4_fixture(self):
        self.archive['selected_profile_sha256'] = {
            name: exercise.sha256(exercise.canonical(selected)) for name, selected in self.selected.items()}
        for name, selected in self.selected.items():
            for report in (self.rerun, self.archive['qualification']):
                report['profiles'][name].update(exercise.selected_maps(selected, selected))

    def test_v4_catalog_requires_six_named_results_and_retained_observer(self):
        expected = {'native-reference-approval', 'retired-interval-coverage',
                    'client-reseed-scalar-continuity', 'packet-traffic-privacy',
                    'issued-responder-application', 'causal-ideal-submission'}
        self.assertEqual(set(replay.V4_FIELDS), expected)
        self.install_v4_fixture()
        with patch.object(replay.reference_offer_summaries, 'validate') as observer:
            counts = self.check()
            self.assertEqual(set(counts), {'original', 'framed'})
            self.assertTrue(observer.call_args.kwargs['require_retained'])
        catalog = self.archive['proof_selections']
        for slug in replay.V4_FIELDS:
            label = slug.replace('-', '_')
            entry = catalog.pop(label)
            with self.subTest(slug=slug), self.assertRaisesRegex(ValueError, 'v4 named proof ' + label):
                self.check()
            catalog['renamed_result'] = entry
            with self.assertRaisesRegex(ValueError, 'v4 named proof ' + label):
                self.check()
            catalog[label] = catalog.pop('renamed_result')

    def test_v4_catalog_rejects_substitutions_and_substituted_checkout_bytes(self):
        root = self.install_v4_fixture()
        catalog = self.archive['proof_selections']
        entry = catalog['retired_interval_coverage']
        other = catalog['issued_responder_application']
        for key in ('selected_field', 'receipt', 'sha256'):
            with self.subTest(key=key), patch.dict(entry, {key: other[key]}), self.assertRaisesRegex(
                    ValueError, 'v4 named proof retired_interval_coverage'):
                self.check()
        both = {'issued_responder_application': entry, 'retired_interval_coverage': other}
        with patch.dict(catalog, both), self.assertRaisesRegex(ValueError, 'v4 named proof'):
            self.check()
        (root / entry['receipt']).write_text('{}')
        with self.assertRaisesRegex(ValueError, 'v4 named proof retired_interval_coverage'):
            self.check()

    def test_v4_fixture_scope_applies_to_each_profile_after_reselection(self):
        self.install_v4_fixture()
        field = replay.V4_FIELDS['native-reference-approval']
        for name, selected in self.selected.items():
            scope = replay.reference_proof_summaries.selected_object(selected, field)['scope']
            for key, value in [('successful_native_approval', True), ('production_release', 0),
                               ('live_attestation_checked', True), ('local_signature_after_guest_challenge', False)]:
                with self.subTest(name=name, key=key), patch.dict(scope, {key: value}):
                    self.refresh_v4_fixture()
                    with self.assertRaisesRegex(ValueError, name + ' native reference approval'):
                        self.check()
        self.refresh_v4_fixture()
        with patch.dict(self.archive, {'production_release': True}), self.assertRaisesRegex(
                ValueError, 'v4 reference archive exceeds'):
            self.check()

    def test_v4_single_profile_drop_cannot_hide_in_refreshed_maps(self):
        self.install_v4_fixture()
        entry = self.archive['proof_selections']['packet_traffic_privacy']
        parent, key = entry['selected_field'].split('.')
        selected = self.selected['framed']
        selected[parent]['moved_traffic_result'] = selected[parent].pop(key)
        self.refresh_v4_fixture()
        with self.assertRaisesRegex(ValueError, 'framed archive entry packet_traffic_privacy'):
            self.check()

    def test_v5_requires_shared_additions_and_keeps_historical_schemas(self):
        self.install_v4_fixture()
        path, digest = 'proof/additional-leaf/evidence.json', 'd' * 64
        entry = {'receipt':path,'sha256':digest,'selected_field':'extra.result'}
        for profile in self.selected.values():
            profile['extra'] = {'result':{'proof_sha256':digest}}
            profile['evidence_sha256'][path] = digest
        self.refresh_v4_fixture()
        with patch.object(replay.reference_offer_summaries,'validate') as observer:
            for version in (1,2,3,4):
                self.archive['schema']=f'reference-application-qualification-v{version}'
                self.check()
                self.assertEqual(observer.call_args.kwargs['require_retained'],version>=3)
            self.archive['schema']='reference-application-qualification-v5'
            with self.assertRaisesRegex(ValueError, 'v5 proof catalog omits proof/additional-leaf'):
                self.check()
            self.archive['proof_selections']['human_selected_name']=entry
            self.assertEqual(set(self.check()),{'original','framed'})
            self.assertTrue(observer.call_args.kwargs['require_retained'])
            # Old fixed v4 names still matter even if a generic alias covers that triple.
            catalog=self.archive['proof_selections']
            catalog['native_fixture_alias']=catalog.pop('native_reference_approval')
            with self.assertRaisesRegex(ValueError,'v4 named proof native_reference_approval'):
                self.check()

    def test_v3_does_not_require_v4_constituents(self):
        self.archive['schema'] = 'reference-application-qualification-v3'
        self.refresh_v4_fixture()
        with patch.object(replay, 'ROOT', Path('/absent-v4-checkout')), patch.object(
                replay.reference_offer_summaries, 'validate') as observer:
            self.check()
            self.assertTrue(observer.call_args.kwargs['require_retained'])

    def install_peer_fixture(self):
        peer_raw = (replay.ROOT / replay.PEER_RECEIPT).read_bytes()
        reader_raw = (replay.ROOT / replay.READER_RECEIPT).read_bytes()
        peer, reader = json.loads(peer_raw), json.loads(reader_raw)
        self.archive['peer_half_close_exercise'] = {
            'receipt': replay.PEER_RECEIPT, 'sha256': exercise.sha256(peer_raw),
            'profiles': peer['profiles'], 'scope': peer['scope']}
        self.archive['retained_observer_reader'] = {
            'receipt': replay.READER_RECEIPT, 'sha256': exercise.sha256(reader_raw),
            **{k: reader[k] for k in ('parents_sha256', 'profiles', 'scope')}}

    def test_optional_peer_fixture_and_older_archives(self):
        self.archive['selected_profile_sha256'] = {
            name: exercise.sha256(exercise.canonical(selected)) for name, selected in self.selected.items()}
        for schema in ('reference-application-qualification-v1', 'reference-application-qualification-v2'):
            self.archive['schema'] = schema
            self.archive.pop('peer_half_close_exercise', None)
            self.archive.pop('retained_observer_reader', None)
            with patch.object(replay, 'ROOT', Path('/unavailable-before-fixture-existed')):
                counts = self.check()
            self.install_peer_fixture()
            self.assertEqual(self.check(), counts)

    def test_rejects_changed_peer_or_parent_projection(self):
        self.install_peer_fixture()
        peer = self.archive['peer_half_close_exercise']
        reader = self.archive['retained_observer_reader']
        for item, key, altered in [
                (peer, 'sha256', '0' * 64), (peer, 'receipt', replay.READER_RECEIPT),
                (peer, 'production_release', True), (peer['scope'], 'deployment_probability', 0),
                (peer['scope'], 'live_attestation_checked', True),
                (peer['scope'], 'production_capture_records_peer_shutdown', True),
                (peer['profiles'], 'framed', peer['profiles']['original']),
                (peer['profiles']['original'], 'observer_rdhup', 1),
                (reader, 'receipt', replay.PEER_RECEIPT), (reader, 'sha256', '0' * 64),
                (reader['scope'], 'half_close_observed', True), (self.archive, 'production_release', True)]:
            with self.subTest(key=key, altered=altered), patch.dict(item, {key: altered}):
                with self.assertRaisesRegex(ValueError, 'peer half-close|retained-reader'):
                    self.check()
        del self.archive['retained_observer_reader']
        with self.assertRaisesRegex(ValueError, 'retained-reader'):
            self.check()

    def test_checks_actual_parent_bytes_link_and_peer_scope(self):
        self.install_peer_fixture()
        archived = self.archive['peer_half_close_exercise']
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for receipt in (replay.PEER_RECEIPT, replay.READER_RECEIPT):
                target = root / receipt
                target.parent.mkdir(parents=True)
                target.write_bytes((replay.ROOT / receipt).read_bytes())
            with patch.object(replay, 'ROOT', root):
                reader = root / replay.READER_RECEIPT
                raw = reader.read_bytes()
                reader.write_bytes(raw + b' ')
                with self.assertRaisesRegex(ValueError, 'different retained-reader parent'):
                    self.check()
                reader.write_bytes(raw)
                path = root / replay.PEER_RECEIPT
                original = json.loads(path.read_bytes())
                for field, key, value, error in [
                        ('parents_sha256', replay.READER_RECEIPT, '0' * 64, 'different retained-reader parent'),
                        ('scope', 'operator_authorized_session', True, 'loopback fixture scope')]:
                    peer = copy.deepcopy(original)
                    peer[field][key] = value
                    new_raw = exercise.canonical(peer)
                    path.write_bytes(new_raw)
                    with self.subTest(field=field), patch.dict(archived, {
                            'sha256': exercise.sha256(new_raw), 'scope': peer['scope']}):
                        with self.assertRaisesRegex(ValueError, error):
                            self.check()

    def install_retired_handoff(self):
        # Exercise the real frozen receipt and measured record in the minimal two-profile selector.
        path = replay.validator.RETIRED_EPOCH_HANDOFF
        published = json.loads((replay.ROOT / 'assurance/evidence/reference-release-profiles.json').read_bytes())
        self.archive['retired_epoch_handoff'] = published['retired_epoch_handoff']
        for name, selected in self.selected.items():
            recorded = published['qualification']['profiles'][name]
            measured = self.rerun['profiles'][name]
            for key in ('service', 'boot_components', 'measured_pid1', 'measured_worker_exit'):
                measured[key] = recorded[key]
            # This fixture models the selection before interleaved custody was added.
            measured['measured_worker_exit'].pop('conditional_interleaved_epoch_custody', None)
            handoff = measured['measured_worker_exit']['conditional_epoch_handoff'].copy()
            handoff['proof_sha256'] = handoff.pop('epoch_handoff_proof_sha256')
            selected['evidence_sha256'][path] = handoff['proof_sha256']
            selected['service_sha256'] = measured['service']['sha256']
            selected['eif_bootstrap_profile']['components'] = measured['boot_components']
            selected['ordinary_worker_teardown'] = {'conditional_retired_epoch_handoff': handoff}
            measured.update(exercise.selected_maps(selected, selected))
        self.archive['qualification'] = copy.deepcopy(self.rerun)

    def test_binds_complete_retired_handoff_summary_when_selected(self):
        self.install_retired_handoff()
        self.check()
        summary = self.archive['retired_epoch_handoff']
        for item, field, value in [(summary['scope'], 'physical_erasure', True),
                                   (summary['scope'], 'observed_cancellation_or_reallocation', True),
                                   (summary['scope'], 'deployment_safe_reassignment', 0),
                                   (summary['scope'], 'requires_all_alias_model_premises', False),
                                   (summary['vectors']['framed'], 'accepted', 1),
                                   (summary, 'operator_approved', True)]:
            with self.subTest(field=field), patch.dict(item, {field: value}):
                with self.assertRaisesRegex(ValueError, 'archived retired handoff'):
                    self.check()
        del self.archive['retired_epoch_handoff']
        with self.assertRaisesRegex(ValueError, 'archived retired handoff'):
            self.check()

    def test_binds_conditional_handoff_to_measured_profile_and_checkout(self):
        self.install_retired_handoff()
        for name in self.rerun['profiles']:
            measured = self.rerun['profiles'][name]['measured_worker_exit']
            previous = self.archive['qualification']['profiles'][name]['measured_worker_exit']
            other = 'framed' if name == 'original' else 'original'
            changes = [('signed_service', self.rerun['profiles'][other]['service']),
                       ('kernel', {'sha256': '0' * 64, 'bytes': 1}), ('worker_exit_observed', True),
                       ('physical_disposal', True), ('conditional_epoch_handoff', None)]
            for key, value in changes:
                # Changing both presentations defeats a bare archive-versus-rerun equality check.
                with self.subTest(name=name, field=key), patch.dict(measured, {key: value}), patch.dict(previous, {key: value}):
                    with self.assertRaisesRegex(ValueError, name + ' retired handoff'):
                        self.check()
            with patch.dict(measured['conditional_epoch_handoff'], physical_erasure=0), \
                 patch.dict(previous['conditional_epoch_handoff'], physical_erasure=0):
                with self.assertRaisesRegex(ValueError, name + ' retired handoff'):
                    self.check()
        old = self.archive['qualification']['profiles']['original']['measured_worker_exit']['conditional_epoch_handoff']
        with patch.dict(old, physical_erasure=0):
            with self.assertRaisesRegex(ValueError, 'measured artifact or proof report differs'):
                self.check()
        with tempfile.TemporaryDirectory() as tmp, patch.object(replay, 'ROOT', Path(tmp)):
            path = Path(tmp) / replay.validator.RETIRED_EPOCH_HANDOFF
            path.parent.mkdir(parents=True)
            path.write_bytes(b'{}')
            with self.assertRaisesRegex(ValueError, 'proof digest differs'):
                self.check()

    def test_earlier_worker_exit_without_handoff_needs_no_new_receipt(self):
        for name in self.rerun['profiles']:
            for report in (self.rerun, self.archive['qualification']):
                report['profiles'][name]['measured_worker_exit'] = {'worker_exit_observed': False}
        self.archive['selected_profile_sha256'] = {
            name: exercise.sha256(exercise.canonical(selected)) for name, selected in self.selected.items()}
        with patch.object(replay, 'ROOT', Path('/unavailable-before-handoff-existed')):
            for schema in ('reference-application-qualification-v1', 'reference-application-qualification-v2'):
                with self.subTest(schema=schema), patch.dict(self.archive, schema=schema):
                    self.check()

    def test_rejects_changed_measurements(self):
        self.rerun['profiles']['framed']['pcrs'] = self.rerun['profiles']['original']['pcrs']
        with self.assertRaisesRegex(ValueError, 'differs from archive'):
            self.check()

    def test_rejects_relabelled_receipt_or_false_production_claim(self):
        self.archive['proof_selections']['example']['selected_field'] = 'other'
        with self.assertRaisesRegex(ValueError, 'entry example'):
            self.check()
        self.rerun['live_attestation_checked'] = True
        with self.assertRaisesRegex(ValueError, 'live_attestation_checked'):
            self.check()

    def install_current_worker(self):
        self.install_retired_handoff()
        path = replay.validator.INTERLEAVED_EPOCH_CUSTODY
        for name, selected in self.selected.items():
            current = replay.validator.selected_profile(name)
            teardown = current['ordinary_worker_teardown']
            selected['ordinary_worker_teardown'] = teardown
            selected['evidence_sha256'][path] = current['evidence_sha256'][path]
            measured = self.rerun['profiles'][name]
            inputs = {'bootstrap_components': measured['boot_components'],
                      'customer_ramdisk_files': {'rootfs/service': measured['service']}}
            measured['measured_worker_exit'] = replay.validator.matched_worker_exit(
                teardown, inputs, measured['service'])
            measured.update(exercise.selected_maps(selected, selected))
        self.archive['qualification'] = copy.deepcopy(self.rerun)

    def test_complete_measured_worker_rejects_coordinated_changes(self):
        self.install_current_worker()
        self.check()
        for name in self.rerun['profiles']:
            original = self.rerun['profiles'][name]['measured_worker_exit']
            custody = 'conditional_interleaved_epoch_custody'
            remove = object()
            for path, value in [((custody, 'physical_erasure'), True),
                                (('conditional_cpu_switch', 'safe_reuse_proved'), True),
                                (('requires_stack_vma_in_same_mm',), remove),
                                (('unconditional_disposal',), True),
                                ((custody, 'deployed_worker_history_observed'), 0)]:
                with self.subTest(name=name, path=path):
                    changed = copy.deepcopy(original)
                    target = changed
                    for key in path[:-1]:
                        target = target[key]
                    if value is remove:
                        del target[path[-1]]
                    else:
                        target[path[-1]] = value
                    both = {'measured_worker_exit': changed}
                    with patch.dict(self.rerun['profiles'][name], both), \
                         patch.dict(self.archive['qualification']['profiles'][name], both):
                        with self.assertRaisesRegex(ValueError, name + ' measured worker exit'):
                            self.check()

    def test_older_selection_cannot_claim_interleaved_custody(self):
        self.install_retired_handoff()
        self.check()
        for report in (self.rerun, self.archive['qualification']):
            report['profiles']['original']['measured_worker_exit']['conditional_interleaved_epoch_custody'] = {}
        with self.assertRaisesRegex(ValueError, 'original measured worker exit'):
            self.check()

    def test_custody_selection_needs_both_teardown_and_pinned_evidence(self):
        self.install_current_worker()
        selected = self.selected['original']
        measured = self.rerun['profiles']['original']
        with patch.dict(selected['evidence_sha256'], {replay.validator.INTERLEAVED_EPOCH_CUSTODY: '0' * 64}):
            with self.assertRaisesRegex(ValueError, 'lacks the selected custody proof'):
                replay.validate_measured_worker('original', measured, selected)
        del selected['ordinary_worker_teardown']['conditional_interleaved_epoch_custody']
        with self.assertRaisesRegex(ValueError, 'lacks the selected custody proof'):
            replay.validate_measured_worker('original', measured, selected)

    def test_rejects_new_proof_without_an_archived_map(self):
        self.selected['original']['added'] = {'proof_sha256': '0' * 64}
        with self.assertRaisesRegex(ValueError, 'map differs from checkout'):
            self.check()
