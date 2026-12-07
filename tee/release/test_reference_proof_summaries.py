import copy
from fractions import Fraction
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

import check_reference_selection as replay
import exercise_reference_releases as exercise
import reference_proof_summaries as summaries


class FrozenSummaryTests(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.published = json.loads((replay.ROOT / 'assurance/evidence/reference-release-profiles.json').read_bytes())
        cls.selections = {name: replay.validator.selected_profile(name) for name in ('original', 'framed')}

    def setUp(self):
        self.archive = copy.deepcopy(self.published)
        # This fixture deliberately removes the v4 catalog to isolate the earlier summaries.
        self.archive['schema'] = 'reference-application-qualification-v3'
        self.rerun = copy.deepcopy(self.archive['qualification'])
        self.selected = copy.deepcopy(self.selections)
        # The check uses the checkout's actual candidates. Isolate the six summaries
        # so a later release can add other selected fields without changing this fixture.
        entries = (summaries.RANK, summaries.FLIGHT, summaries.ENROLL, summaries.RESEED,
                   summaries.APPROVAL, summaries.SLOTS, summaries.TESTER)
        self.archive['proof_selections'] = {ref.label: self.archive['proof_selections'][ref.label] for ref in entries}
        self.archive.pop('retired_epoch_handoff', None)
        for name, selected in self.selected.items():
            selected.pop('ordinary_worker_teardown')
            for receipt in (replay.HANDOFF_RECEIPT, replay.CUSTODY_RECEIPT):
                del selected['evidence_sha256'][receipt]
            self.rerun['profiles'][name].pop('measured_worker_exit')
        self.refresh()

    def refresh(self):
        for name, selected in self.selected.items():
            self.archive['selected_profile_sha256'][name] = exercise.sha256(exercise.canonical(selected))
            self.rerun['profiles'][name].update(exercise.selected_maps(selected, selected))
        self.archive['qualification'] = copy.deepcopy(self.rerun)

    def check(self):
        return replay.check(self.archive, self.rerun, self.selected.__getitem__)

    def test_published_projections_and_mutated_claims(self):
        self.check()
        a = self.archive
        flight = next(iter(a['generated_responder_flight']['fixture_comparisons'].values()))
        mutations = [(a['public_rank_initialization'], 'uniform_strict_bits', 99),
                     (flight, 'first_charged', flight['first_charged'] + 1),
                     (a['joint_responder_enrollment'], 'positive_rank_refusals', False),
                     (a['native_reseed_exercise']['scope'], 'proves_ideal_seed_freshness', True),
                     (a['native_reseed_exercise'], 'parent_output_bytes', 48),
                     (a['approval_statement_reuse'], 'joint_time_definitions_sha256', 'a' * 64),
                     (a['approval_statement_reuse']['signing_slots'], 'parent_sha256', 'b' * 64),
                     (a['exposed_tester_work_example']['signed_times'][0], 'upper', 202),
                     (a['exposed_tester_work_example']['coordinate_bounds'], 'mac', 39047)]
        for item, key, value in mutations:
            with self.subTest(key=key), patch.dict(item, {key: value}), self.assertRaisesRegex(ValueError, 'archived'):
                self.check()

    def test_price_rejects_a_self_consistent_but_different_budget(self):
        budget = self.archive['exposed_tester_work_example']['illustrative_budget']
        base = self.archive['metered_fixture']
        # Price a different known contribution and adjust *all* downstream fractions together.
        delta = Fraction(1, 2**255)
        subtotal = Fraction(budget['guarded_ideal_subtotal']) - delta
        rest = Fraction(1, 2**80) - subtotal
        base['conditional_known_subtotal'] = str(Fraction(base['conditional_known_subtotal']) - delta)
        budget.update(guarded_ideal_subtotal=str(subtotal), remaining_all_terms=str(rest),
                      equal_per_tester_if_all_other_unpriced_terms_zero=str(rest / budget['total_integrity_weight']))
        with self.assertRaisesRegex(ValueError, 'tester metered fixture'):
            self.check()

    def test_price_requires_total_weight_and_no_deployment_rate(self):
        budget = self.archive['exposed_tester_work_example']['illustrative_budget']
        rest = Fraction(budget['remaining_all_terms'])
        for changes in [{'total_integrity_weight': 18, 'equal_per_tester_if_all_other_unpriced_terms_zero': str(rest/18)},
                        {'target': '2^-79'}, {'deployment_advantage': 0}]:
            with self.subTest(changes=changes), patch.dict(budget, changes), self.assertRaisesRegex(ValueError, 'archived exposed_tester'):
                self.check()

    def test_changed_profile_identity_even_with_coordinated_reselection_and_rerun(self):
        # Exchange both service identities throughout the two independently presented reports.
        for name, other in [('framed', 'original'), ('original', 'framed')]:
            selected = self.selected[name]
            service = self.published['qualification']['profiles'][other]['service']
            self.rerun['profiles'][name]['service'] = service
            selected['service_sha256'] = service['sha256']
            for ref in (summaries.RANK, summaries.FLIGHT, summaries.ENROLL):
                summaries.selected_object(selected, ref.field)['selected_service_sha256'] = service['sha256']
        self.refresh()
        with self.assertRaisesRegex(ValueError, 'selected image'):
            self.check()

    def test_changed_parents_and_catalog_path(self):
        digest = 'b' * 64
        ref = summaries.RANK
        # An authentic but unrelated entry must not stand in for the selected proof.
        catalog = self.archive['proof_selections']
        with patch.dict(catalog, {ref.label: catalog[summaries.FLIGHT.label]}), self.assertRaisesRegex(ValueError, 'proof selection'):
            self.check()
        framed = self.selected['framed']
        parent = 'proof/packet-resource-frontier/evidence.json'
        framed['evidence_sha256'][parent] = digest
        self.refresh()
        with self.assertRaisesRegex(ValueError, 'framed.*parent differs'):
            self.check()

    def test_deleting_a_summary_and_its_catalog_label_does_not_hide_selection(self):
        for key, ref in [('public_rank_initialization', summaries.RANK), ('generated_responder_flight', summaries.FLIGHT),
                         ('joint_responder_enrollment', summaries.ENROLL), ('native_reseed_exercise', summaries.RESEED),
                         ('approval_statement_reuse', summaries.APPROVAL), ('exposed_tester_work_example', summaries.TESTER)]:
            with self.subTest(summary=key):
                summary = self.archive.pop(key)
                with self.assertRaisesRegex(ValueError, 'archived ' + key):
                    self.check()
                entry = self.archive['proof_selections'].pop(ref.label)
                with self.assertRaisesRegex(ValueError, 'proof selection'):
                    self.check()
                self.archive[key] = summary
                self.archive['proof_selections'][ref.label] = entry

    def test_summary_cannot_be_asserted_for_only_one_profile(self):
        ref = summaries.RESEED
        framed = self.selected['framed']
        del framed['client_signature_verification']['native_ctr_reseed_transition']
        del framed['evidence_sha256'][ref.receipt]
        self.refresh()
        with self.assertRaisesRegex(ValueError, 'framed.*proof selection'):
            self.check()

    def test_null_summary_on_unselected_legacy_profile_does_not_read_files(self):
        with self.assertRaisesRegex(ValueError, 'positive_mass_simulator_rank proof selection'):
            summaries.validate({'public_rank_initialization': None, 'proof_selections': {}},
                               'framed', {}, {'evidence_sha256': {}}, Path('/unavailable-at-this-revision'), {})

    def test_checkout_receipt_must_match_both_selected_and_trusted_digest(self):
        # Focus on a single selected article. The file is deliberately valid JSON.
        ref = summaries.RESEED
        selected = self.selected['original']
        obj = summaries.selected_object(selected, ref.field)
        isolated = {'evidence_sha256': {ref.receipt: obj['proof_sha256']},
                    'client_signature_verification': {'native_ctr_reseed_transition': obj}}
        archive = {'native_reseed_exercise': self.archive['native_reseed_exercise'],
                   'proof_selections': {ref.label: self.archive['proof_selections'][ref.label]}}
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / ref.receipt
            path.parent.mkdir(parents=True)
            path.write_text('{}')
            with self.assertRaisesRegex(ValueError, 'receipt digest differs'):
                summaries.validate(archive, 'original', self.rerun['profiles']['original'], isolated,
                                   Path(tmp), replay.validator.RECEIPTS)

    def test_packet_game_cannot_be_replaced_by_approval_game(self):
        approval_path = replay.ROOT / summaries.APPROVAL.receipt
        approval_model = json.loads(approval_path.read_bytes())['cryptoverif']['model_sha256']
        self.archive['signed_packet_process_sha256'] = approval_model
        for selected in self.selected.values():
            summaries.selected_object(selected, summaries.RANK.field)['packet_game_sha256'] = approval_model
            summaries.selected_object(selected, summaries.TESTER.field)['selected_game_sha256'] = approval_model
        self.refresh()
        with self.assertRaisesRegex(ValueError, 'packet game differs'):
            self.check()
