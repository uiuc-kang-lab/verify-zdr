"""Link conditional reference proofs to the addressed archived response data."""
import json
import unittest
from unittest.mock import patch

import gate
import validate_application_release as q


class ConditionalApplicationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        paths = (q.MEASURED_APPLICATION, q.MEASURED_CONTINUATION, q.PACKET_MATH, q.PACKET_RISK, q.LENGTH_DUMMY,
                 q.EXPONENT_LAW,
                 q.INDEPENDENT_KEY,
                 q.NATIVE_PAIR_COUNT,
                 q.CONSTRUCTOR,
                 q.RETAINED_DRIVER,
                 q.PUBLIC_BOOTSTRAP,
                 q.REACHED_APPLICATION,
                 q.ISSUER_ORIGIN,
                 q.APPROVAL_GAME,
                 q.HASH_CARRIER,
                 q.MULTI_SETUP, q.ISSUANCE_REFINEMENT, q.ISSUANCE_COUPLING, q.CAUSAL_ISSUER_SAMPLER,
                 q.SEQUENTIAL_APPLICATION,
                 q.PACKET_RUNTIME,
                 q.SEQUENTIAL_QUERY,
                 q.SEQUENTIAL_CALCULATOR,
                 q.LINUX_CLIENT_ENTROPY,
                 q.LINUX_CLIENT_SAMPLING,
                 q.CLIENT_EXPOSURE,
                 q.TYPED_SETUP_REPLY,
                 q.SETUP_POPULATION, q.APPLICATION_RISK, q.APPLICATION_REPLAY, q.MEASURED_OVERLAP,
                 q.REPRESENTED_SETUP, q.REPRESENTED_REPLAY, q.RECORDED_ACQUISITION, q.PUBLIC_ACQUISITION_REPLAY,
                 q.POLICY_MIXTURE, q.RECORDED_POLICY_MIXTURE,
                 q.INCREMENTAL_STOP, q.INCREMENTAL_OBSERVER_BUDGET,
                 q.STOP_OBSERVER_COST,
                 q.CENSORED_NATIVE_REPLAY,
                 q.STOPPED_PUBLIC_OBSERVER,
                 q.NATIVE_RELAY, q.OBSERVER_ENVIRONMENT,
                 q.CENSORED_APPLICATION,
                 q.ATTEMPT_OBSERVER_BRIDGE,
                 q.ATTEMPT_EVENT_FORMAT, q.ATTEMPT_EVENT_APPLICATION,
                 q.CLOSED_PUBLIC_APPLICATION, q.CLOSED_PUBLIC_REPLAY,
                 q.INITIAL_SEED_APPLICATION,
                 q.PUBLIC_OBSERVER_PROJECTION,
                 q.PACKET_CONTEXT,
                 q.GLOBAL_PACKET,
                 q.CONDITIONED_PACKET,
                 q.PACKET_ENVIRONMENT, q.MIDDLE_PACKET,
                 q.COMMITTED_HEADER, q.ENROLLED_CALLBACK, q.ADDRESSED_CALLBACK, q.CALLBACK_PRIVATE_LOSS, q.POLL_OBSERVATIONS,
                 q.JOINT_BUDGET, q.ROBUST_HEADER, q.HEADER_OVERLAP, q.HEADER_GROUPS, q.HEADER_ROUND, q.HEADER_DEADLINE, q.PUBLIC_HEADER,
                 q.CAUSAL_ROUND, q.TRIAL_SAMPLING, q.RECORDED_PRODUCER, q.MODEL_ANSWER, q.PRODUCER_STATUS,
                 q.POLL_BUDGET, q.APPLICATION, q.PAIRED_PEERS, q.PAIRED_MODEL, q.CLIENT_HANDOFF, q.QWEN)
        cls.proofs = {p: json.loads((gate.ROOT / p).read_bytes()) for p in paths}
        model = cls.proofs[q.QWEN]
        native = cls.proofs[q.PAIRED_PEERS]
        cls.paired = {p: q.selected_paired_sessions(p, service, native['client_sha256'], model, cls.proofs)
                      for p, service in native['service_sha256'].items()}

    def test_archived_roles_and_shared_reference(self):
        for profile, role in (('original', 'calibration'), ('framed', 'held_out')):
            selected = q.selected_conditional_evidence(profile, self.paired[profile], self.proofs)
            self.assertEqual(selected['service_elf_sha256'], self.proofs[q.PAIRED_MODEL]['service_sha256'][profile])
            header = selected['committed_header']
            self.assertEqual(header['role'], role)
            self.assertEqual(header['held_out_result'], {'commitment_hex': '0000001a', 'runs': 2,
                             'matching_first_transfers': 2, 'matching_complete_headers': 1})
            self.assertEqual(header['archives']['honest']['header_hex'], '0000001a')
            self.assertEqual(header['archives']['model-answer']['header_hex'], '00000024')
            for run in header['archives'].values():
                self.assertEqual(run['relay_header_write_sizes'], [3, 1])
            self.assertEqual(selected['conditional_round_budget']['deadline_receipt_sha256'], q.RECEIPTS[q.HEADER_DEADLINE])
            group = selected['public_group_budget']
            self.assertEqual(group['receipt_sha256'], q.RECEIPTS[q.HEADER_GROUPS])
            self.assertEqual(group['round_receipt_sha256'], q.RECEIPTS[q.HEADER_ROUND])
            self.assertFalse(group['deployment_law_verified'])
            coverage = selected['partial_header_coverage']['two_schedule_coverage']
            for event in ('first_accepted_chunk', 'complete_header'):
                self.assertEqual(coverage[event]['honest_schedule_only']['tv_upper_numerator'], 2)
                self.assertEqual(coverage[event]['both_schedules']['tv_upper_numerator'], 0)
                self.assertEqual(coverage[event]['both_schedules']['denominator'], 4)
            caps = selected['robust_header_budget']['two_schedule_miss_bounds']
            self.assertEqual(caps['first_accepted_chunk'],
                             {'reference_hits': 2, 'held_out_misses': 0,
                              'miss_upper': {'honest_schedule_only': 1, 'both_schedules': 0}})
            self.assertEqual(caps['complete_header'],
                             {'reference_hits': 1, 'held_out_misses': 1,
                              'miss_upper': {'honest_schedule_only': 2, 'both_schedules': 1}})
            addressed = selected['addressed_callback']
            self.assertEqual(addressed['receipt_sha256'], q.RECEIPTS[q.ADDRESSED_CALLBACK])
            self.assertEqual(addressed['poll_replay_service_elf_sha256'], self.paired['framed']['service_elf_sha256'])
            self.assertEqual(addressed['poll_replay_uses_selected_service'], profile == 'framed')
            self.assertFalse(addressed['deployment_schedule_verified'])
            self.assertEqual(selected['private_callback_budget']['addressed_callback_sha256'], addressed['receipt_sha256'])
            joint = selected['joint_application_budget']
            self.assertEqual(joint['public_header_sha256'], selected['robust_header_budget']['receipt_sha256'])
            self.assertEqual(joint['private_callback_sha256'], selected['private_callback_budget']['receipt_sha256'])
            self.assertFalse(joint['deployment_bound_verified'])
            measured = selected['measured_application_budget']
            self.assertEqual(measured['continuation_sha256'], q.RECEIPTS[q.MEASURED_CONTINUATION])
            self.assertEqual(measured['joint_application_sha256'], joint['receipt_sha256'])
            self.assertFalse(measured['device_law_verified'])
            reduction = selected['packet_reduction']
            self.assertEqual(reduction['packet_bound_sha256'], selected['packet_game_bound']['receipt_sha256'])
            self.assertEqual(reduction['joint_application_sha256'], joint['receipt_sha256'])
            self.assertFalse(reduction['deployment_game_verified'])
            combined = selected['conditioned_packet_application']
            self.assertEqual(combined['measured_application_sha256'], measured['receipt_sha256'])
            self.assertEqual(combined['packet_reduction_sha256'], reduction['receipt_sha256'])
            self.assertFalse(combined['conditional_challenger_verified'])
            global_game = selected['unconditioned_packet_application']
            self.assertEqual(global_game['measured_application_sha256'], measured['receipt_sha256'])
            self.assertEqual(global_game['packet_reduction_sha256'], reduction['receipt_sha256'])
            self.assertFalse(global_game['global_challenger_verified'])
            bootstrap = selected['packet_bootstrap']
            self.assertTrue(bootstrap['issuer_query_refinement']['query_computable_before_issuer_feedback'])
            self.assertFalse(bootstrap['issuer_query_refinement']['deployment_issuance_law_verified'])
            self.assertEqual(bootstrap['game_sha256'], selected['packet_game_bound']['game_sha256'])
            setup = bootstrap['public_setup']
            self.assertEqual(setup['context_origin_sha256'], q.RECEIPTS[q.PACKET_CONTEXT])
            self.assertEqual(setup['packet_reduction_sha256'], reduction['receipt_sha256'])
            self.assertFalse(setup['live_issuer_verified'])
            reached = bootstrap['reached_application']
            self.assertEqual(reached['public_setup_sha256'], setup['receipt_sha256'])
            self.assertEqual(reached['retained_scheduler_sha256'], bootstrap['retained_scheduler']['receipt_sha256'])
            self.assertFalse(reached['joint_deployment_laws_verified'])
            approval = bootstrap['client_approval_origin']
            self.assertEqual(approval['public_setup_sha256'], setup['receipt_sha256'])
            self.assertEqual(approval['joint_alarm_bound'], self.proofs[q.APPROVAL_GAME]['verified']['game']['joint_loss_model']['bound'])
            self.assertFalse(approval['deployment_issuance_verified'])
            multi = bootstrap['multi_context_setup']
            self.assertEqual(multi['public_setup_sha256'], setup['receipt_sha256'])
            self.assertEqual(multi['retained_scheduler_sha256'], bootstrap['retained_scheduler']['receipt_sha256'])
            self.assertFalse(multi['deployment_setup_verified'])
            sequence = bootstrap['sequential_application']
            self.assertEqual(sequence['multi_context_setup_sha256'], multi['receipt_sha256'])
            self.assertEqual(sequence['reached_application_sha256'], reached['receipt_sha256'])
            self.assertFalse(sequence['joint_deployment_laws_verified'])
            budget = bootstrap['sequential_query_budget']
            self.assertEqual(budget['sequential_application_sha256'], sequence['receipt_sha256'])
            self.assertEqual(budget['runtime_sha256'], q.RECEIPTS[q.PACKET_RUNTIME])
            self.assertFalse(budget['deployment_program_cost_verified'])
            exposure = bootstrap['trusted_challenge_exposure']
            self.assertEqual(exposure['issuer_origin_sha256'], approval['receipt_sha256'])
            self.assertEqual(exposure['client_elf_sha256'], self.paired[profile]['client_elf_sha256'])
            self.assertFalse(exposure['deployment_entropy_verified'])
            typed = bootstrap['typed_setup_replies']
            self.assertEqual(typed['sequential_application_sha256'], sequence['receipt_sha256'])
            self.assertFalse(typed['public_atom_encoding_verified'])
            coupling = bootstrap['setup_population_coupling']
            self.assertEqual(coupling['query_budget_sha256'], budget['receipt_sha256'])
            self.assertFalse(coupling['deployment_transition_laws_verified'])
            self.assertEqual(coupling['finite_evaluator_sha256'], q.RECEIPTS[q.APPLICATION_REPLAY])
            self.assertEqual(coupling['measured_history_overlap_sha256'], q.RECEIPTS[q.MEASURED_OVERLAP])
            self.assertEqual(coupling['represented_setup_sha256'], q.RECEIPTS[q.REPRESENTED_SETUP])
            self.assertEqual(coupling['represented_tables_sha256'], q.RECEIPTS[q.REPRESENTED_REPLAY])
            self.assertEqual(coupling['public_acquisition_sha256'], q.RECEIPTS[q.RECORDED_ACQUISITION])
            self.assertEqual(coupling['policy_mixture_sha256'], q.RECEIPTS[q.POLICY_MIXTURE])
            self.assertEqual(coupling['one_pass_stop_sha256'], q.RECEIPTS[q.INCREMENTAL_STOP])
            self.assertEqual(coupling['one_pass_sequential_budget_sha256'], q.RECEIPTS[q.INCREMENTAL_OBSERVER_BUDGET])
            self.assertEqual(coupling['stop_observer_cost_sha256'], q.RECEIPTS[q.STOP_OBSERVER_COST])
            self.assertEqual(coupling['censored_native_replay_sha256'], q.RECEIPTS[q.CENSORED_NATIVE_REPLAY])
            self.assertEqual(coupling['stopped_public_observer_sha256'], q.RECEIPTS[q.STOPPED_PUBLIC_OBSERVER])
            self.assertEqual(coupling['censored_application_sha256'], q.RECEIPTS[q.CENSORED_APPLICATION])
            self.assertEqual(coupling['attempt_observer_bridge_sha256'], q.RECEIPTS[q.ATTEMPT_OBSERVER_BRIDGE])
            self.assertEqual(coupling['attempt_event_format_sha256'], q.RECEIPTS[q.ATTEMPT_EVENT_FORMAT])
            self.assertEqual(coupling['attempt_event_application_sha256'], q.RECEIPTS[q.ATTEMPT_EVENT_APPLICATION])
            self.assertEqual(coupling['closed_public_application_sha256'], q.RECEIPTS[q.CLOSED_PUBLIC_APPLICATION])
            self.assertEqual(coupling['closed_public_replay_sha256'], q.RECEIPTS[q.CLOSED_PUBLIC_REPLAY])
            self.assertEqual(coupling['initial_seed_application_sha256'], q.RECEIPTS[q.INITIAL_SEED_APPLICATION])
            self.assertEqual(coupling['public_observer_projection_sha256'], q.RECEIPTS[q.PUBLIC_OBSERVER_PROJECTION])
            self.assertEqual(coupling['recorded_policy_mixture_sha256'], q.RECEIPTS[q.RECORDED_POLICY_MIXTURE])
            retained = bootstrap['retained_scheduler']
            self.assertEqual(retained['full_prefix_sha256'], global_game['receipt_sha256'])
            self.assertEqual(retained['receipt_sha256'], q.RECEIPTS[q.RETAINED_DRIVER])
            independent = bootstrap['independent_key_match']
            self.assertEqual(independent['native_reference_is_selected_service'], profile == 'original')
            self.assertFalse(independent['deployment_entropy_verified'])
            self.assertEqual(bootstrap['context_origin_sha256'], q.RECEIPTS[q.PACKET_CONTEXT])
            self.assertEqual(selected['packet_game_bound']['game_sha256'], self.proofs[q.LENGTH_DUMMY]['packet']['game_sha256'])
            runtime = selected['packet_game_bound']['runtime_envelope']
            self.assertEqual(runtime['aliases'], 35)
            self.assertFalse(runtime['deployment_timings_verified'])
            carrier = selected['packet_game_bound']['hash_output_carrier']
            self.assertEqual(carrier['cardinality'], 2**256)
            self.assertEqual(carrier['signed_term']['count'], '#c_config_initiator')
            scalar = selected['packet_game_bound']['exponent_collisions']
            self.assertEqual(scalar['conditional_upper'], {name: f'1/{2**251}' for name in ('Pcoll1rand', 'Pcoll2rand')})
            self.assertFalse(scalar['deployment_entropy_verified'])
            self.assertFalse(selected['packet_game_bound']['deployment_estimate_verified'])

    def test_repinned_reference_cannot_cross_roles_inputs_or_artifacts(self):
        evidence = self.proofs
        header = evidence[q.COMMITTED_HEADER]
        enrolled = evidence[q.ENROLLED_CALLBACK]
        raw = 'tee/producer/src/lib.rs'
        guard = 'enrolled_callback_port.rs'
        public_law = 'proof/ideal-attestation/header_deadline_profile.rs'
        paired = self.paired['original']
        bad = 'bd' * 32
        changes = (
            (header['public_wire_replay'], 'calibration_service', 'framed', 'held-out service roles'),
            (header['public_wire_replay'], 'verified_output',
             ['zero-byte-prefix commitments 0000001a 0000001a', 'matched 2/2 first relay header pieces and 2/2 completed headers'],
             'held-out relay bytes'),
            (header['inputs_sha256'], q.PAIRED_PEERS, q.RECEIPTS[q.PAIRED_MODEL], 'different paired receipt'),
            (header['inputs_sha256'], q.PAIRED_MODEL, q.RECEIPTS[q.PAIRED_PEERS], 'different paired receipt'),
            (evidence[q.PAIRED_MODEL], 'client_sha256', bad, 'different paired receipt'),
            (paired, 'service_elf_sha256', self.paired['framed']['service_elf_sha256'], 'different paired receipt'),
            (enrolled['erased'], 'checkpoint_sha256', bad, 'different checkpoint'),
            (evidence[q.MODEL_ANSWER]['erased'], 'selected_sha256', bad, 'different checkpoint'),
            (enrolled['parents_sha256'], q.RECORDED_PRODUCER, q.RECEIPTS[q.PRODUCER_STATUS], 'prerequisite receipts'),
            (evidence[q.HEADER_ROUND]['parents_sha256'], q.HEADER_DEADLINE, q.RECEIPTS[q.COMMITTED_HEADER],
             'prerequisite receipts'),
            (evidence[q.HEADER_GROUPS]['parents_sha256'], q.HEADER_ROUND, q.RECEIPTS[q.COMMITTED_HEADER],
             'prerequisite receipts'),
            (evidence[q.HEADER_GROUPS]['inputs_sha256'], 'proof/ideal-attestation/header_round_loss.rs', bad,
             'disagree on source'),
            (evidence[q.HEADER_OVERLAP]['parents_sha256'], q.HEADER_GROUPS, q.RECEIPTS[q.COMMITTED_HEADER],
             'prerequisite receipts'),
            (evidence[q.HEADER_OVERLAP]['two_schedule_coverage']['complete_header']['honest_schedule_only'],
             'tv_upper_numerator', 0, 'archived public chunks'),
            (evidence[q.ROBUST_HEADER]['parents_sha256'], q.HEADER_OVERLAP, q.RECEIPTS[q.HEADER_GROUPS],
             'prerequisite receipts'),
            (evidence[q.ROBUST_HEADER]['inputs_sha256'], 'proof/ideal-attestation/header_overlap.rs', bad,
             'disagree on source'),
            (evidence[q.JOINT_BUDGET]['parents_sha256'], q.CALLBACK_PRIVATE_LOSS, q.RECEIPTS[q.CAUSAL_ROUND],
             'prerequisite receipts'),
            (evidence[q.JOINT_BUDGET]['inputs_sha256'], 'proof/ideal-attestation/header_robust_calibration.rs',
             bad, 'disagree on source'),
            (evidence[q.MEASURED_APPLICATION]['parents_sha256'], q.MEASURED_CONTINUATION, bad, 'prerequisite receipts'),
            (evidence[q.MEASURED_APPLICATION]['inputs_sha256'], 'proof/ideal-attestation/continuation.rs', bad,
             'disagree on source'),
            (evidence[q.MEASURED_APPLICATION]['staged_experiment_sha256'],
             'proof/ideal-attestation/joint_header_callback_bound.rs', bad, 'different application theorem'),
            (evidence[q.EXPONENT_LAW]['parents_sha256'], q.PACKET_RISK, bad, 'prerequisite receipts'),
            (evidence[q.EXPONENT_LAW]['conditional_upper'], 'Pcoll2rand', '0', 'different game, type or fraction'),
            (evidence[q.INDEPENDENT_KEY]['parents_sha256'], q.NATIVE_PAIR_COUNT, bad, 'different evidence'),
            (evidence[q.INDEPENDENT_KEY]['pinned_native_and_sampling'], 'original_service_elf_sha256', bad,
             'different native service or counting theorem'),
            (evidence[q.RETAINED_DRIVER]['parents_sha256'], q.GLOBAL_PACKET, bad, 'prerequisite receipts'),
            (evidence[q.RETAINED_DRIVER], 'restored_original_driver_source_sha256', bad, 'different executable packet driver'),
            (evidence[q.PUBLIC_BOOTSTRAP]['parents_sha256'], q.MIDDLE_PACKET, bad, 'prerequisite receipts'),
            (evidence[q.PUBLIC_BOOTSTRAP], 'selected_game_sha256', bad, 'different context game or packet adapter'),
            (evidence[q.REACHED_APPLICATION]['parents_sha256'], q.RETAINED_DRIVER, bad, 'prerequisite receipts'),
            (evidence[q.REACHED_APPLICATION]['restored_staged_proof_sha256'], 'proof/noise-packets/header_deadline_profile.rs',
             bad, 'different compiled setup or continuation'),
            (evidence[q.REACHED_APPLICATION]['staged_experiment_sha256'], 'proof/ideal-attestation/public_context_bootstrap.rs',
             bad, 'different compiled setup or continuation'),
            (evidence[q.REACHED_APPLICATION]['staged_experiment_sha256'], 'proof/ideal-attestation/retained_packet_driver.rs',
             bad, 'different compiled setup or continuation'),
            (evidence[q.ISSUER_ORIGIN]['parents_sha256'], q.PUBLIC_BOOTSTRAP, bad, 'prerequisite receipts'),
            (evidence[q.ISSUER_ORIGIN]['cryptoverif']['joint_alarm'], 'time_definitions', {}, 'different bootstrap or signature monitor'),
            (evidence[q.PACKET_RUNTIME]['parents_sha256'], q.PACKET_RISK, bad, 'prerequisite receipts'),
            (evidence[q.PACKET_RUNTIME], 'time_aliases_sha256', bad, 'different signed aliases'),
            (evidence[q.HASH_CARRIER]['signed_term'], 'coefficient', 1, 'different packet hash carrier'),
            (evidence[q.HASH_CARRIER], 'carrier_cardinality', 2**255, 'different packet hash carrier'),
            (evidence[q.MULTI_SETUP]['parents_sha256'], q.RETAINED_DRIVER, bad, 'prerequisite receipts'),
            (evidence[q.MULTI_SETUP], 'restored_bootstrap_sha256', bad, 'different public bootstrap sources'),
            (evidence[q.MULTI_SETUP]['staged_experiment_sha256'], 'proof/ideal-attestation/multi_context_setup.rs',
             bad, 'different public bootstrap sources'),
            (evidence[q.SEQUENTIAL_APPLICATION]['parents_sha256'], q.MULTI_SETUP, bad, 'prerequisite receipts'),
            (evidence[q.SEQUENTIAL_APPLICATION], 'staged_query_driver_sha256', bad, 'different setup, scheduler or transfer'),
            (evidence[q.SEQUENTIAL_APPLICATION]['staged_experiment_sha256'], 'proof/ideal-attestation/sequential_packet_driver.rs',
             bad, 'different setup, scheduler or transfer'),
            (evidence[q.SEQUENTIAL_APPLICATION]['staged_experiment_sha256'], 'proof/ideal-attestation/multi_context_setup.rs',
             bad, 'different setup, scheduler or transfer'),
            (evidence[q.SEQUENTIAL_QUERY], 'staged_query_driver_sha256', bad, 'different scheduler, proof or signed counts'),
            (evidence[q.SEQUENTIAL_CALCULATOR], 'cap_vector_digest', bad, 'different scheduler, proof or signed counts'),
            (evidence[q.SEQUENTIAL_CALCULATOR]['parents_sha256'], q.PACKET_RUNTIME, bad, 'prerequisite receipts'),
            (evidence[q.CLIENT_EXPOSURE], 'trusted_client_elf_sha256', bad, 'different client or sampling proof'),
            (evidence[q.LINUX_CLIENT_SAMPLING]['native_provider'], 'solver_sha256', bad, 'different client or sampling proof'),
            (evidence[q.CLIENT_EXPOSURE]['parents_sha256'], q.ISSUER_ORIGIN, bad, 'prerequisite receipts'),
            (evidence[q.TYPED_SETUP_REPLY], 'staged_adapter_sha256', bad, 'different adapter, source setup or challenger'),
            (evidence[q.TYPED_SETUP_REPLY]['parents_sha256'], q.SEQUENTIAL_APPLICATION, bad, 'prerequisite receipts'),
            (evidence[q.SETUP_POPULATION]['parents_sha256'], q.SEQUENTIAL_QUERY, bad, 'prerequisite receipts'),
            (evidence[q.APPLICATION_REPLAY]['parents_sha256'], q.MEASURED_OVERLAP, bad, 'prerequisite receipts'),
            (evidence[q.APPLICATION_REPLAY], 'game_sha256', bad, 'different measured prefix'),
            (evidence[q.INCREMENTAL_STOP]['inputs_sha256'], 'proof/ideal-attestation/stopped_public_observer.rs',
             bad, 'different stopping rule or cost model'),
            (evidence[q.INCREMENTAL_OBSERVER_BUDGET]['inputs_sha256'], 'proof/ideal-attestation/incremental_stop.rs',
             bad, 'different monitor or sequential packet game'),
            (evidence[q.INCREMENTAL_OBSERVER_BUDGET]['inputs_sha256'], 'proof/noise-packets/sequential_packet_calculator.py',
             bad, 'different monitor or sequential packet game'),
            (evidence[q.STOP_OBSERVER_COST]['inputs_sha256'], 'proof/ideal-attestation/stopped_public_observer.rs',
             bad, 'different observer code or signed runtime accounting'),
            (evidence[q.STOP_OBSERVER_COST]['inputs_sha256'], 'proof/noise-packets/packet_runtime_envelope.py',
             bad, 'different observer code or signed runtime accounting'),
            (evidence[q.CENSORED_NATIVE_REPLAY]['inputs_sha256'], 'proof/ideal-attestation/native_relay_stopping.py',
             bad, 'different archived traces, stopping monitor or calculator'),
            (evidence[q.CAUSAL_ISSUER_SAMPLER], 'selected_game_sha256', bad, 'causal issuer sampler'),
            (evidence[q.ISSUANCE_COUPLING]['staged_sources_sha256'], 'refinement.rs', bad, 'issuer feedback'),
            (evidence[q.ISSUANCE_REFINEMENT], 'selected_game_sha256', bad, 'issuer query refinement'),
            (evidence[q.STOPPED_PUBLIC_OBSERVER]['inputs_sha256'], 'proof/ideal-attestation/joint_environment.rs',
             bad, 'different public runtime or native sessions'),
            (evidence[q.NATIVE_RELAY]['input_sha256'], q.PAIRED_PEERS,
             bad, 'different public runtime or native sessions'),
            (evidence[q.CENSORED_APPLICATION]['staged_experiment_sha256'], 'proof/ideal-attestation/closed_public_application.rs',
             bad, 'different measured application sources'),
            (evidence[q.ATTEMPT_OBSERVER_BRIDGE]['inputs_sha256'], 'proof/ideal-attestation/check_attempt_event_format.py',
             bad, 'different format or projection stages'),
            (evidence[q.ATTEMPT_EVENT_FORMAT]['public_fixture'], 'fixture_sha256',
             bad, 'different format, observations or evaluator'),
            (evidence[q.ATTEMPT_EVENT_APPLICATION]['inputs_sha256'], 'proof/ideal-attestation/attempt_event_format_codec.py',
             bad, 'different format, observations or evaluator'),
            (evidence[q.CLOSED_PUBLIC_APPLICATION]['staged_experiment_sha256'], 'proof/ideal-attestation/measured_history_overlap.rs',
             bad, 'different measured application laws'),
            (evidence[q.CLOSED_PUBLIC_REPLAY]['inputs_sha256'], 'proof/ideal-attestation/measured_prefix_kernel.py',
             bad, 'different measured application laws'),
            (evidence[q.INITIAL_SEED_APPLICATION]['restored_stages_sha256'], 'capture_entry',
             bad, 'different acquisition or application stage'),
            (evidence[q.INITIAL_SEED_APPLICATION]['restored_stages_sha256'], 'represented_entry',
             bad, 'different acquisition or application stage'),
            (evidence[q.PUBLIC_OBSERVER_PROJECTION]['captured_fixture'], 'fixture_sha256',
             bad, 'different captured executions'),
            (evidence[q.POLICY_MIXTURE]['staged_experiment_sha256'], 'proof/ideal-attestation/policy_mixture_application.rs',
             bad, 'different conditional theorem'),
            (evidence[q.RECORDED_POLICY_MIXTURE]['inputs_sha256'], 'proof/ideal-attestation/recorded_setup_export_samples.json',
             bad, 'different conditional theorem'),
            (evidence[q.RECORDED_ACQUISITION]['public_fixture'], 'fixture_sha256', bad, 'different public evidence'),
            (evidence[q.PUBLIC_ACQUISITION_REPLAY]['inputs_sha256'], 'proof/ideal-attestation/replay_application_bound.py',
             bad, 'different public evidence'),
            (evidence[q.REPRESENTED_SETUP]['staged_experiment_sha256'], 'proof/ideal-attestation/represented_setup_application.rs',
             bad, 'different signed or measured application sources'),
            (evidence[q.REPRESENTED_REPLAY]['inputs_sha256'], 'proof/ideal-attestation/replay_application_bound.py',
             bad, 'different finite evaluator'),
            (evidence[q.APPLICATION_RISK], 'theorem_sha256', bad, 'different measured prefix'),
            (evidence[q.MEASURED_OVERLAP]['staged_sources_sha256'], 'measured_application_endpoints.rs', bad, 'different measured prefix'),
            (evidence[q.SETUP_POPULATION]['staged_experiment_sha256'], 'proof/ideal-attestation/setup_population_complete.rs',
             bad, 'different scheduler, resource domain or application proof'),
            (evidence[q.PACKET_CONTEXT]['parents_sha256'], q.PACKET_RISK, bad, 'different packet prerequisites'),
            (evidence[q.PACKET_CONTEXT], 'erased_game_sha256', bad, 'different packet game or prover'),
            (evidence[q.PACKET_CONTEXT], 'library_sha256', bad, 'different packet game or prover'),
            (evidence[q.GLOBAL_PACKET]['parents_sha256'], q.MEASURED_APPLICATION, bad, 'prerequisite receipts'),
            (evidence[q.GLOBAL_PACKET]['staged_experiment_sha256'], 'proof/ideal-attestation/device_prefix.rs',
             bad, 'different compiled predecessor modules'),
            (evidence[q.CONDITIONED_PACKET]['parents_sha256'], q.MIDDLE_PACKET, bad, 'prerequisite receipts'),
            (evidence[q.CONDITIONED_PACKET]['staged_join_sha256'], 'proof/ideal-attestation/measured_application.rs',
             bad, 'different compiled predecessor modules'),
            (evidence[q.CONDITIONED_PACKET]['staged_join_sha256'], 'proof/ideal-attestation/middle_packet_instance.rs',
             bad, 'different compiled predecessor modules'),
            (evidence[q.MIDDLE_PACKET]['parents_sha256'], q.PACKET_ENVIRONMENT, bad, 'prerequisite receipts'),
            (evidence[q.MIDDLE_PACKET], 'outer_variables', [], 'different game, resource order'),
            (evidence[q.MIDDLE_PACKET]['staged_experiment_sha256'],
             'proof/ideal-attestation/checked_packet_expression.rs', bad, 'different game, resource order'),
            (evidence[q.PACKET_RISK]['parents_sha256'], q.LENGTH_DUMMY, q.RECEIPTS[q.PACKET_MATH], 'prerequisite receipts'),
            (evidence[q.PACKET_RISK]['packet'], 'expression_sha256', bad, 'checked CryptoVerif game'),
            (evidence[q.LENGTH_DUMMY]['packet'], 'time_aliases', {}, 'checked CryptoVerif game'),
            (evidence[q.ADDRESSED_CALLBACK]['parents_sha256'], q.POLL_OBSERVATIONS, q.RECEIPTS[q.ENROLLED_CALLBACK],
             'prerequisite receipts'),
            (evidence[q.CALLBACK_PRIVATE_LOSS]['parents_sha256'], q.CAUSAL_ROUND, q.RECEIPTS[q.HEADER_ROUND],
             'prerequisite receipts'),
            (evidence[q.CALLBACK_PRIVATE_LOSS]['inputs_sha256'], 'proof/ideal-attestation/joint_environment.rs',
             bad, 'disagree on source'),
            (evidence[q.POLL_OBSERVATIONS], 'selected_service_sha256', paired['service_elf_sha256'],
             'different checkpoint or framed reference'),
            (evidence[q.POLL_OBSERVATIONS], 'public_checkpoint_sha256', bad, 'different checkpoint or framed reference'),
            (evidence[q.ADDRESSED_CALLBACK]['erased'], 'checkpoint_sha256', bad, 'different checkpoint or framed reference'),
            (evidence[q.ADDRESSED_CALLBACK], 'staged_scheduler', {}, 'addressed callback selects different staged'),
            (evidence[q.ADDRESSED_CALLBACK]['inputs_sha256'], 'proof/noise-packets/poll_observations.rs',
             bad, 'disagree on source'),
            (evidence[q.HEADER_ROUND]['inputs_sha256'], public_law, bad, 'disagree on source'),
            (evidence[q.RECORDED_PRODUCER]['inputs_sha256'], raw, bad, 'disagree on source'),
            (enrolled['staged_producer'], guard, bad, 'differs from its staged source'),
            (header['public_wire_replay']['public_transfer_projection'], 'original',
             [['00000024', [3, 1]], ['0000001a', [3, 1]]], 'addressed native relay projection'),
        )
        for record, field, value, diagnostic in changes:
            with self.subTest(field=field, diagnostic=diagnostic), patch.dict(record, {field: value}):
                with self.assertRaisesRegex(ValueError, diagnostic):
                    q.selected_conditional_evidence('original', paired, evidence)

    def test_relay_partition_must_match_held_out_archive(self):
        trial = self.proofs[q.PAIRED_MODEL]['schedules']['max']['model-answer']
        (delivery,) = [r for r in trial['relay'] if r.get('phase') == 'response' and r.get('from') == 'framed']
        sizes = delivery['write_sizes']
        altered = [1, 2] + sizes[1:]
        self.assertEqual(sum(altered), sum(sizes))
        with patch.dict(delivery, {'write_sizes': altered}), self.assertRaisesRegex(ValueError, 'native relay projection'):
            q.selected_conditional_evidence('original', self.paired['original'], self.proofs)
