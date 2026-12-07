"""Reconstruct published application summaries from the tested selector's frozen receipts."""
from fractions import Fraction
import json
from typing import NamedTuple

from exercise_reference_releases import canonical, preserves, require, sha256


class Selection(NamedTuple):
    label: str
    field: str
    receipt: str


SESSION = 'same_client_session.'
RANK = Selection('positive_mass_simulator_rank', SESSION + 'total_public_rank', 'proof/total-public-rank/evidence.json')
FLIGHT = Selection('generated_responder_commit', SESSION + 'generated_responder_commit', 'proof/generated-responder-commit/evidence.json')
ENROLL = Selection('total_responder_enrollment', SESSION + 'total_responder_enrollment', 'proof/total-responder-enrollment/evidence.json')
RESEED = Selection('native_client_reseed_transition', 'client_signature_verification.native_ctr_reseed_transition', 'proof/client-ctr-reseed-transition/evidence.json')
APPROVAL = Selection('approval_statement_reuse', SESSION + 'approval_statement_reuse', 'proof/approval-statement-reuse/evidence.json')
SLOTS = Selection('approval_signing_slot_capacity', APPROVAL.field + '.signing_slots', 'proof/approval-statement-reuse/resource_evidence.json')
TESTER = Selection('exposed_packet_tester_cost', SESSION + 'packet_exposed_tester_work', 'proof/packet-exposed-tester-work/evidence.json')

BLIND = 'proof/packet-blind-integrity/evidence.json'
EXPOSED = 'proof/packet-exposed-integrity/evidence.json'
FRONTIER = 'proof/packet-resource-frontier/evidence.json'
MISSING = object()


def selected_object(selected, field):
    for key in field.split('.'):
        if not isinstance(selected, dict) or key not in selected:
            return MISSING
        selected = selected[key]
    return selected


def native_reseed(proof):
    rows = [r for lane in proof['native'].values() for r in lane]
    sizes = {(r['child_reseeds_during_draw'], r['parent_reseed_seed_bytes'], r['child_generate_bytes'])
             for r in rows}
    require(len(sizes) == 1, 'native reseed rows disagree on counts or sizes')
    reseeds, parent_bytes, child_bytes = sizes.pop()
    return {'archived_cases': len(rows), 'child_reseeds_per_case': reseeds,
            'parent_output_bytes': parent_bytes, 'child_output_bytes': child_bytes,
            'conditional_suffix': proof['result'], 'scope': proof['scope']}


def tester_example(proof, read, archive):
    """Price the published 2^-80 illustration on the source-sized metered case."""
    source = proof['worked']['source_sized']
    blind, exposed, frontier = (read(path) for path in (BLIND, EXPOSED, FRONTIER))
    require(all(p['selected_game_sha256'] == source['game_sha256'] for p in (proof, blind, exposed, frontier))
            and source['game_sha256'] == archive['signed_packet_process_sha256'], 'tester packet game differs')
    require(proof['worked']['metered_workload_sha256'] ==
            frontier['inputs_sha256']['proof/packet-resource-frontier/metered-example.json'],
            'tester and frontier use different example workloads')
    metered = frontier['worked']['metered_traffic']
    initial = sum(Fraction(term) for term in metered['known_contributions'].values())
    blind_work = blind['worked']
    blind_risk = Fraction(blind_work['tag_units'], blind_work['tag_denominator'])
    exposed_work = exposed['worked']['totals']['source_sized']
    exposed_risk = Fraction(exposed_work['weighted_ideal_units'], exposed_work['denominator'])
    blind_weights = [row[1] for row in blind_work['leaf_coefficient_queries_ad_bytes']]
    exposed_weights = [row['weight'] for row in source['rows']]
    weight = sum(blind_weights) + sum(exposed_weights)
    guarded = initial + blind_risk + exposed_risk
    rest = Fraction(1, 2**80) - guarded

    # These earlier projections describe the inputs to this same published price.
    fixture = archive['metered_fixture']
    zero = fixture['zero_encryption_integrity']
    one = fixture['one_encryption_integrity']
    require(str(initial) == metered['known_upper_subtotal'] == fixture['conditional_known_subtotal']
            and str(blind_risk) == zero['weighted_ideal_tag_upper']
            and str(initial + blind_risk) == zero['conditional_subtotal_with_prior_terms']
            and canonical(blind_weights) == canonical(zero['block_zero_coefficients'])
            and canonical(exposed_work) == canonical(one['totals']['source_sized'])
            and canonical(exposed_weights) == canonical(exposed_work['computational_weights'])
            and str(guarded) == one['conditional_ideal_subtotal_with_prior_terms']['source_sized']
            and rest > 0 and weight > 0, 'tester metered fixture or conditional budget differs')
    return {'coordinate_bounds': source['weighted_coordinate_caps'],
            'signed_times': [row['signed_time'] for row in source['rows']], 'scope': proof['scope'],
            'illustrative_budget': {'target': '2^-80', 'guarded_ideal_subtotal': str(guarded),
                                    'remaining_all_terms': str(rest), 'total_integrity_weight': weight,
                                    'equal_per_tester_if_all_other_unpriced_terms_zero': str(rest / weight),
                                    'deployment_advantage': None}}


def validate(archive, name, measured, selected, root, pins):
    """Run once per measured profile. Earlier selectors need none of the new files."""
    evidence = selected['evidence_sha256']
    catalog = archive['proof_selections']
    cache = {}

    def read(path):
        if path not in cache:
            raw = (root / path).read_bytes()
            require(sha256(raw) == pins[path] == evidence.get(path), f'{name} {path} receipt digest differs')
            proof = json.loads(raw)
            for parent, digest in proof.get('parents_sha256', {}).items():
                if parent in pins:
                    require(digest == pins[parent] == evidence.get(parent), f'{name} {path} parent differs')
                else:
                    # Some source proofs are transitive inputs, without a standalone release selector.
                    require(sha256((root / parent).read_bytes()) == digest, f'{name} {path} source parent differs')
            cache[path] = proof
        return cache[path]

    def enabled(summary, *entries):
        return summary in archive or any(ref.label in catalog or ref.receipt in evidence
                                         or selected_object(selected, ref.field) is not MISSING for ref in entries)

    def proof_for(ref):
        digest = pins.get(ref.receipt)
        obj = selected_object(selected, ref.field)
        expected_entry = {'receipt': ref.receipt, 'sha256': digest, 'selected_field': ref.field}
        require(isinstance(digest, str) and evidence.get(ref.receipt) == digest and isinstance(obj, dict)
                and obj.get('proof_sha256') == digest and catalog.get(ref.label) == expected_entry,
                f'{name} {ref.label} proof selection differs')
        return read(ref.receipt), obj

    def check(summary, expected):
        require(summary in archive and canonical(archive[summary]) == canonical(expected),
                f'{name} archived {summary} differs from selected receipts')

    def profiled(ref):
        proof, obj = proof_for(ref)
        images = proof['images']
        require(images[name] == measured['service']['sha256'] == obj.get('selected_service_sha256')
                and images['client'] == measured['client']['sha256'] == obj.get('common_client_sha256')
                and proof['game_sha256'] == archive['signed_packet_process_sha256'],
                f'{name} {ref.label} selected image or packet game differs')
        return proof, obj

    if enabled('public_rank_initialization', RANK):
        rank, obj = profiled(RANK)
        require(preserves({'scope': rank['scope'], 'packet_game_sha256': rank['game_sha256']}, obj),
                f'{name} selected public rank differs')
        check('public_rank_initialization', rank['scope'])

    if enabled('generated_responder_flight', FLIGHT):
        flight, obj = profiled(FLIGHT)
        scope, identities = flight['scope'], flight['runtime']['identities']
        require(preserves({'generated_framed_bytes': scope['framed_bytes'], 'production_key_law': scope['production_key_law'],
                           'deployment_probability': scope['production_probability']}, obj)
                and all(preserves([r['mixed_loss'], r['mixed_total']], obj['fixture_mismatch_tickets'])
                        for r in identities.values()), f'{name} selected responder flight differs')
        check('generated_responder_flight', {'scope': scope, 'fixture_comparisons': identities})

    if enabled('joint_responder_enrollment', ENROLL):
        enrollment, obj = profiled(ENROLL)
        scope = enrollment['scope']
        require(preserves({'simulator_rank_bits': scope['rank_draw_bits'], 'positive_rank_refusal': scope['positive_rank_refusal'],
                           'shared_rank_charge': scope['single_joint_statistical_cost'],
                           'deployment_probability': scope['deployment_probability']}, obj)
                and enrollment['parents_sha256'] == {p.receipt: pins[p.receipt] for p in (FLIGHT, RANK)},
                f'{name} joint responder enrollment selects different rank or writer')
        rt = enrollment['runtime']
        check('joint_responder_enrollment', {'scope': enrollment['scope'], 'pairings': rt['pairings'],
              'fixture_cases_per_pair': rt['per_pair'], 'positive_rank_refusals': rt['positive_u128_refusals']})

    if enabled('native_reseed_exercise', RESEED):
        reseed, obj = proof_for(RESEED)
        require(reseed['client_sha256'] == measured['client']['sha256']
                and preserves({'result': reseed['result'], 'scope': reseed['scope']}, obj),
                f'{name} native reseed selected client or outcome differs')
        check('native_reseed_exercise', native_reseed(reseed))

    if enabled('approval_statement_reuse', APPROVAL, SLOTS):
        approval, obj = proof_for(APPROVAL)
        slots, _ = proof_for(SLOTS)
        game = approval['cryptoverif']
        require(slots['parent_sha256'] == pins[APPROVAL.receipt] and slots['parent_full_join'] == approval['strict_join']
                and preserves({'parents_sha256': approval['parents_sha256'], 'joint_game_bound': game['bound'],
                               'scope': approval['scope']}, obj), f'{name} approval signing game or slot parent differs')
        signing = {k: slots[k] for k in ('scope', 'parent_sha256', 'strict_join_with_resources')}
        signing['proof_sha256'] = pins[SLOTS.receipt]
        require(preserves(signing, obj['signing_slots']), f'{name} approval signing slots differ')
        check('approval_statement_reuse', {'scope': approval['scope'], 'game_loss': game['bound'],
              'joint_time_definitions_sha256': sha256(canonical(game['time_definitions'])), 'signing_slots': signing})

    if enabled('exposed_tester_work_example', TESTER):
        tester, obj = proof_for(TESTER)
        require(preserves({'selected_game_sha256': tester['selected_game_sha256'], 'scope': tester['scope'],
                           'weighted_coordinate_caps': tester['worked']['source_sized']['weighted_coordinate_caps']}, obj),
                f'{name} selected tester scope or game differs')
        check('exposed_tester_work_example', tester_example(tester, read, archive))
