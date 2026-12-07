#!/usr/bin/env python3
"""Compare a full-size reference exercise with its archive and the checkout's proof selection."""
import argparse
import json
from pathlib import Path
import re

import exercise_reference_releases as exercise
import reference_offer_summaries
import reference_proof_summaries
import reference_shared_catalog
from reference_shared_catalog import complete_shared_catalog
from gate import ROOT
import validate_application_release as validator


PEER_RECEIPT = 'proof/observer-peer-half-close/evidence.json'
READER_RECEIPT = 'proof/retained-observer-reader/evidence.json'
HANDOFF_RECEIPT = 'proof/retired-epoch-handoff/evidence.json'
CUSTODY_RECEIPT = 'proof/interleaved-epoch-custody/evidence.json'
READER_SHA256 = 'c33f3907cdcf36ade9bebc65f42f477bb968250b3ef887af76938f6fc5f60da4'


# The v4 catalog gives these results stable names, even when an archive also
# names older results or the selection contains additional constituent proofs.
V4_FIELDS = {
    'native-reference-approval': 'same_client_session.native_reference_approval',
    'retired-interval-coverage': 'ordinary_worker_teardown.conditional_retired_interval_coverage',
    'client-reseed-scalar-continuity': 'client_signature_verification.post_reseed_scalar_continuity',
    'packet-traffic-privacy': 'same_client_session.traffic_privacy',
    'issued-responder-application': 'same_client_session.issued_responder_application',
    'causal-ideal-submission': 'same_client_session.causal_ideal_submission',
}

NATIVE_FIXTURE_SCOPE = {
    'local_signature_after_guest_challenge': True,
    'original_embedded_aws_root': True,
    'local_approval_during_observation': True,
    'successful_native_approval': False,
    'live_attestation_checked': False,
    'production_release': False,
}


def validate_v4_catalog(archive):
    catalog = archive.get('proof_selections')
    exercise.require(isinstance(catalog, dict), 'v4 archive lacks its proof catalog')
    for slug, field in V4_FIELDS.items():
        path = f'proof/{slug}/evidence.json'
        label = slug.replace('-', '_')
        raw = (ROOT / path).read_bytes()
        digest = exercise.sha256(raw)
        expected = {'receipt': path, 'sha256': digest, 'selected_field': field}
        exercise.require(validator.RECEIPTS.get(path) == digest and catalog.get(label) == expected,
                         f'v4 named proof {label} differs from its checkout receipt or selected field')
        if slug == 'native-reference-approval':
            exercise.require(exercise.canonical(json.loads(raw).get('scope')) ==
                             exercise.canonical(NATIVE_FIXTURE_SCOPE),
                             'v4 native reference receipt exceeds its local fixture scope')
    exercise.require(all(archive.get(k, False) is False for k in
                         ('production_release', 'live_attestation_checked', 'whole_application_proved')),
                     'v4 reference archive exceeds its fixture scope')


def validate_peer_half_close(archive):
    # The paths come from this checker. Archive-supplied paths are compared as data.
    peer_raw = (ROOT / PEER_RECEIPT).read_bytes()
    reader_raw = (ROOT / READER_RECEIPT).read_bytes()
    peer = json.loads(peer_raw)
    reader = json.loads(reader_raw)
    exercise.require(exercise.sha256(reader_raw) == READER_SHA256
                     and peer['parents_sha256'].get(READER_RECEIPT) == READER_SHA256,
                     'peer half-close fixture has a different retained-reader parent')
    reader_projection = {'receipt': READER_RECEIPT, 'sha256': READER_SHA256,
                         **{k: reader[k] for k in ('parents_sha256', 'profiles', 'scope')}}
    exercise.require(exercise.canonical(archive.get('retained_observer_reader')) ==
                     exercise.canonical(reader_projection),
                     'retained-reader archive projection differs from the pinned parent')
    scope = peer['scope']
    exercise.require(peer['schema'] == 'qualified-loopback-peer-shutdown-v1'
                     and set(peer['profiles']) == {'original', 'framed'}
                     and all(row['signed_offer_sha256'] == reader['profiles'][name]['signed_offer_sha256']
                             for name, row in peer['profiles'].items())
                     and scope['actual_peer_syscall_on_held_socket'] is True
                     and scope['terminal_receiver_queue_measured'] is True
                     and scope['deployment_probability'] is None
                     and all(scope[k] is False for k in ('earlier_enqueue_instants_measured',
                             'live_attestation_checked', 'operator_authorized_session',
                             'production_capture_records_peer_shutdown'))
                     and all(archive.get(k, False) is False for k in
                             ('production_release', 'live_attestation_checked', 'whole_application_proved')),
                     'peer half-close evidence exceeds its loopback fixture scope')
    projection = {'receipt': PEER_RECEIPT, 'sha256': exercise.sha256(peer_raw),
                  'profiles': peer['profiles'], 'scope': scope}
    # Canonical JSON also distinguishes booleans from the numbers zero and one.
    exercise.require(exercise.canonical(archive['peer_half_close_exercise']) ==
                     exercise.canonical(projection), 'peer half-close archive differs from checkout')


def validate_retired_handoff(archive, name, measured, selected):
    path = HANDOFF_RECEIPT
    selected_proof = selected.get('ordinary_worker_teardown', {}).get('conditional_retired_epoch_handoff')
    worker = measured.get('measured_worker_exit', {})
    if ('retired_epoch_handoff' not in archive and selected_proof is None
            and path not in selected['evidence_sha256'] and 'conditional_epoch_handoff' not in worker):
        return  # Historical selections before this handoff article.

    raw = (ROOT / path).read_bytes()
    digest = exercise.sha256(raw)
    exercise.require(digest == validator.RECEIPTS[path] == selected['evidence_sha256'].get(path),
                     f'{name} retired handoff proof digest differs from checkout')
    receipt = json.loads(raw)
    summary = {k: receipt[k] for k in ('scope', 'vectors')}
    exercise.require(exercise.canonical(archive.get('retired_epoch_handoff')) == exercise.canonical(summary),
                     'archived retired handoff scope or test vectors differ from the frozen receipt')

    expected = {'allocator_proof_sha256': receipt['parents_sha256'][validator.GUEST_WORKER_PAGE_RELEASE],
                'alias_proof_sha256': receipt['parents_sha256'][validator.RETIRED_FRAME_TRANSLATIONS],
                'service_sha256': receipt['profiles'][name]['service_sha256'],
                'kernel_sha256': receipt['kernel_sha256'], **receipt['scope']}
    exercise.require(exercise.canonical(selected_proof) == exercise.canonical({'proof_sha256': digest, **expected})
                     and exercise.canonical(worker.get('conditional_epoch_handoff')) ==
                         exercise.canonical({'epoch_handoff_proof_sha256': digest, **expected})
                     and worker.get('signed_service') == measured['service']
                     and worker.get('kernel') == measured['boot_components'].get('kernel')
                     and measured['service']['sha256'] == expected['service_sha256']
                     and measured['boot_components']['kernel']['sha256'] == expected['kernel_sha256']
                     and worker['worker_exit_observed'] is False and worker['physical_disposal'] is None,
                     f'{name} retired handoff differs from the measured service, kernel or conditional result')


def validate_measured_worker(name, measured, selected):
    field = 'conditional_interleaved_epoch_custody'
    path = CUSTODY_RECEIPT
    teardown = selected.get('ordinary_worker_teardown', {})
    evidence = selected['evidence_sha256']
    worker = measured.get('measured_worker_exit', {})
    if field not in teardown and path not in evidence:
        exercise.require(field not in worker, f'{name} measured worker exit contains unselected custody')
        return

    exercise.require(field in teardown and evidence.get(path) == validator.RECEIPTS[path],
                     f'{name} measured worker exit lacks the selected custody proof')
    service = measured['service']
    measurements = {'bootstrap_components': measured['boot_components'],
                    'customer_ramdisk_files': {'rootfs/service': service}}
    expected = validator.matched_worker_exit(teardown, measurements, service)
    exercise.require(exercise.canonical(worker) == exercise.canonical(expected),
                     f'{name} measured worker exit differs from the selected teardown')


def validate_fixture(report):
    exercise.require(report['schema'] == 'reference-release-exercise-v1', 'unknown exercise schema')
    for field in ('production_release', 'live_attestation_checked', 'whole_application_proved'):
        exercise.require(report[field] is False, f'reference exercise claims {field}')
    exercise.require(set(report['profiles']) == {'original', 'framed'}, 'expected exactly both profiles')
    exercise.check_pair(report['profiles'])
    digests = [report['signer_spki_der_sha256']]
    for name, item in report['profiles'].items():
        pcrs = item['pcrs']
        exercise.require(set(pcrs) == {'PCR0', 'PCR1', 'PCR2'}
                         and all(re.fullmatch('[0-9a-f]{96}', value) for value in pcrs.values()),
                         f'invalid {name} fixture PCRs')
        exercise.require(item['eif']['bytes'] > 0 and item['opposite_profile_rejected'] ==
                         ('framed' if name == 'original' else 'original'), f'invalid {name} fixture profile')
        digests.extend([item['signed_release_sha256'], item['receipt_signature_sha256'], item['eif']['sha256']])
    exercise.require(all(re.fullmatch('[0-9a-f]{64}', value) for value in digests),
                     'invalid signer, release or signature digest')
    exercise.require(report['profiles']['original']['signed_release_sha256']
                     != report['profiles']['framed']['signed_release_sha256'],
                     'distinct reference services must have distinct signed receipt contents')


def check(archive, rerun, select=validator.selected_profile):
    schema = archive['schema']
    exercise.require(schema in ('reference-application-qualification-v1',
                                'reference-application-qualification-v2',
                                'reference-application-qualification-v3',
                                'reference-application-qualification-v4',
                                'reference-application-qualification-v5'), 'unknown archive schema')
    v5 = schema == 'reference-application-qualification-v5'
    fixed_catalog = v5 or schema == 'reference-application-qualification-v4'
    if fixed_catalog:
        validate_v4_catalog(archive)
    if schema != 'reference-application-qualification-v1':
        exercise.require(set(archive['selected_profile_sha256']) == {'original', 'framed'},
                         'expected a full selection digest for both profiles')
    if 'peer_half_close_exercise' in archive:
        validate_peer_half_close(archive)
    baseline = archive['qualification']
    for report in (baseline, rerun):
        validate_fixture(report)
    exercise.require(baseline['fixture'] == rerun['fixture'], 'exercise assumptions differ')
    counts = {}
    selected_profiles = {}
    for name, measured in rerun['profiles'].items():
        previous = baseline['profiles'][name]
        # The fixture signs deterministic receipt contents with a new key on each run.
        exercise.require(previous.keys() == measured.keys()
                         and all(exercise.canonical(previous[k]) == exercise.canonical(measured[k])
                                 for k in previous.keys() - {'receipt_signature_sha256'}),
                         f'{name} measured artifact or proof report differs from archive')

        selected = select(name)
        if v5:
            selected_profiles[name] = selected
        if schema != 'reference-application-qualification-v1':
            digest = exercise.sha256(exercise.canonical(selected))
            exercise.require(digest == archive['selected_profile_sha256'][name],
                             f'{name} selected proof data or assumptions differ from archive')
        if fixed_catalog:
            field = V4_FIELDS['native-reference-approval']
            native = reference_proof_summaries.selected_object(selected, field)
            exercise.require(isinstance(native, dict) and exercise.canonical(native.get('scope')) ==
                             exercise.canonical(NATIVE_FIXTURE_SCOPE),
                             f'{name} native reference approval exceeds its local fixture scope')
        reference_proof_summaries.validate(archive, name, measured, selected, ROOT, validator.RECEIPTS)
        maps = exercise.selected_maps(selected, selected)
        exercise.require(all(measured[key] == value for key, value in maps.items()),
                         f'{name} proof or evidence map differs from checkout')
        exercise.require(measured['service']['sha256'] == selected['service_sha256']
                         and measured['client']['sha256'] == selected['client_sha256']
                         and measured['model'] == selected['model']
                         and measured['tokenizer_sha256'] == selected['tokenizer_sha256']
                         and measured['boot_components'] == selected['eif_bootstrap_profile']['components']
                         and measured['measured_pid1'] == measured['boot_components']['init'],
                         f'{name} artifact selection differs from checkout')
        validate_retired_handoff(archive, name, measured, selected)
        validate_measured_worker(name, measured, selected)
        proofs = dict(exercise.proof_fields(selected))
        for label, entry in archive['proof_selections'].items():
            pointer = '/' + entry['selected_field'].replace('.', '/') + '/proof_sha256'
            digest = entry['sha256']
            exercise.require(proofs.get(pointer) == digest
                             and selected['evidence_sha256'].get(entry['receipt']) == digest,
                             f'{name} archive entry {label} differs from checkout')
        counts[name] = {key: maps[key] for key in ('proof_map_count', 'evidence_map_count')}
    if v5:
        reference_shared_catalog.validate(archive['proof_selections'], selected_profiles)
    reference_offer_summaries.validate(archive, rerun['profiles'], ROOT,
                                      require_retained=fixed_catalog or schema == 'reference-application-qualification-v3')
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path, help='combined reference-release archive')
    parser.add_argument('exercise', type=Path, help='report produced by exercise_reference_releases.py')
    args = parser.parse_args()
    try:
        counts = check(json.loads(args.archive.read_bytes()), json.loads(args.exercise.read_bytes()))
    except (KeyError, ValueError, TypeError, OSError) as exc:
        parser.exit(1, f'reference selection failed: {exc}\n')
    print(json.dumps(counts, sort_keys=True))


if __name__ == '__main__':
    main()
