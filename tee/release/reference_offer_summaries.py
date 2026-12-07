"""Join the public test-authority offer receipts to the two measured reference releases."""
import json

from exercise_reference_releases import canonical, require, sha256


APPROVAL = 'proof/measured-reference-offers/evidence.json'
OBSERVED = 'proof/observer-reference-offers/evidence.json'
FIXTURE = 'proof/observer-reference-offers/public-fixture.json'
APPROVAL_SHA = '3d01d178d9fc338571f58bfb670eb9f7457947bcfdd009cb08cd23b4b0bddf87'
OBSERVED_SHA = 'd9d05e91ca257881b2621a4e2c2a369220f2c77d85d6af215b52ef98fe18db0a'


def read_pinned(root, path, digest):
    raw = (root / path).read_bytes()
    require(sha256(raw) == digest, f'reference offer evidence changed at {path}')
    return json.loads(raw)


def retained_run(case, measured, approval, observed):
    # Legacy qualification archives predate the TCP return collector.
    import observe_client_session as observer
    import observer_tcp_returns as tcp
    import qualify_client_session as session
    from session_frames import DIRECTIONS

    seen = case['observation']
    generator = case['generator']
    frames = []
    for field, phase, direction in zip(observer.PAYLOAD_FIELDS, observer.PHASE_NAMES, DIRECTIONS, strict=True):
        body = bytes.fromhex(seen[field])
        frames.append({'phase': phase, 'direction': direction, 'wire_hex': (len(body).to_bytes(4, 'big') + body).hex()})
    result = tcp.replay(case['tcp_returns'], frames)
    offer = bytes.fromhex(seen['offer'])
    require(seen['offer'] == generator['offer'] and seen['challenge'] == approval['challenge']
            and sha256(offer) == generator['approval']['offer_sha256']
            and offer[4:36].hex() == approval['responder']
            and generator['verified_signer_point'] == generator['authorized_signer_point'],
            'retained observer inputs differ from the approved offer')
    projection = {**measured, 'eif_byte_measurements': {
        'bootstrap_components': measured['boot_components'], 'measurements': measured['pcrs'],
        'customer_ramdisk_files': {'rootfs/service': measured['service'], 'rootfs/model.bf16': measured['model']}}}
    claim = session.measured_offer(projection, bytes.fromhex(seen['challenge']), offer)
    require(all(claim[k] == approval[k] for k in ('approved_report_data', 'approved_measurement',
                                                   'deployment_sha256', 'configuration_sha256'))
            and observed['approved_measurement'] == claim['approved_measurement']
            and observed['report_data'] == claim['approved_report_data']
            and observed['eif_sha256'] == measured['eif']['sha256']
            and observed['service_sha256'] == measured['service']['sha256']
            and observed['terminal_observer_return'] == result['last_call'],
            'retained observer approval or measured image differs')
    return {'offer_sha256': sha256(offer), 'document_sha256': claim['document_sha256'],
            'signed_offer_bytes': len(offer), 'offer_phase': result['phases'][1],
            'total_tcp_returns': result['total_calls'],
            'calls_and_public_bytes_sha256': result['calls_and_public_bytes_sha256'],
            'signer_point_sha256': sha256(bytes.fromhex(generator['verified_signer_point']))}


def validate(archive, profiles, root, *, require_retained):
    declared = 'reference_offer_exercise' in archive or 'observer_reference_exercise' in archive
    if not declared and not require_retained:
        return  # Earlier archives may predate either exercise.
    approval = read_pinned(root, APPROVAL, APPROVAL_SHA)
    scope = {'hardware_observed': False, 'trust': 'temporary test authority'}
    require(canonical(archive.get('reference_offer_exercise')) ==
            canonical({'receipt': APPROVAL, 'sha256': APPROVAL_SHA, **scope}),
            'archived reference offer authority or receipt differs')
    for name, measured in profiles.items():
        row = approval['profiles'][name]
        expected = {k: measured[k] for k in ('eif', 'service', 'model', 'tokenizer_sha256', 'pcrs')}
        expected.update(trusted_client=measured['client'], kernel=measured['boot_components']['kernel'])
        require(all(canonical(row[k]) == canonical(value) for k, value in expected.items()),
                f'{name} reference offer uses different measured artifacts')
    if 'observer_reference_exercise' not in archive and not require_retained:
        return
    observed = read_pinned(root, OBSERVED, OBSERVED_SHA)
    fixture_digest = observed['inputs_sha256'][FIXTURE]
    fixture = read_pinned(root, FIXTURE, fixture_digest)
    recorded = archive.get('observer_reference_exercise', {})
    require(observed['parent_sha256'] == APPROVAL_SHA and canonical({k: v for k, v in recorded.items() if k != 'run'}) ==
            canonical({'receipt': OBSERVED, 'sha256': OBSERVED_SHA, 'public_fixture': FIXTURE,
                       'public_fixture_sha256': fixture_digest, 'scope': observed['scope'], **scope}),
            'archived observer reference authority, scope or fixture differs')
    if require_retained:
        expected = {name: retained_run(fixture['profiles'][name], measured, approval['profiles'][name],
                                       observed['profiles'][name]) for name, measured in profiles.items()}
        require(canonical(recorded.get('run')) == canonical(expected),
                'observer run differs from the retained public TCP returns and signed offers')
