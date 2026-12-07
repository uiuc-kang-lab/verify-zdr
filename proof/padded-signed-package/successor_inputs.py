"""Identify the retained successor from the operator's actual client, relay, EIF and policy bytes."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tee/release'))
import eif_measurements
import eif_payloads
import packaged_policy

IMAGE = 'proof/padded-successor-nitro/evidence.json'
CLIENT = 'proof/padded-client-successor/build-evidence.json'
RELAY = 'proof/padded-relay-successor/build-evidence.json'
MANIFEST = 'proof/padded-successor-eif/deployment.json'
REFERENCES = {
    IMAGE: '0ea6733b316f4374b45ead2c41b723b1074685c2a4b493acefacb5f9fcc029a1',
    CLIENT: '8bb3fd934838d3d0e9d29cf80f8241fa78efe7a6ed5cd5f8d761378c43cab413',
    RELAY: '6aaedcb347d0296f4285455b313eb360912a772fb32777050e8a4e99cf748bee',
    MANIFEST: '5307da36b4c4dfa924d56bfbbf978b5fbac8aa16546c5cd65db0cbf3d99a6c1c',
}


def reference(name):
    data = (ROOT / name).read_bytes()
    if hashlib.sha256(data).hexdigest() != REFERENCES[name]:
        raise ValueError('successor proof reference changed: ' + name)
    return json.loads(data)


def regular_file(path):
    path = Path(path)
    if path.is_symlink() or not path.is_file():
        raise ValueError(f'expected a regular artifact file: {path}')
    return path


def read_bounded(path, size):
    with regular_file(path).open('rb') as stream:
        return stream.read(size + 1)


def executable(path, expected, role):
    observed = eif_payloads.record(read_bounded(path, expected['bytes']))
    if observed != expected:
        raise ValueError(f'{role} differs from the retained successor')
    return observed


def inspect(eif, client, relay, policy):
    image = reference(IMAGE)
    selected = image['verified']
    manifest = reference(MANIFEST)
    actual_client = executable(client, reference(CLIENT)['client'], 'client')
    actual_relay = executable(relay, reference(RELAY)['elf'], 'relay')
    policy_bytes = read_bounded(policy, 675)
    if not packaged_policy.matches(policy_bytes, manifest, selected['measurements']):
        raise ValueError('policy differs from the canonical successor manifest and PCRs')

    members = selected['customer_ramdisk_files']
    if (members['rootfs/deployment.json']['sha256'] != REFERENCES[MANIFEST]
            or members['rootfs/service']['sha256'] != manifest['executable_sha256']
            or members['rootfs/model.bf16'] != {'bytes': manifest['model_bytes'], 'sha256': manifest['model_sha256']}):
        raise ValueError('selected payload and deployment manifest disagree')
    artifacts = {'image/' + name: members['rootfs/' + name] for name in eif_payloads.ARTIFACTS}
    measured_image = eif_measurements.verify(
        regular_file(eif), image['image'], selected['measurements'], False,
        payload_artifacts=artifacts, bootstrap_profile=selected['bootstrap_components'])
    if measured_image != selected:
        raise ValueError('measured image differs from the retained successor')
    return {
        'eif': image['image'], 'client': actual_client, 'relay': actual_relay,
        'policy': eif_payloads.record(policy_bytes), 'manifest': manifest, 'measured_image': measured_image,
    }
