#!/usr/bin/env python3
"""Replay the selected AArch64 Nitro attestation issuance boundaries."""
import json
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'experiments/static-sha256'))
import check_integration as integration

native = integration.native
LAYOUT = HERE / 'layout.json'
THEOREMS = (
    'CANDIDATE_NSM_REQUEST_ENTRY', 'CANDIDATE_NSM_ALLOC_SIZE', 'CANDIDATE_NSM_REQUEST',
    'CANDIDATE_NSM_SERIALIZE_REQUEST', 'CANDIDATE_NSM_SERDE_VARIANT', 'CANDIDATE_NSM_SERDE_USER_DATA',
    'CANDIDATE_NSM_SERDE_NONCE', 'CANDIDATE_NSM_SERDE_PUBLIC_KEY', 'CANDIDATE_NSM_BINDING_TYPE',
    'CANDIDATE_NSM_BINDING_WRITE', 'CANDIDATE_NSM_ABSENT_WRITE', 'CANDIDATE_NSM_BINDING_HEADER',
    'CANDIDATE_NSM_REQUEST_LIMIT', 'CANDIDATE_NSM_IOCTL',
    'CANDIDATE_NSM_IOCTL_SYSCALL', 'CANDIDATE_NSM_DEVICE_BOUNDARY', 'CANDIDATE_NSM_RESPONSE_DECODE', 'CANDIDATE_NSM_ATTESTATION_REPLY',
    'CANDIDATE_NSM_REJECT', 'CANDIDATE_NSM_ERROR_RETURN', 'CANDIDATE_NSM_POISONED',
)
CONSTANTS = {
    0x200480: struct.pack('<QQ', 32, 2**64 - 1),
    0x5ef691: b'Attestationuser_datanoncepublic_key',
    0x5ef84d: bytes([0xf6]),
}


def constants(data):
    for address, expected in CONSTANTS.items():
        if native.elf._linked_data(data, address, len(expected), 4) != expected:
            raise ValueError(f'Wrong NSM read-only constant at {address:#x}')
    if native.elf._linked_data(data, 0xb8917c + 48, 4, 5) != struct.pack('<I', 0xd4000001):
        raise ValueError('Selected ioctl cutpoint must be SVC 0')


def replay(artifact, tools, work, expected, fetch, timeout):
    layout = json.loads(LAYOUT.read_text())
    proof = HERE / 'issuer.ml'
    files = [artifact, Path(sys.executable).resolve(), Path(__file__), LAYOUT, proof,
             Path(integration.__file__), Path(integration.prepare_reset.__file__), Path(native.__file__),
             Path(native.elf.__file__), Path(native.elf.machine.__file__), Path(native.elf.machine.pilot.__file__),
             Path(native.reuse.__file__), ROOT / 'proof/crypto-reuse/curves/lock.json']
    fingerprints = {str(p): native.sha(p) for p in files}
    data = integration.bind_code(artifact, work, expected, layout)
    constants(data)
    fingerprints.update({str(p): native.sha(p) for p in work.glob('*.bin')})
    variables = {k: 'ZDR_' + k.upper() + '_BIN' for k in layout}
    result = integration.replay_kernel(tools, work, fetch, timeout, fingerprints, [proof], THEOREMS, variables)
    if any(th.count('ensures arm') != 1 for th in result['theorems'].values()):
        raise ValueError('Each NSM boundary must be a native machine judgment')
    result.update(elf_sha256=expected, layout=layout, readonly_constants={hex(a): b.hex() for a,b in CONSTANTS.items()},
                  kernel_and_device_semantics_proved=False, end_to_end_cbor_proved=False,
                  device_issued_report_proved=False)
    return result


if __name__ == '__main__':
    sys.exit(integration.run_cli(replay, __doc__, ROOT / 'target/nsm-issuer'))
