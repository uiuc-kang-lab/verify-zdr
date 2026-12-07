#!/usr/bin/env python3
"""Exercise both release profiles offline with caller-supplied reference artifacts.

Set TMPDIR to scratch space for a copy of the packed model and one constructed
EIF. Each profile uses the regular signed validator, including its bootstrap
check. The JSON report identifies the transient development signer. The build,
describe-eif and relay records are fixtures; this command does not boot a guest.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
import zlib

import eif_measurements as eif
import eif_payloads
import gate
import validate_application_release as validator


def require(condition, message):
    if not condition:
        raise ValueError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def size(item):
    return item.stat().st_size if isinstance(item, Path) else len(item)


def newc(entries, first_inode=1):
    """Describe the archive as small headers plus file paths. Payloads stay on disk."""
    parts = []
    for ino, (name, mode, links, data) in enumerate([*entries, ('TRAILER!!!', 0, 1, b'')], first_inode):
        path = name.encode() + b'\0'
        length = size(data)
        require(length < 2**32, 'newc payload exceeds its eight-hex-digit field')
        fields = (ino, mode, 0, 0, links, 0, length, 3, 1, 0, 0, len(path), 0)
        header = b'070701' + ''.join(f'{n:08x}' for n in fields).encode() + path
        parts.extend((header, bytes(-len(header) % 4), data, bytes(-length % 4)))
    parts.append(bytes(-sum(map(size, parts)) % 512))
    return parts


def blocks(item):
    if isinstance(item, Path):
        with item.open('rb') as stream:
            while chunk := stream.read(eif.CHUNK):
                yield chunk
    elif item:
        yield item


def write_eif(boot, image, dest):
    """Write an unsigned reference EIF with separate bootstrap and customer ramdisks."""
    # The published cmdline blob ends in one newline, omitted from the EIF section.
    require((boot/'cmdline').stat().st_size <= 4096, 'unexpected kernel command-line size')
    raw = (boot/'cmdline').read_bytes()
    require(raw.endswith(b'\n') and b'\n' not in raw[:-1], 'expected one published command line')
    bootstrap = [('dev', 0o40755, 2, b'')]
    bootstrap.extend((name, 0o100755, 1, boot/name) for name in eif_payloads.BOOT_FILES)
    customer = [('rootfs/', 0o40755, 2, b'')]
    customer.extend(('rootfs/'+n, 0o100755 if n == 'service' else 0o100644, 1, image/n)
                    for n in eif_payloads.ARTIFACTS)
    customer.extend((('cmd', 0o100644, 1, eif_payloads.COMMAND), ('env', 0o100644, 1, b'')))
    sections = [(eif.KERNEL, [boot/'Image'], (0, 1)), (eif.CMDLINE, [raw[:-1]], (0, 1)),
                (eif.METADATA, [b'{}'], ()), (eif.RAMDISK, newc(bootstrap, 721), (0, 1)),
                (eif.RAMDISK, newc(customer), (0, 2))]
    sizes = [sum(map(size, parts)) for _, parts, _ in sections]
    offsets, position = [], eif.HEADER_SIZE
    for n in sizes:
        offsets.append(position)
        position += eif.SECTION.size + n
    zeros = [0]*(32-len(sections))
    header = (eif.HEADER_PREFIX.pack(b'.eif', 4, 1, 4*1024**3, 2, 0, len(sections))
              + eif.SECTION_TABLE.pack(*offsets, *zeros) + eif.SECTION_TABLE.pack(*sizes, *zeros)
              + bytes(4))
    pcr = [hashlib.sha384() for _ in range(3)]
    crc = zlib.crc32(header)
    with dest.open('wb') as out:
        out.write(header + bytes(4))
        for (kind, parts, registers), length in zip(sections, sizes, strict=True):
            section = eif.SECTION.pack(kind, 0, length)
            out.write(section)
            crc = zlib.crc32(section, crc)
            start = out.tell()
            for part in parts:
                for data in blocks(part):
                    out.write(data)
                    crc = zlib.crc32(data, crc)
                    for index in registers:
                        pcr[index].update(data)
            require(out.tell()-start == length, 'EIF input size changed during assembly')
        out.seek(len(header))
        out.write(struct.pack('>I', crc))
    return {f'PCR{i}': hashlib.sha384(bytes(48)+d.digest()).hexdigest() for i, d in enumerate(pcr)}


def proof_fields(tree, path=''):
    """Bind every proof_sha256 field, including proof dictionaries, to its JSON pointer."""
    if isinstance(tree, dict):
        for key, value in tree.items():
            pointer = path + '/' + key.replace('~', '~0').replace('/', '~1')
            if key == 'proof_sha256':
                yield pointer, value
            yield from proof_fields(value, pointer)
    elif isinstance(tree, list):
        for i, value in enumerate(tree):
            yield from proof_fields(value, f'{path}/{i}')


def preserves(expected, actual):
    """The signed validator may add fields recording the package in which a proof was selected."""
    if type(expected) is not type(actual):
        return False
    if isinstance(expected, dict):
        return all(k in actual and preserves(v, actual[k]) for k, v in expected.items())
    if isinstance(expected, list):
        return len(expected) == len(actual) and all(preserves(a, b) for a, b in zip(expected, actual))
    return expected == actual


def selected_maps(selected, report):
    expected, actual = dict(proof_fields(selected)), dict(proof_fields(report))
    require(expected and canonical(actual) == canonical(expected), 'recursive proof selection differs')
    aliases = {'service_sha256', 'client_sha256', 'public_case', 'tokenizer_files'}
    for key in selected.keys() - aliases:
        require(key in report and preserves(selected[key], report[key]), 'selected proof data differ: '+key)
    evidence = report['evidence_sha256']
    require(evidence and canonical(evidence) == canonical(selected['evidence_sha256']), 'evidence map differs')
    return {'proof_map_sha256': sha256(canonical(actual)), 'proof_map_count': len(actual),
            'evidence_map_sha256': sha256(canonical(evidence)), 'evidence_map_count': len(evidence)}


def generate_signer(temp):
    secret, public = temp/'development-key.pem', temp/'development-public.pem'
    subprocess.run(['openssl', 'genpkey', '-algorithm', 'EC', '-pkeyopt', 'ec_paramgen_curve:P-256',
                    '-out', secret], check=True, capture_output=True)
    subprocess.run(['openssl', 'pkey', '-in', secret, '-pubout', '-out', public], check=True, capture_output=True)
    der = subprocess.check_output(['openssl', 'pkey', '-pubin', '-in', public, '-pubout', '-outform', 'DER'])
    return secret, public, sha256(der)


def sign_fixture(directory, selected, client, pcrs, secret, public):
    measurements = {'HashAlgorithm': 'Sha384', **pcrs}
    (directory/'measurements.json').write_text(json.dumps({'Measurements': measurements}))
    subprocess.run([sys.executable, '-B', gate.ROOT/'tee/nitro/deploy/package.py', 'policy',
                    directory/'image/deployment.json', directory/'measurements.json', directory/'client-policy.json'],
                   check=True)
    files = {n: gate.record(directory/n) for n in gate.RELEASE_FILES}
    require(files['image/model.bf16'] == selected['model'], 'staged model differs from selected profile')
    sources = {n: gate.record(gate.ROOT/n) for n in (*selected['tokenizer_files'],
                                                    'tee/nitro/deploy/Dockerfile', 'models/LICENSE-QWEN')}
    require(all(sources[n]['sha256'] == h for n, h in selected['tokenizer_files'].items()),
            'synthetic source inventory has different tokenizer tables')
    target = 'aarch64-unknown-linux-musl'
    build = {'kind': 'build', 'fixture': 'synthetic build record', 'allow_dirty': False,
             'inputs': {'target': target, 'source': {'dirty': False, 'files': sources},
                        'tokenizer_sha256': gate.tokenizer_digest()},
             'build_command': gate.build_command(target), 'model': files['image/model.bf16'],
             'binaries': {'nitro-service': files['image/service'], 'nitro-relay': files['nitro-relay']}}
    inspection = {'fixture': 'synthetic describe-eif record', 'command': gate.EIF_INSPECT_COMMAND,
                  'exit_code': 0, 'eif': files['service.eif'],
                  'description': {'CheckCRC': True, 'IsSigned': False, 'Measurements': measurements}}
    receipt = directory/'release-receipt.json'
    gate.write_receipt(receipt, {'schema': gate.SCHEMA, 'kind': 'release', 'scope': 'offline development fixture',
                                'build': build, 'artifacts': files, 'trusted_client': client,
                                'eif_inspection': inspection}, secret, public)
    return files, receipt


def qualify(profile, service, client_path, client, boot, directory, secret, public):
    selected = validator.selected_profile(profile)
    require(gate.record(service)['sha256'] == selected['service_sha256'], f'incorrect {profile} service')
    require(client['sha256'] == selected['client_sha256'], 'incorrect trusted client')
    image = directory/'image'
    require((image/'model.bf16').stat().st_size == selected['model']['bytes'], 'incorrect packed model size')
    shutil.copyfile(service, image/'service')
    manifest = {'version': 1, 'executable_sha256': selected['service_sha256'],
                'model_sha256': selected['model']['sha256'], 'tokenizer_sha256': selected['tokenizer_sha256'],
                'model_bytes': selected['model']['bytes']}
    (image/'deployment.json').write_text(json.dumps(manifest, indent=2)+'\n')
    pcrs = write_eif(boot, image, directory/'service.eif')
    files, receipt = sign_fixture(directory, selected, client, pcrs, secret, public)
    command = [sys.executable, '-B', gate.ROOT/'tee/release/validate_application_release.py',
               '--directory', directory, '--verification-key', public, '--trusted-client', client_path,
               '--verify-eif-bootstrap', '--service-profile']
    report = json.loads(subprocess.check_output([*command, profile]))
    require(report['signed_release_sha256'] == sha256(receipt.read_bytes()) and report['service_profile'] == profile,
            'verified receipt or service profile differs')
    require(report['service'] == files['image/service'] and report['trusted_client'] == client
            and report['model'] == files['image/model.bf16'] and report['eif'] == files['service.eif'],
            'validated artifact identity differs')
    require(report['public_reference_case'] == selected['public_case'], 'different public application case')
    require(report['whole_application_proved'] is False and report['live_attestation_checked'] is False
            and report['packaged_policy_bytes_match'] is True, 'wrong evidence scope or policy spelling')
    measured = report['eif_byte_measurements']
    require(report['pcrs'] == pcrs == measured['measurements'], 'verified PCRs differ')
    boot_components = selected['eif_bootstrap_profile']['components']
    require(measured['bootstrap_components'] == boot_components, 'measured reference boot files differ')
    embedded = measured['customer_ramdisk_files']
    require(all(embedded['rootfs/'+n] == files['image/'+n] for n in eif_payloads.ARTIFACTS)
            and embedded['cmd'] == eif_payloads.record(eif_payloads.COMMAND)
            and embedded['env'] == eif_payloads.record(b''), 'measured customer ramdisk differs')
    supervision = report['measured_bootstrap_supervision']
    pid1 = selected['ordinary_worker_teardown']['bootstrap_pid1_supervision']
    require(supervision['init'] == boot_components['init'] and supervision['signed_service'] == files['image/service']
            and supervision['supervision_proof_sha256'] == pid1['proof_sha256']
            and supervision['init']['sha256'] == pid1['init_sha256']
            and supervision['kernel_restart_outcome'] is None and supervision['physical_disposal'] is None,
            'measured PID1 differs from its selected service or proof scope')
    worker_exit = report['measured_worker_exit']
    route = selected['ordinary_worker_teardown']['conditional_guest_worker_exit']
    require(worker_exit['kernel'] == boot_components['kernel'] and worker_exit['signed_service'] == files['image/service']
            and worker_exit['kernel_exit_proof_sha256'] == route['proof_sha256']
            and worker_exit['syscall_number'] == 94 and worker_exit['worker_status_argument'] == 0
            and worker_exit['bytes_in_page_range_request'] == 8168
            and all(worker_exit[key] is True for key in ('requires_reached_ordinary_mm_cut',
                    'last_mm_user_required_for_unmap', 'requires_stack_vma_in_same_mm'))
            and worker_exit['worker_exit_observed'] is False and worker_exit['physical_disposal'] is None,
            'measured kernel and service differ from the conditional worker exit proof or its scope')
    page = selected['ordinary_worker_teardown']['conditional_guest_worker_present_pte']
    measured_page = worker_exit['conditional_resident_stack_page']
    require(measured_page == {'present_pte_proof_sha256': page['proof_sha256'], 'page_bytes': 4096, 'pte_bytes': 8,
                              'requires_reached_present_user_pte': True, 'later_segment_requires_reached_cursor': True,
                              'remote_tlb_invalidation_proved': False, 'all_aliases_revoked': False},
            'measured resident stack page differs from its conditional PTE proof or scope')
    switch = selected['ordinary_worker_teardown']['conditional_guest_worker_context_switch']
    require(worker_exit['conditional_cpu_switch'] == {
                'context_switch_proof_sha256': switch['proof_sha256'],
                'requires_completed_serialized_rollover': True, 'requires_cpu_in_possible_mask': True,
                'pending_cpu_local_vmalle1_before_incoming_ttbr': True,
                'hardware_tlb_effect_assumed': True, 'safe_reuse_proved': False},
            'measured context switch differs from its local invalidation proof or scope')
    maps = selected_maps(selected, report)
    opposite = 'framed' if profile == 'original' else 'original'
    negative = subprocess.run([*command, opposite], capture_output=True, text=True)
    require(negative.returncode != 0 and f'full {opposite} service ELF' in negative.stderr,
            f'{profile} package failed to reject the opposite profile at the service check: {negative.stderr[-500:]}')
    return {'eif': report['eif'], 'pcrs': pcrs, 'signed_release_sha256': report['signed_release_sha256'],
            'receipt_signature_sha256': gate.digest(Path(str(receipt)+'.sig')),
            'service': report['service'], 'client': client, 'model': report['model'],
            'measured_pid1': supervision['init'], 'measured_worker_exit': worker_exit,
            'boot_components': measured['bootstrap_components'],
            'tokenizer_sha256': report['tokenizer_sha256'], 'opposite_profile_rejected': opposite, **maps}


def check_pair(profiles):
    original, framed = profiles['original'], profiles['framed']
    require(original['service']['sha256'] != framed['service']['sha256'], 'both profiles selected the same service')
    for field in ('client', 'model', 'tokenizer_sha256', 'boot_components'):
        require(original[field] == framed[field], 'reference profiles have different '+field)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for n in ('original-service', 'framed-service', 'trusted-client', 'model', 'boot-dir'):
        p.add_argument('--'+n, type=Path, required=True)
    args = p.parse_args()
    client = gate.record(args.trusted_client)
    with tempfile.TemporaryDirectory(prefix='reference-release-') as temp:
        scratch = Path(temp)
        secret, public, pin = generate_signer(scratch)
        directory = scratch/'package'
        image = directory/'image'
        image.mkdir(parents=True)
        shutil.copyfile(args.model, image/'model.bf16')
        shutil.copyfile(gate.ROOT/'tee/nitro/deploy/Dockerfile', image/'Dockerfile')
        shutil.copyfile(gate.ROOT/'models/LICENSE-QWEN', image/'MODEL-LICENSE')
        (directory/'nitro-relay').write_bytes(b'fixture-only relay; never executed\n')
        profiles = {name: qualify(name, service, args.trusted_client, client, args.boot_dir, directory, secret, public)
                    for name, service in (('original', args.original_service), ('framed', args.framed_service))}
    check_pair(profiles)
    print(json.dumps({'schema': 'reference-release-exercise-v1',
                      'fixture': {'eif': 'constructed unsigned EIF', 'build': 'synthetic build record',
                                  'inspection': 'synthetic describe-eif record', 'relay': 'fixture only',
                                  'signer': 'transient P-256 development key'},
                      'live_attestation_checked': False, 'production_release': False, 'whole_application_proved': False,
                      'signer_spki_der_sha256': pin, 'profiles': profiles}, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
