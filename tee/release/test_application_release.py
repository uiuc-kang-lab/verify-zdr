"""Exercise release selection using temporary developer keys and small stand-in artifacts."""
import copy
import gzip
import hashlib
import importlib.util
import json
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path
from types import SimpleNamespace
import unittest
import zlib
from unittest.mock import patch

import eif_measurements
import eif_payloads
from exercise_reference_releases import selected_maps
import gate
import test_gate
import validate_application_release as qualified

spec = importlib.util.spec_from_file_location('application_test_package', gate.ROOT / 'tee/nitro/deploy/package.py')
package = importlib.util.module_from_spec(spec)
spec.loader.exec_module(package)


# Golden PCRs for the section contents below, checked with AWS's SHA-384
# EifHasher and section dispatch at image-format v0.8.1.
EIF_PCRS = {
    'PCR0': 'd6f46b498f33e96d59b1d9e82a9a2d8db46b4d9c84e71799194505d068f7fdc1318dbe097c9989eeb2fae84c8591687e',
    'PCR1': '0f12596c83fbb3ccf18149c219676ba797a904f84c3879768353bddb645512e9756a1aa7c115accfc0032b7e12257b30',
    'PCR2': '61cf5a6ea4ae1fc78472a7bc242f88641c1e47df9feacb7607a73343c381c8979b9d0dbd5110c9c50e9269cbe098de3c',
}
EIF_PARTS = ((1, b'kernel-reference\x00\xff'), (2, b'console=ttyS0'), (5, b'{}'),
             (3, b'bootstrap'), (3, b'payload-one'), (3, b'payload-two'))


def fixture_eif(parts=EIF_PARTS):
    # Small marker sections in the fixed big-endian v4 envelope.
    offsets, sizes, contents = [], [], bytearray()
    for kind, data in parts:
        offsets.append(548 + len(contents))
        sizes.append(len(data))
        contents.extend(struct.pack('>HHQ', kind, 0, len(data)) + data)
    pad = [0] * (32 - len(parts))
    header = struct.pack('>4sHHQQHH32Q32QI', b'.eif', 4, 1, 1024**3, 2, 0, len(parts),
                         *offsets, *pad, *sizes, *pad, 0)
    return header + struct.pack('>I', zlib.crc32(contents, zlib.crc32(header))) + contents


def newc(entries):
    archive = bytearray()
    for ino, (name, mode, data, links) in enumerate([*entries, ('TRAILER!!!', 0, b'', 1)], 721):
        name = name.encode() + b'\0'
        fields = (ino, mode, 0, 0, links, 0, len(data), 3, 1, 0, 0, len(name), 0)
        archive += b'070701' + ''.join(f'{n:08x}' for n in fields).encode() + name
        archive += bytes(-len(archive) % 4) + data
        archive += bytes(-len(archive) % 4)
    return bytes(archive) + bytes(-len(archive) % 512)


def customer_entries(payloads):
    return [('rootfs/', 0o40755, b'', 2),
            *((f'rootfs/{name}', 0o100755 if name == 'service' else 0o100644, data, 1)
              for name, data in payloads.items()),
            ('cmd', 0o100644, b'/service\n', 1), ('env', 0o100644, b'', 1)]


def payload_sections(bootstrap, customer):
    parts = (*EIF_PARTS[:3], (3, bootstrap), (3, customer))
    merged = [b''.join(p for k, p in parts if k in (1, 2, 3)),
              parts[0][1] + parts[1][1] + bootstrap, customer]
    pcrs = {f'PCR{i}': hashlib.sha384(bytes(48) + hashlib.sha384(buf).digest()).hexdigest()
            for i, buf in enumerate(merged)}
    return parts, pcrs


class SelectedReleaseTests(unittest.TestCase):
    def test_embedded_files(self):
        members = {name: name.encode() for name in eif_payloads.ARTIFACTS}
        artifacts = {'image/' + key: eif_payloads.record(value) for key, value in members.items()}
        entries = customer_entries(members)
        bootstrap = newc([('init', 0o100755, b'init', 1)])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'service.eif'

            def check(customer, initial=bootstrap, extra=()):
                parts, pcrs = payload_sections(initial, customer)
                path.write_bytes(fixture_eif((*parts, *extra)))
                return eif_measurements.verify(path, gate.record(path), pcrs, False, payload_artifacts=artifacts)

            good = newc(entries)
            with patch.object(eif_payloads, 'check_ramdisk', return_value={}):
                with self.assertRaisesRegex(ValueError, 'unconsumed bytes in EIF section'):
                    check(good)
            with patch.object(eif_measurements, 'CHUNK', 3):
                report = check(good)
            self.assertEqual(report['customer_ramdisk_files']['rootfs/model.bf16'], artifacts['image/model.bf16'])
            failures = [
                (entries[1:] + [('rootfs', 0o100644, b'', 1)], 'layout'),
                (entries + [('./rootfs/service', 0o100755, b'service', 1)], 'duplicate'),
                (entries + [('rootfs/../cmd', 0o100644, b'', 1)], 'ambiguous'),
                (entries + [('rootfs/service/x', 0o100644, b'', 1)], 'layout'),
                (entries + [('other', 0o120777, b'cmd', 1)], 'single-link'),
                (entries[:-1], 'missing'), (entries[:-2] + [('cmd', 0o100644, b'/others!\n', 1), entries[-1]], 'digest'),
            ]
            for name, mode, data, links, reason in (
                    ('rootfs/model.bf16', 0o100644, b'XXXXXXXXXX', 1, 'digest'),
                    ('rootfs/service', 0o100644, b'service', 1, 'execute'),
                    ('rootfs/service', 0o100755, b'service', 2, 'single-link'),
                    ('rootfs/service', 0o040755, b'', 2, 'directory'),
                    ('rootfs/service', 0o120777, b'other', 1, 'single-link')):
                failures.append(([item if item[0] != name else (name, mode, data, links) for item in entries], reason))
            for changed, reason in failures:
                with self.subTest(reason=reason, entries=changed), self.assertRaisesRegex(ValueError, reason):
                    check(newc(changed))
            for blob, reason in ((good + good, 'after newc'), (good[:60], 'exceeds'),
                                 (b'\x1f\x8b' + good[2:], 'newc header')):
                with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                    check(blob)
            with self.assertRaisesRegex(ValueError, 'shadows'):
                check(good, newc([('rootfs/model.bf16', 0o100644, b'prior', 1)]))
            with self.assertRaisesRegex(ValueError, 'exactly one'):
                check(good, extra=((3, good),))

    def test_supervision_join_uses_measured_init_command_and_service(self):
        for name in ('original', 'framed'):
            selected = qualified.selected_profile(name)
            teardown = selected['ordinary_worker_teardown']
            init = selected['eif_bootstrap_profile']['components']['init']
            service = {'sha256': selected['service_sha256'], 'bytes': 100}
            command = eif_payloads.record(eif_payloads.COMMAND)
            archive = {'rootfs/service': service, 'cmd': command}
            measurements = {'bootstrap_components': {'init': init}, 'customer_ramdisk_files': archive}
            def join():
                return qualified.matched_bootstrap_supervision(teardown, measurements, service)
            self.assertEqual(join()['linux_reboot_command'], 0x01234567)
            self.assertEqual(join()['init'], init)
            self.assertIsNone(join()['kernel_restart_outcome'])
            stopped = teardown['conditional_stopped_enclave_epoch_custody']
            binding = join()['conditional_stopped_enclave_epoch_custody'].copy()
            self.assertEqual(binding.pop('custody_proof_sha256'), stopped['proof_sha256'])
            self.assertEqual(binding, {k: v for k, v in stopped.items() if k != 'proof_sha256'})
            self.assertEqual(selected_maps(selected, {**selected, 'measured_bootstrap_supervision': join()}),
                             selected_maps(selected, selected))
            with patch.dict(stopped, init_sha256='00' * 32):
                with self.assertRaisesRegex(ValueError, 'stopped enclave custody'):
                    join()
            for field, key in [(measurements['bootstrap_components'], 'init'), (archive, 'cmd'),
                               (archive, 'rootfs/service')]:
                with self.subTest(profile=name, member=key), patch.dict(field, {key: eif_payloads.record(b'other')}):
                    with self.assertRaisesRegex(ValueError, 'measured bootstrap and command'):
                        join()
            other_service = eif_payloads.record(b'another service')
            with patch.dict(archive, {'rootfs/service': other_service}):
                with self.assertRaisesRegex(ValueError, 'measured bootstrap and command'):
                    qualified.matched_bootstrap_supervision(teardown, measurements, other_service)

    def test_worker_exit_matches_measured_kernel_and_worker_service(self):
        for name in ('original', 'framed'):
            selected = qualified.selected_profile(name)
            teardown = selected['ordinary_worker_teardown']
            kernel = selected['eif_bootstrap_profile']['components']['kernel']
            service = {'sha256': selected['service_sha256'], 'bytes': 100}
            boot = {'kernel': kernel}
            files = {'rootfs/service': service}
            measurements = {'bootstrap_components': boot, 'customer_ramdisk_files': files}
            def join():
                return qualified.matched_worker_exit(teardown, measurements, service)
            self.assertEqual(join()['kernel'], kernel)
            self.assertEqual(join()['signed_service'], service)
            self.assertEqual(join()['bytes_in_page_range_request'], 8168)
            page = teardown['conditional_guest_worker_present_pte']
            switch = teardown['conditional_guest_worker_context_switch']
            self.assertEqual(join()['conditional_cpu_switch']['context_switch_proof_sha256'], switch['proof_sha256'])
            for field in ('service_sha256','kernel_sha256','previous_proof_sha256'):
                with self.subTest(profile=name, field=field), patch.dict(switch, {field: '00' * 32}):
                    with self.assertRaisesRegex(ValueError, 'context switch proof'):
                        join()
            measured_page = join()['conditional_resident_stack_page']
            self.assertEqual(measured_page['present_pte_proof_sha256'], page['proof_sha256'])
            self.assertFalse(measured_page['remote_tlb_invalidation_proved'])
            for field in ('service_sha256', 'kernel_sha256', 'previous_proof_sha256'):
                with self.subTest(profile=name, field=field), patch.dict(page, {field: '00' * 32}):
                    with self.assertRaisesRegex(ValueError, 'resident page proof'):
                        join()
            self.assertFalse(join()['worker_exit_observed'])
            self.assertIsNone(join()['physical_disposal'])
            for record, key in [(boot, 'kernel'), (files, 'rootfs/service')]:
                with self.subTest(profile=name, member=key), patch.dict(record, {key: eif_payloads.record(b'other')}):
                    with self.assertRaisesRegex(ValueError, 'worker exit proof'):
                        join()
            other_service = eif_payloads.record(b'another service')
            with patch.dict(files, {'rootfs/service': other_service}):
                with self.assertRaisesRegex(ValueError, 'worker exit proof'):
                    qualified.matched_worker_exit(teardown, measurements, other_service)

    def test_reference_bootstrap_sources_and_scope(self):
        key = qualified.EIF_BOOTSTRAP_IDENTITY
        parent = qualified.EIF_MEASUREMENT_STREAM
        evidence = {k: json.loads((gate.ROOT / k).read_bytes()) for k in (key, parent)}
        selected = qualified.selected_eif_bootstrap_profile(evidence)
        self.assertEqual(selected['proof_sha256'], qualified.RECEIPTS[key])
        for target, field, value in (
                (evidence[key]['components']['init'], 'sha256', '00' * 32),
                (evidence[key], 'command_line', 'different'),
                (evidence[key]['scope'], 'kernel_execution_observed', True),
                (evidence[key]['parents_sha256'], parent, 'ff' * 32)):
            with self.subTest(field=field), patch.dict(target, {field: value}):
                with self.assertRaisesRegex(ValueError, 'bootstrap'):
                    qualified.selected_eif_bootstrap_profile(evidence)

    def test_eif_stream_proof_matches_reader_and_scope(self):
        path = qualified.EIF_MEASUREMENT_STREAM
        proof = json.loads((gate.ROOT / path).read_bytes())
        for profile in ('original', 'framed'):
            self.assertEqual(qualified.selected_profile(profile)['eif_measurement_stream']['proof_sha256'],
                             qualified.RECEIPTS[path])
        for obj, edits in [(proof, {'theorem': 'unrelated'}),
                           (proof['scope'], {'all_finite_partitions': False, 'hardware_measurement_observed': True}),
                           (proof['inputs_sha256'], {'tee/release/eif_measurements.py': '00' * 32})]:
            for name, changed in edits.items():
                with self.subTest(field=name), patch.dict(obj, {name: changed}):
                    with self.assertRaisesRegex(ValueError, 'EIF measurement stream proof'):
                        qualified.selected_eif_measurement_stream({path: proof})

    def test_independent_eif_measurements(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'service.eif'

            def check(blob, *, record=None, pcrs=EIF_PCRS, signed=False):
                path.write_bytes(blob)
                return eif_measurements.verify(path, record or gate.record(path), pcrs, signed)

            image = fixture_eif()
            with patch.object(eif_measurements, 'CHUNK', 1):
                self.assertEqual(check(image)['measurements'], EIF_PCRS)
            self.assertEqual(check(image)['ramdisks'], 3)
            signature_marker = fixture_eif(EIF_PARTS + ((4, b'signature-section-marker'),))
            self.assertEqual(check(signature_marker, signed=True)['measurements'], EIF_PCRS)
            for position in (6, 26, 28, 284, 544, 548):
                changed = bytearray(image)
                changed[position] ^= 1
                with self.subTest(position=position), self.assertRaises(ValueError):
                    check(changed)
            for blob, message in ((image[:-1], 'exceeds'), (image + b'x', 'signed artifact'),
                                  (signature_marker, 'signature'), (fixture_eif(EIF_PARTS + ((5, b'{}'),)), 'metadata'),
                                  (fixture_eif(EIF_PARTS[:-2]), 'application ramdisk'),
                                  (fixture_eif(EIF_PARTS[:-1] + ((3, b'other-bytes'),)), 'approved PCRs'),
                                  (fixture_eif(EIF_PARTS[:3] + tuple(reversed(EIF_PARTS[3:]))), 'approved PCRs')):
                with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                    check(blob)
            with self.assertRaisesRegex(ValueError, 'signed artifact'):
                check(image, record={'bytes': len(image), 'sha256': '00' * 32})
            with self.assertRaisesRegex(ValueError, 'approved PCRs'):
                check(image, pcrs=EIF_PCRS | {'PCR1': 'ff' * 48})

    def test_live_check_uses_signed_snapshots_and_exact_response(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            client, policy = directory / 'client', directory / 'client-policy.json'
            client.write_bytes(b'development-client')
            policy.write_bytes(b'development-policy')
            case = qualified.selected_profile('original')['public_case']
            selection = {'trusted_client': gate.record(client), 'client_policy_sha256': gate.digest(policy)}
            relay = '127.0.0.1:1'

            def run():
                return qualified.observe_session(directory, client, selection, case, relay)

            def substitute_after_snapshot(command, **kwargs):
                client.write_bytes(b'new-client')
                policy.write_bytes(b'new-policy')
                exe, config, host, tokens = command
                self.assertEqual((exe.read_bytes(), config.read_bytes()), (b'development-client', b'development-policy'))
                self.assertEqual((host, tokens, kwargs['input']), (relay, '8', b'What is 2 + 2?'))
                return subprocess.CompletedProcess(command, 0, stdout=b'2 + 2 = 4.')

            with patch.object(subprocess, 'run', side_effect=substitute_after_snapshot):
                self.assertEqual(run()['completed_response'], '2 + 2 = 4.')
            with patch.object(subprocess, 'run') as launch:
                with self.assertRaisesRegex(ValueError, 'client changed'):
                    run()
                client.write_bytes(b'development-client')
                with self.assertRaisesRegex(ValueError, 'policy changed'):
                    run()
                launch.assert_not_called()
            policy.write_bytes(b'development-policy')
            outcomes = ((1, b'2 + 2 = 4.', 'exit 1'),
                        (0, b'2 + 2 = 4', 'output differs'),
                        (0, b'2 + 2 = 4.\n', 'output differs'))
            for status, output, error in outcomes:
                process = subprocess.CompletedProcess([], status, stdout=output)
                with self.subTest(status=status, output=output), patch.object(subprocess, 'run', return_value=process):
                    with self.assertRaisesRegex(ValueError, error):
                        run()
            with patch.object(subprocess, 'run', side_effect=subprocess.TimeoutExpired([], 3600)):
                with self.assertRaisesRegex(ValueError, 'timed out'):
                    run()

    def test_repository_evidence_agrees(self):
        original = qualified.selected_profile('original')
        framed = qualified.selected_profile('framed')
        self.assertNotEqual(original['service_sha256'], framed['service_sha256'])
        self.assertEqual(original['model_loader_sha256'], framed['model_loader_sha256'])
        self.assertIn('OWNED_LOADER_RELEASE_CHECKPOINT', framed['model_loader_sha256'])
        self.assertIn('OWNED_LOADER_SHA256_ACCEPT', original['model_loader_sha256'])
        self.assertEqual(original['client_sha256'], framed['client_sha256'])
        self.assertEqual(original['tokenizer_sha256'], gate.tokenizer_digest())
        self.assertEqual(set(original['service_constructor_and_agreement_sha256']),
                         {qualified.CONSTRUCTOR, qualified.AGREEMENT})
        self.assertEqual(framed['service_constructor_and_agreement_sha256'], {})
        self.assertNotIn(qualified.CONSTRUCTOR, framed['evidence_sha256'])
        for profile in (original, framed):
            for receipt in (qualified.BOOTSTRAP, qualified.HARDEN, qualified.LIFECYCLE, qualified.NSM_REQUEST,
                            qualified.ACCEPTED_SOCKET, qualified.RESPONSE_FRAME, qualified.CLIENT_APPLICATION_VERDICT,
                            qualified.CLIENT_APPLICATION_SOURCE, qualified.SERVICE_RECEIPT, qualified.CLIENT_HANDOFF,
                            qualified.SERVICE_HANDOFF, qualified.CLIENT_REQUEST_SEAL, qualified.RESPONSE_RECORD):
                self.assertEqual(profile['evidence_sha256'][receipt], qualified.RECEIPTS[receipt])
            self.assertIn(qualified.AGREEMENT, profile['evidence_sha256'])
            self.assertIn(qualified.STANDARD_WRITER, profile['evidence_sha256'])
        for name, profile in (('original', original), ('framed', framed)):
            first = profile['first_flight_stream']
            self.assertEqual((first['service_elf_sha256'], first['client_elf_sha256']),
                             (profile['service_sha256'], profile['client_sha256']))
            self.assertEqual(first['frame_prefix_hex'], '00000030')
            self.assertEqual(set(first['report_sha256']), {qualified.FIRST_FLIGHT_CLIENT,
                             qualified.FIRST_FLIGHT_RESPONDER, qualified.FLIGHT_STREAM})
            verdict = first['service_tag_verdict']
            self.assertEqual((verdict['service_elf_sha256'], verdict['source_kernel_elf_sha256']),
                             (profile['service_sha256'], original['service_sha256']))
            self.assertEqual((verdict['received_tag_bytes'], verdict['cleared_key_bytes'], verdict['mismatch_worker_error'],
                              verdict['response_header_hex'], verdict['response_bytes']), (16, 32, 4, '00000030', 48))
            self.assertEqual(tuple(verdict['statements_sha256']), qualified.FIRST_FLIGHT_EXPORTS)
            ingress = first['client_response_ingress']
            self.assertEqual(ingress['service_elf_sha256'], profile['service_sha256'])
            self.assertEqual(ingress['client_elf_sha256'], profile['client_sha256'])
            self.assertEqual(ingress['frame_report_sha256'], verdict['response_frame_report_sha256'])
            self.assertEqual((ingress['syscall'], ingress['reader_handoff']['tag_range']), (207, [32, 48]))
            application = profile['application_receipt_verdict']
            self.assertEqual((application['service_elf_sha256'], application['client_elf_sha256']),
                             (profile['service_sha256'], profile['client_sha256']))
            self.assertEqual(application['frame_machine_report_sha256'], ingress['frame_report_sha256'])
            self.assertEqual((application['receipt_header_hex'], application['receipt_digest_bytes']), ('00000020', 32))
            self.assertEqual((application['client_cuts']['receipt_attempt'], application['service_accept']),
                             ('0x382964', '0xb05da4'))
            self.assertEqual((application['authenticated_invalid_private_error'], application['receipt_write_private_io_error'],
                              application['service_protocol_error']), (2, 3, 4))
            self.assertTrue(application['valid_nonzero_status_attempts_receipt'])
            socket = profile['service_accepted_socket']
            self.assertEqual((socket['accept_syscall'], socket['observer_cases']), (242, 16))
            self.assertEqual((socket['request_reader'], socket['response_writer'], socket['receipt_reader']),
                             ('0xb05c8c', '0xb05d28', '0xb05d6c'))
            nsm = profile['service_nsm_request']
            reports = json.loads((gate.ROOT / qualified.NSM_REQUEST).read_bytes())['profiles']
            self.assertEqual(nsm['report_sha256'], reports[name]['cli_output_sha256'])
            self.assertEqual((nsm['entry'], nsm['stopped_before'], nsm['binding_bytes'],
                              nsm['request_bytes'], nsm['response_capacity']),
                             ('0xb139a4', '0xb891ac', 32, 77, 12288))
            transport = profile['service_transport_open']
            public = transport['public_entry_to_public_return']
            complete = json.loads((gate.ROOT / qualified.COMPLETE_OPEN).read_bytes())
            client = profile['client_second_flight']
            self.assertEqual((public['pc'], public['admitted_payload_bytes'], public['service_maximum_payload_bytes'],
                              public['native_call_premises']), ('0xb41eac', [1, 65519], 16401, 0))
            self.assertEqual(public['statements_sha256'], complete['common_results']['statements_sha256'])
            self.assertEqual(public['proof_report_sha256'], complete['images'][name]['proof_report_sha256'])
            self.assertEqual(public['copy_vector_report_sha256'], complete['images'][name]['copy_vector_report_sha256'])
            self.assertEqual(tuple(client['statements_sha256']), qualified.CLIENT_EXPORTS)
            self.assertEqual((client['send_key'], client['receive_key'], client['client_elf_sha256']),
                             ('T1', 'T2', profile['client_sha256']))
            self.assertEqual(client['paired_socket_reference_service_sha256'], original['service_sha256'])
            owner = profile['service_first_request_key_origin']
            self.assertEqual((owner['receive_key'], owner['nonce'], owner['associated_data_bytes']), ('T1', 0, 0))
            self.assertEqual((owner['wire_bytes'], owner['service_elf_sha256']), ([25, 16417], profile['service_sha256']))
            self.assertEqual(owner['open_statement_sha256'], public['statements_sha256']['CANDIDATE_SNOW_OPEN_PUBLIC'])
            if name == 'framed':
                self.assertNotIn(qualified.RESPONDER_OWNER, profile['evidence_sha256'])
                self.assertEqual(owner['report_sha256'], qualified.RECEIPTS[qualified.FRAMED_OWNER])
                self.assertEqual(owner['reference_service_sha256'], original['service_sha256'])
                self.assertEqual(owner['rebound_native_snapshots'], 119)
                self.assertEqual(owner['issued_offer_document_bytes'], [1, 12262])
            else:
                self.assertNotIn(qualified.FRAMED_OWNER, profile['evidence_sha256'])
            entry, verdict = transport['public_entry'], transport['detached_entry_to_public_return']
            self.assertEqual((entry['pc'], verdict['pc']), ('0xb41eac', '0xb446c0'))
            self.assertEqual(set(verdict['statements_sha256']),
                             {'CANDIDATE_SNOW_TRANSPORT_OPEN_BYTES', 'CANDIDATE_SNOW_TRANSPORT_OPEN_VERDICT'})
            receipt = json.loads((gate.ROOT / qualified.OPEN_VERDICT).read_bytes())['images'][name]
            self.assertEqual(verdict['static_report_sha256'], receipt['verdict_report_sha256'])
            self.assertEqual(transport['public_entry_vector_report_sha256'],
                             receipt['accepted_and_altered_tag_vector_report_sha256'])
        for name, digest in original['tokenizer_files'].items():
            self.assertEqual(gate.digest(gate.ROOT / name), digest)

    def test_service_constructor_return_matches_qualified_entry(self):
        q = qualified
        evidence = {key: json.loads((gate.ROOT / key).read_bytes()) for key in
                    (q.CONSTRUCTOR, q.SERVICE_CONSTRUCTOR_PROFILE_TRANSFER, q.RESPONDER_CALLER_SEPARATION, q.FRAMED_OWNER)}
        transfer = evidence[q.SERVICE_CONSTRUCTOR_PROFILE_TRANSFER]
        for name in ('original', 'framed'):
            service = transfer['profiles'][name]['release']['sha256']
            result = q.selected_service_constructor_return(name, service, evidence)
            self.assertEqual(result['service_sha256'], service)
            self.assertEqual(result['statement_sha256'], evidence[q.CONSTRUCTOR]['statement_sha256'][result['statement']])
            proof = q.CONSTRUCTOR if name == 'original' else q.SERVICE_CONSTRUCTOR_PROFILE_TRANSFER
            self.assertEqual(result['proof_sha256'], q.RECEIPTS[proof])
            if name == 'framed':
                self.assertTrue(result['requires_separation_of_six_dynamic_entry_reads'])
        framed_service = transfer['profiles']['framed']['release']['sha256']
        changes = (
            (transfer, 'runtime_byte_reads', []),
            (transfer['parent'], 'statement_sha256', '0' * 64),
            (transfer['profiles']['framed']['release'], 'constructor_fixed_binding_sha256', '0' * 64),
        )
        for row, key, replacement in changes:
            with self.subTest(key=key), patch.dict(row, {key: replacement}):
                with self.assertRaisesRegex(ValueError, 'service constructor return'):
                    q.selected_service_constructor_return('framed', framed_service, evidence)

        caller = evidence[q.RESPONDER_CALLER_SEPARATION]
        with patch.dict(caller, {'active_stack_frame_bytes': 0}):
            with self.assertRaisesRegex(ValueError, 'constructor caller'):
                q.selected_service_constructor_return('framed', framed_service, evidence)

    def test_local_proof_substitution_is_rejected(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(gate, 'ROOT', Path(tmp)):
            path = gate.ROOT / qualified.APPLICATION
            path.parent.mkdir(parents=True)
            path.write_text('{}')
            with self.assertRaisesRegex(ValueError, 'evidence changed'):
                qualified.selected_profile('original')

    def test_repinned_evidence_must_still_select_the_same_proofs(self):
        # An internally inconsistent evidence update can have the expected file hash.
        cases = (
            (qualified.NSM_REQUEST, ('profiles', 'original', 'elf_sha256'), 'NSM request selects a different'),
            (qualified.BOOTSTRAP, ('images', 'original', 'elf_sha256'), 'bootstrap and lifecycle'),
            (qualified.BOOTSTRAP, ('predecessors_sha256', qualified.HARDEN), 'bootstrap and lifecycle'),
            (qualified.BOOTSTRAP, ('predecessors_sha256', qualified.LIFECYCLE), 'bootstrap and lifecycle'),
            (qualified.BOOTSTRAP, ('common', 'controller', 'pc'), 'bootstrap and lifecycle'),
            (qualified.LIFECYCLE, ('elf_sha256', 'original'), 'bootstrap and lifecycle'),
            (qualified.HARDEN, ('images', 'original', 'elf_sha256'), 'bootstrap and lifecycle'),
            (qualified.OWNED_LOADER, ('images', 'original', 'elf_sha256'), 'model loader proof'),
            (qualified.OWNED_LOADER, ('model', 'sha256'), 'model loader proof'),
            (qualified.LOADER_SHA, ('images', 'original', 'service_sha256'), 'numerical model loader'),
            (qualified.LOADER_SHA, ('images', 'original', 'provider_role'), 'numerical model loader'),
            (qualified.LOADER_SHA, ('images', 'original', 'approved_digest_le_word'), 'numerical model loader'),
            (qualified.LOADER_SHA, ('call', 'sha_return_pc'), 'numerical model loader'),
            (qualified.LOADER_SHA, ('call', 'sha_iv_loaded_hex'), 'numerical model loader'),
            (qualified.LOADER_SHA, ('policy_decision_statement',), 'numerical model loader'),
            (qualified.LOADER_SHA, ('sha256_provider_theorem_sha256',), 'numerical model loader'),
            (qualified.LOADER_SHA, ('production_model', 'sha256'), 'numerical model loader'),
            (qualified.NUMERICAL_SHA, ('vectors', 'candidate', 'production_sha256'), 'numerical model loader'),
            (qualified.OWNED_LOADER, ('application_result_sha256',), 'model loader proof'),
            (qualified.TRANSPORT_OPEN, ('images', 'original', 'elf_sha256'), 'service evidence'),
            (qualified.TRANSPORT_OPEN, ('source_inputs_sha256', qualified.TRANSPORT), 'service evidence'),
            (qualified.OPEN32, ('verified_inputs', qualified.TRANSPORT_OPEN), 'transport open selects a different predecessor'),
            (qualified.OPEN_LENGTH, ('verified_inputs', qualified.OPEN32), 'transport open selects a different predecessor'),
            (qualified.OPEN_VERDICT, ('verified_inputs', qualified.OPEN_LENGTH), 'transport open selects a different predecessor'),
            (qualified.OPEN_VERDICT, ('images', 'original', 'elf_sha256'), 'transport open selects a different service'),
            (qualified.OPEN_VERDICT, ('qualified_dependencies', '12_export_log_sha256'), 'kernel proofs disagree'),
            (qualified.OPEN_VERDICT, ('qualified_dependencies', 'length_source_commit'), 'kernel proofs disagree'),
            (qualified.OPEN_VERDICT, ('independent_cumulative_execution', 'matching_receipt', 'exports_log_sha256'), 'kernel proofs disagree'),
            (qualified.PUBLIC_OPEN, ('detached_predecessor_sha256',), 'public Snow wrapper selects'),
            (qualified.COMPLETE_OPEN, ('public_predecessor_sha256',), 'public Snow wrapper selects'),
            (qualified.CLIENT_SECOND, ('client_elf',), 'client second-flight image'),
            (qualified.CLIENT_SECOND, ('original_service_elf',), 'client second-flight image'),
            (qualified.CLIENT_SECOND, ('sources', qualified.RESPONDER_OWNER), 'client second-flight image'),
            (qualified.CLIENT_SECOND, ('native_hol', 'statement_sha256', qualified.CLIENT_EXPORTS[-1]), 'statement hashes'),
            (qualified.RESPONDER_OWNER, ('service_elf',), 'client second-flight image'),
            (qualified.CLIENT_RECEIPT, ('predecessor', 'images', 'original'), 'client receipt theorem'),
            (qualified.CLIENT_RECEIPT, ('predecessor', 'sha256'), 'client receipt theorem'),
            (qualified.X25519, ('selected_client_source',), 'client proof selections'),
            (qualified.STANDARD_WRITER, ('native_return_evidence_sha256',), 'different native or reference'),
            (qualified.STANDARD_WRITER, ('service_reference_evidence_sha256',), 'different native or reference'),
            (qualified.WRITER, ('selected_client_source',), 'client proof selections'),
            (qualified.CONSTRUCTOR, ('elf_sha256',), 'service constructor and agreement'),
            (qualified.AGREEMENT, ('elf_sha256',), 'service constructor and agreement'),
            (qualified.CONSTRUCTOR, ('joint_kernel_log_sha256',), 'service constructor and agreement'),
            (qualified.X25519, ('elf_sha256',), 'client proof selections'),
        )
        for name, fields, expected in cases:
            with self.subTest(name=name, fields=fields), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                for record in (*qualified.RECEIPTS, qualified.QWEN, qualified.OPEN_LOG, qualified.CLIENT_LOG, qualified.CLIENT_OPEN_LOG,
                               qualified.FIRST_FLIGHT_KERNEL, qualified.FIRST_FLIGHT_COLD):
                    path = root / record
                    path.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(gate.ROOT / record, path)
                path = root / name
                data = json.loads(path.read_bytes())
                parent = data
                for field in fields[:-1]:
                    parent = parent[field]
                parent[fields[-1]] = '0' * len(parent[fields[-1]])
                path.write_text(json.dumps(data))
                with patch.dict(qualified.RECEIPTS, {name: gate.digest(path)}), patch.object(gate, 'ROOT', root):
                    with self.assertRaisesRegex(ValueError, expected):
                        qualified.selected_profile('original')

    def test_first_flight_requires_consistent_native_and_public_proofs(self):
        keys = (qualified.FIRST_FLIGHT_CLIENT, qualified.FIRST_FLIGHT_RESPONDER, qualified.FLIGHT_STREAM,
                qualified.FLIGHT_HISTORY, qualified.QUERY_DRIVER, qualified.OFFER_WIRE, qualified.FIRST_FLIGHT_RECV,
                qualified.FIRST_FLIGHT_VERDICT, qualified.RESPONSE_FRAME, qualified.SECOND_FLIGHT_INGRESS,
                qualified.CLIENT_OPEN)
        evidence = {k: json.loads((gate.ROOT / k).read_bytes()) for k in keys}
        send = evidence[qualified.FIRST_FLIGHT_CLIENT]
        receive = evidence[qualified.FIRST_FLIGHT_RESPONDER]['images']
        proof = evidence[qualified.FLIGHT_STREAM]
        for profile, other in (('original', 'framed'), ('framed', 'original')):
            def select():
                return qualified.selected_first_flight(profile, receive[profile]['elf_sha256'],
                                                       send['client_elf_sha256'], evidence)

            result = select()
            self.assertEqual(result['payload_bytes'], 48)
            self.assertEqual(result['client_paths'], 32)
            self.assertEqual(result['service_receiver']['tag_offset'], 32)
            self.assertEqual(result['service_elf_sha256'], receive[profile]['elf_sha256'])
            self.assertNotEqual(result['service_elf_sha256'], receive[other]['elf_sha256'])
            for record, replacements, diagnostic in (
                    (receive[profile], {'native_recv_report_sha256': receive[other]['native_recv_report_sha256']}, 'recvfrom classifier'),
                    (evidence[qualified.FIRST_FLIGHT_RECV]['images'][profile],
                     {'interrupted_errno': 11}, 'recvfrom classifier'),
                    (receive[profile], {'offer_report_sha256': receive[other]['offer_report_sha256']}, 'receiver image'),
                    (receive[profile], {'responder_owner_evidence_sha256': receive[other]['responder_owner_evidence_sha256']}, 'receiver image'),
                    (receive[profile]['receiver'], {'tag_offset': 0}, 'receiver image'),
                    (receive[profile], {'reader_cuts': {}}, 'receiver image'),
                    (send, {'previous_client_evidence_sha256': '0' * 64}, 'client image'),
                    (send, {'header': '30000000'}, 'client image'),
                    (send, {'native_cases': {}}, 'client image'),
                    (proof['input_sha256'], {'flight_history.rs': '0' * 64}, 'stream source'),
                    (evidence[qualified.QUERY_DRIVER]['game'], {'game_sha256': '0' * 64}, 'stream source')):
                with self.subTest(profile=profile, change=next(iter(replacements))), patch.dict(record, replacements):
                    with self.assertRaisesRegex(ValueError, diagnostic):
                        select()

    def test_second_flight_ingress_requires_the_same_response_and_client(self):
        keys = (qualified.SECOND_FLIGHT_INGRESS, qualified.FIRST_FLIGHT_VERDICT, qualified.FIRST_FLIGHT_RESPONDER,
                qualified.FIRST_FLIGHT_CLIENT, qualified.RESPONSE_FRAME, qualified.CLIENT_OPEN)
        evidence = {k: json.loads((gate.ROOT / k).read_bytes()) for k in keys}
        proof = evidence[qualified.SECOND_FLIGHT_INGRESS]
        client = evidence[qualified.FIRST_FLIGHT_CLIENT]['client_elf_sha256']
        paths = set(evidence[qualified.FIRST_FLIGHT_CLIENT]['native_cases'])
        for name, other in (('original', 'framed'), ('framed', 'original')):
            service = evidence[qualified.FIRST_FLIGHT_RESPONDER]['images'][name]['elf_sha256']
            verdict = qualified.selected_first_flight_verdict(name, service, evidence)
            row = proof['services'][name]

            def select():
                return qualified.selected_second_flight_ingress(name, service, client, evidence, verdict, paths)

            result = select()
            self.assertEqual(result['response_report_sha256'], verdict['service_proof_report_sha256'])
            self.assertEqual(result['proof_sha256'], qualified.RECEIPTS[qualified.SECOND_FLIGHT_INGRESS])
            for data, replacement, reason in (
                    (proof['services'], {name: proof['services'][other]}, 'different selected client, service'),
                    (proof, {'client_elf_sha256': service}, 'different selected client, service'),
                    (row, {'frame_machine_report_sha256': proof['services'][other]['frame_machine_report_sha256']}, 'writer report'),
                    (row, {'reply_bytes': 47}, 'writer report'),
                    (proof['qualification_sha256'], {Path(qualified.CLIENT_OPEN).name: '0'*64}, 'client qualification'),
                    (proof['reader_handoff'], {'tag_range': [0,16]}, 'keyed reader'),
                    (proof, {'syscall': 206}, 'syscall'),
                    (proof['errors'], {'short_completed_body': [3,2]}, 'framing errors'),
                    (proof['qemu'], {name+'/max/eof_body': {'received_bytes': 52, 'result': 'channel'}}, 'stream observation')):
                with self.subTest(name=name, change=next(iter(replacement))), patch.dict(data, replacement):
                    with self.assertRaisesRegex(ValueError, reason):
                        select()

    def test_numerical_receipt_hashes_cover_each_selected_endpoint_and_length(self):
        q = qualified
        evidence = {k: json.loads((gate.ROOT / k).read_bytes()) for k in (q.RESPONSE_DIGEST, q.NUMERICAL_SHA)}
        profiles = evidence[q.RESPONSE_DIGEST]['profiles']
        verdict = json.loads((gate.ROOT / q.SERVICE_RECEIPT).read_bytes())
        for name in ('original', 'framed'):
            def selected():
                return q.selected_receipt_hashes(name, verdict['images'][name], profiles['client']['elf_sha256'],
                                                 '0x38efa4', evidence)
            result = selected()
            self.assertEqual(result['ciphertext_lengths']['distinct'], 61441)
            self.assertEqual(result['client']['length_partitions'], 102)
            self.assertEqual(result['service']['elf_sha256'], verdict['images'][name]['elf_sha256'])
            for profile in (name, 'client'):
                row = profiles[profile]
                for field, bad in [('receipt_return', '0'), ('entry', '0'), ('length_partitions', row['length_partitions'][1:])]:
                    with self.subTest(name=name, profile=profile, field=field), patch.dict(row, {field: bad}):
                        with self.assertRaisesRegex(ValueError, 'receipt SHA-256'):
                            selected()

    def test_client_response_open_selects_call_arithmetic_and_all_length_cases(self):
        q = qualified
        evidence = {k: json.loads((gate.ROOT / k).read_bytes()) for k in
                    (q.CLIENT_RESPONSE_OPEN, q.CLIENT_OPEN, q.COMPLETE_OPEN, q.TRANSCRIPT_KERNEL, q.CLIENT_APPLICATION_VERDICT)}
        proof = evidence[q.CLIENT_RESPONSE_OPEN]
        client = evidence[q.CLIENT_OPEN]['selected_elf_sha256']
        layout = evidence[q.CLIENT_APPLICATION_VERDICT]['geometry']
        for name, other in (('original', 'framed'), ('framed', 'original')):
            service = evidence[q.COMPLETE_OPEN]['images'][name]['elf_sha256']

            def select():
                return q.selected_client_response_open(name, service, client, layout, evidence)

            outcome = select()
            self.assertEqual((outcome['open'], outcome['return']), ('0x5137d0', '0x3857a0'))
            self.assertEqual(outcome['symbolic_cases'], 87)
            self.assertEqual(outcome['wire_range'], [26, 61466])
            self.assertEqual(len(outcome['hol_statement_sha256']), 8)
            for row, change in (
                    (proof['service_elf_sha256'], {name: proof['service_elf_sha256'][other]}),
                    (proof, {'client_elf_sha256': service}),
                    (proof['call'], {'return': '0x3845f0'}), (proof['call'], {'receive_key_in_awaiting': 8}),
                    (proof['call'], {'nonce': 1}), (proof['call'], {'ad_bytes': 32}),
                    (proof['call'], {'payload_counter': 0}), (proof['call'], {'wire_range': [16, 61466]}),
                    (proof['symbols']['client_snow_cipher_set'], {'pc': '0'}),
                    (evidence[q.COMPLETE_OPEN]['common_results']['native_symbols']['chacha_apply'], {'sha256': '0'*64}),
                    (proof['input_sha256'], {q.CLIENT_APPLICATION_VERDICT: '0'*64}),
                    (proof['hol_statement_sha256'], {'CANDIDATE_POLY1305_FINAL': '0'*64}),
                    (proof, {'trace': {k: v for k, v in proof['trace'].items() if k != 'chacha/tail/63'}}),
                    (proof['trace']['public/tag_difference'], {'unsat_batches': {'Z3': 5}}),
                    (proof['executed']['max'], {'key': 0})):
                with self.subTest(profile=name, change=next(iter(change))), patch.dict(row, change):
                    with self.assertRaisesRegex(ValueError, 'client response open'):
                        select()

    def test_native_transport_handoff_requires_matching_images_directions_and_calls(self):
        q = qualified
        paths = (q.CLIENT_HANDOFF, q.SERVICE_HANDOFF, q.CLIENT_REQUEST_SEAL, q.CLIENT_SECOND, q.CLIENT_RESPONSE_OPEN,
                 q.APPLICATION, q.OWNED_LOADER, q.RESPONDER_OWNER, q.FRAMED_OWNER, q.COMPLETE_OPEN, q.RESPONSE_RECORD,
                 q.TRANSPORT, q.RESPONSE_FRAME, q.SERVICE_RECEIPT, q.RESPONSE_DIGEST, q.TRANSCRIPT_KERNEL, q.CLIENT_OPEN)
        evidence = {k: json.loads((gate.ROOT / k).read_bytes()) for k in paths}
        sender, service_side, sealing = (evidence[k] for k in (q.CLIENT_HANDOFF, q.SERVICE_HANDOFF, q.CLIENT_REQUEST_SEAL))
        client = evidence[q.CLIENT_SECOND]['client_elf']
        model = evidence[q.OWNED_LOADER]['model']
        for name, other in (('original', 'framed'), ('framed', 'original')):
            service = evidence[q.APPLICATION]['images'][name]['elf_sha256']
            other_service = evidence[q.APPLICATION]['images'][other]['elf_sha256']
            row = service_side['profiles'][name]

            def select():
                return q.selected_native_transport_handoff(name, service, client, model, evidence)

            result = select()
            self.assertEqual((result['model'], result['client_elf_sha256'], result['service_elf_sha256']), (model, client, service))
            self.assertEqual((result['client']['seal_call'], result['client']['request_seal_proof_sha256']),
                             ('0x3840b0', q.RECEIPTS[q.CLIENT_REQUEST_SEAL]))
            self.assertEqual(result['service']['receive_key'], 'T1')
            for record, change, error in (
                    (sender, {'client_elf_sha256': service}, 'client or service images'),
                    (sender['reference_service_elf_sha256'], {name: other_service}, 'client or service images'),
                    (row, {'elf_sha256': other_service}, 'client or service images'),
                    (sealing, {'client_elf_sha256': other_service}, 'client or service images'),
                    (evidence[q.OWNED_LOADER], {'model': dict(model, sha256='0'*64)}, 'application model'),
                    (sender['layout'], {'request_key': 'initiator Split T2'}, 'Split directions'),
                    (service_side['abi'], {'send_key': 'T1'}, 'Split directions'),
                    (sealing['hol_statement_sha256'], {'CANDIDATE_POLY1305_KEY': '0'*64}, 'arithmetic statements'),
                    (sealing['symbols']['client_writer_seal'], {'pc': '0x5137d0'}, 'linked arithmetic'),
                    (sealing['executed']['cortex-a53'], {'cases': 210}, 'RFC 8439 vectors'),
                    (sealing['snow_queries'], {'length_block.rfc': 'sat'}, 'native execution'),
                    (sealing['interface'], {'call_instruction': '0x38579c'}, 'client caller'),
                    (sealing['interface'], {'nonce': 1}, 'Split directions'),
                    (sealing['interface'], {'payload_counter': 0}, 'Split directions'),
                    (sealing['parents_sha256'], {q.TRANSCRIPT_KERNEL: '0'*64}, 'numerical proof predecessors'),
                    (sender['layout'], {'receive_key_in_awaiting': 0}, 'Split directions'),
                    (sender['layout'], {'seal_call': '0x3840b4'}, 'client caller'),
                    (sealing['interface'], {'return_to': '0x3857a0'}, 'client caller'),
                    (service_side['abi'], {'response_seal_call': '0xb08044'}, 'service caller'),
                    (service_side['abi'], {'public_request_open': '0xb42330'}, 'service caller'),
                    (service_side['abi'], {'received_request_wire_bytes': [25, 61465]}, 'record lengths'),
                    (sender['predecessor_sha256'], {Path(q.CLIENT_SECOND).name: '0'*64}, 'predecessor proofs'),
                    (row, {'origin_sha256': service_side['profiles'][other]['origin_sha256']}, 'predecessor proofs'),
                    (row, {'seal_report_sha256': service_side['profiles'][other]['seal_report_sha256']}, 'service open'),
                    (row['cuts']['completed/match'], {'end': '0xb05d38'}, 'service continuation')):
                with self.subTest(profile=name, change=next(iter(change))), patch.dict(record, change):
                    with self.assertRaisesRegex(ValueError, error):
                        select()

    def test_paired_native_sessions_match_both_artifacts_and_private_results(self):
        q = qualified
        paths = (q.PAIRED_PEERS, q.PAIRED_MODEL, q.APPLICATION, q.CLIENT_HANDOFF, q.QWEN)
        evidence = {k: json.loads((gate.ROOT / k).read_bytes()) for k in paths}
        peers, inference = evidence[q.PAIRED_PEERS], evidence[q.PAIRED_MODEL]
        client = evidence[q.CLIENT_HANDOFF]['client_elf_sha256']
        model = evidence[q.QWEN]
        cases = peers['schedules']['cortex-a53']
        results = inference['schedules']['max']['model-answer']['peers']
        for name, other in (('original', 'framed'), ('framed', 'original')):
            service = evidence[q.APPLICATION]['images'][name]['elf_sha256']

            def select():
                return q.selected_paired_sessions(name, service, client, model, evidence)

            selected = select()
            self.assertEqual(selected['selected_model_run'], results[name])
            for record, change in (
                    (inference['service_sha256'], {other: service}),
                    (inference, {'client_sha256': service}),
                    (model['packed_weights'], {'sha256': '0'*64}),
                    (evidence[q.CLIENT_HANDOFF]['layout'], {'cli_ID_hex': '01'*8}),
                    (peers, {'schedules': {'max': cases}}),
                    (inference['tools_sha256'], {'qemu': '0'*64}),
                    (cases['cross-response']['peers'][name], {'client_authentication_error': False}),
                    (cases['cross-receipt']['peers'][other], {'service_verdict': 'ff'}),
                    (results[other], {'private_response_hex': '00'}),
                    (model, {'completed_response': '5'})):
                with self.subTest(profile=name, change=change), patch.dict(record, change):
                    with self.assertRaisesRegex(ValueError, 'paired sessions'):
                        select()

    def test_application_receipt_binds_both_endpoints_and_their_verdicts(self):
        q = qualified
        paths = (q.SERVICE_RECEIPT, q.CLIENT_APPLICATION_VERDICT, q.CLIENT_APPLICATION_SOURCE, q.CLIENT_RECEIPT,
                 q.SECOND_FLIGHT_INGRESS, q.RESPONSE_FRAME, q.NUMERICAL_SHA, q.RESPONSE_DIGEST,
                 q.CLIENT_RESPONSE_OPEN, q.CLIENT_OPEN, q.COMPLETE_OPEN, q.TRANSCRIPT_KERNEL)
        evidence = {k: json.loads((gate.ROOT / k).read_bytes()) for k in paths}
        services, native, adapter = (evidence[k] for k in paths[:3])
        rows = services['images']
        client = native['client_elf_sha256']
        for name, other in (('original', 'framed'), ('framed', 'original')):
            row = rows[name]
            service = row['elf_sha256']

            def select():
                return q.selected_application_receipt(name, service, client, evidence)

            selected = select()
            self.assertEqual(selected['native_client_response_open']['service_elf_sha256'], service)
            self.assertEqual(selected['native_client_response_open']['client_elf_sha256'], client)
            self.assertEqual(selected['native_client_response_open']['proof_sha256'], q.RECEIPTS[q.CLIENT_RESPONSE_OPEN])
            self.assertEqual(selected['client_verdict_sha256'], q.RECEIPTS[q.CLIENT_APPLICATION_VERDICT])
            self.assertEqual(selected['protected_source_sha256'], q.RECEIPTS[q.CLIENT_APPLICATION_SOURCE])
            self.assertEqual(selected['service_verdict_sha256'], q.RECEIPTS[q.SERVICE_RECEIPT])
            self.assertEqual(selected['production_parser_sha256'], adapter['parser_sha256'])
            self.assertEqual(selected['service_report_sha256'], hashlib.sha256(gate.canonical(row)).hexdigest())
            self.assertEqual(selected['aligned_provider_statement_sha256'], row['aligned_hash_statement_sha256'])
            self.assertEqual(selected['service_linked_hash_sha256'], row['linked_hash_sha256'])
            self.assertNotEqual(selected['frame_machine_report_sha256'], rows[other]['frame_machine_report_sha256'])
            for data, change, diagnostic in (
                    (rows, {name: rows[other]}, 'different client, service or response frame'),
                    (native, {'client_elf_sha256': service}, 'different client'),
                    (native['services'], {name: native['services'][other]}, 'different client'),
                    (row, {'frame_machine_report_sha256': rows[other]['frame_machine_report_sha256']}, 'response frame'),
                    (native, {'incoming_application_proof_sha256': '0'*64}, 'predecessor'),
                    (native, {'source_adapter_sha256': '0'*64}, 'protected decision'),
                    (adapter, {'parser_sha256': '0'*64}, 'private validator'),
                    (adapter['staged_sources'], {'proof/noise-packets/application_lane.rs': '0'*64}, 'protected decision'),
                    (native['geometry'], {'public_open': '0x3845e0'}, 'open, hash or attempt'),
                    (native['native_decisions']['status'], {'public_calls': []}, 'different public attempt'),
                    (native['native_decisions']['id7'], {'public_calls': ['sha256(ciphertext)']}, 'different public attempt'),
                    (native['receipt_write_steps']['body/checked/eintr/cold'], {'unsat_batches': {'Z3': 1}}, 'different public attempt'),
                    (native['qemu'][name+'/wrong_id_7'], {'attempted': True}, 'socket observation'),
                    (native['qemu'][name+'/receipt_io_error'], {'private_status': 0}, 'private result'),
                    (row, {'aligned_hash_statement_sha256': '0'*64}, 'digest provider'),
                    (row, {'linked_hash_sha256': '0'*64}, 'digest provider'),
                    (row['cases']['short'], {'events': row['cases']['match']['events']}, 'length or digest decision'),
                    (row['native_replay'], {'elf_sha256': rows[other]['elf_sha256']}, 'service native replay'),
                    (row['native_replay']['profiles']['max'], {'mismatching_receipt_byte_positions': 31}, 'service native replay')):
                with self.subTest(profile=name, change=change), patch.dict(data, change):
                    with self.assertRaisesRegex(ValueError, diagnostic):
                        select()

    def test_first_flight_tag_binds_each_reader_and_response(self):
        keys = qualified.FIRST_FLIGHT_RESPONDER, qualified.FIRST_FLIGHT_VERDICT, qualified.RESPONSE_FRAME
        evidence = {k: json.loads((gate.ROOT / k).read_bytes()) for k in keys}
        inputs, verdicts, frames = (evidence[k]['images'] for k in keys)
        shared = evidence[qualified.RESPONSE_FRAME]['common_machine_replay']
        for name, other in (('original', 'framed'), ('framed', 'original')):
            row = verdicts[name]
            service = inputs[name]['elf_sha256']

            def select():
                return qualified.selected_first_flight_verdict(name, service, evidence)

            outcome = select()
            self.assertEqual(outcome['proof_sha256'], qualified.RECEIPTS[qualified.FIRST_FLIGHT_VERDICT])
            self.assertEqual(outcome['received_frame_report_sha256'], row['input_report_sha256'])
            self.assertEqual(outcome['response_frame_report_sha256'], frames[name]['machine_report_sha256'])
            for data, replacement, diagnostic in (
                    (verdicts, {name: verdicts[other]}, 'different service'),
                    (row, {'input_report_sha256': verdicts[other]['input_report_sha256']}, 'received frame'),
                    (row, {'source_kernel_elf_sha256': inputs['framed']['elf_sha256']}, 'reference service'),
                    (row, {'cold_receipt_sha256': '0' * 64}, 'native transcript'),
                    (row['statements_sha256'], {'CANDIDATE_SNOW_DECRYPT_ABI_MATCH': '0' * 64}, 'statements'),
                    (row['bound']['constants'], {'zero_key': '0' * 64}, 'native inputs'),
                    (row['qemu'], {'changed_tag': 0}, 'observations'),
                    (row['reader']['mismatch'], {'option': 1}, 'reader result'),
                    (row['reader']['match'], {'retired_bytes': 0}, 'retirement'),
                    (row['worker']['tag_mismatch_empty'], {'calls': ['generate']}, 'response eligibility'),
                    (row['worker']['send_owned'], {'wire_bytes': 47}, 'response eligibility'),
                    (frames[name], {'machine_report_sha256': frames[other]['machine_report_sha256']}, 'selected image report'),
                    (shared['symbols']['frame'], {'pc': '0xb06558'}, 'generic frame proof'),
                    (shared['proof_results'], {'header_short.cursor': 'sat'}, 'generic frame proof')):
                with self.subTest(profile=name, change=next(iter(replacement))), patch.dict(data, replacement):
                    with self.assertRaisesRegex(ValueError, diagnostic):
                        select()







    def test_retired_translations_require_per_cpu_coverage_after_the_kernel_cut(self):
        key = qualified.RETIRED_FRAME_TRANSLATIONS
        item = json.loads((gate.ROOT / key).read_bytes())
        for name in ('original', 'framed'):
            teardown = qualified.selected_profile(name)['ordinary_worker_teardown']
            switch = teardown['conditional_guest_worker_context_switch']
            checked = qualified.selected_retired_frame_translations(switch, {key: item})
            self.assertEqual(checked, teardown['conditional_retired_frame_translations'])
            self.assertEqual(checked['service_sha256'], teardown['service_sha256'])
            for row, field, changed in (
                    (switch, 'previous_proof_sha256', '00'*32), (item, 'kernel_sha256', 'ff'*32),
                    (item['scope'], 'requires_no_stale_global_or_other_asid_alias', False),
                    (item['scope'], 'requires_no_stale_refill_after_barriers', False),
                    (item['scope'], 'per_cpu_local_invalidation_credit', False),
                    (item['scope'], 'deployment_safe_reassignment', True)):
                with self.subTest(profile=name, field=field), patch.dict(row, {field: changed}):
                    with self.assertRaisesRegex(ValueError, 'retired frame translation proof'):
                        qualified.selected_retired_frame_translations(switch, {key: item})


    def test_guest_vsock_dequeue_only_covers_the_guest_receive_queue(self):
        q=qualified
        ev={p:json.loads((gate.ROOT/p).read_bytes()) for p in (q.GUEST_VSOCK_DEQUEUE,q.GUEST_WORKER_EXIT_MM)}
        item=ev[q.GUEST_VSOCK_DEQUEUE]
        for name,service in item['profiles'].items():
            select=lambda:q.selected_guest_vsock_dequeue(name,service,ev)
            self.assertEqual(select()['native_head_cases'],6)
            self.assertEqual(select()['native_tail_cases'],3)
            self.assertFalse(select()['client_tcp_kernel_covered'])
            self.assertIsNone(select()['production_segmentation_law'])
            for d,k,x in ((item,'kernel_sha256','x'),(item['profiles'],name,'x'),
                          (item['parents_sha256'],q.GUEST_WORKER_EXIT_MM,'x'),(item['transport'],'guest_read_flags',2),
                          (item['linkage'],'transport_table','0'),(item['native'],'dequeue',[]),
                          (item['scope'],'assumes_successful_copy_to_iter',False),
                          (item['scope'],'sender_commit_equals_receiver_backlog',True),
                          (item['scope'],'client_tcp_kernel_covered',True),(item['scope'],'empty_backlog_forces_eof',True),
                          (item['scope'],'production_segmentation_law',1)):
                with self.subTest(profile=name,key=k),patch.dict(d,{k:x}):
                    with self.assertRaisesRegex(ValueError,'vsock'):
                        select()









    def test_completed_cpu_epoch_invalidation_uses_same_kernel_worker_and_measured_cuts(self):
        from exercise_reference_releases import proof_fields
        q = qualified
        paths = (q.COMPLETED_CPU_EPOCH_INVALIDATION, q.GUEST_WORKER_CONTEXT_SWITCH, q.RETIRED_FRAME_TRANSLATIONS,
                 q.STOPPED_ENCLAVE_EPOCH_CUSTODY, q.EIF_BOOTSTRAP_IDENTITY)
        evidence = {p:json.loads((gate.ROOT / p).read_bytes()) for p in paths}
        item = evidence[paths[0]]
        for name, service in item['service_sha256'].items():
            def select():
                return q.selected_completed_cpu_epoch_invalidation(name, service, evidence)
            selected = select()
            live = q.selected_profile(name)['ordinary_worker_teardown']
            self.assertEqual(live['conditional_completed_cpu_epoch_invalidation'], selected)
            signed = {'sha256': service}
            measurements = {'bootstrap_components': {'kernel': {'sha256': selected['kernel_sha256']}},
                            'customer_ramdisk_files': {'rootfs/service': signed}}
            measured = q.matched_worker_exit(live, measurements, signed)['conditional_completed_cpu_epoch_invalidation']
            self.assertEqual(measured['cpu_completion_proof_sha256'], selected['proof_sha256'])
            self.assertEqual(dict(proof_fields(measured)), {})
            with self.assertRaisesRegex(ValueError,'completed CPU invalidation'):
                q.selected_completed_cpu_epoch_invalidation(name,'00' * 32,evidence)
            for member, key, wrong in [(item['scope'],'must_retire_final_isb',False),
                                       (item['scope'],'all_eligible_cpus_required',False),
                                       (item['scope'],'remote_tlbi_instruction',True),
                                       (item['scope'],'full_platform_disposition',True),
                                       (item['native'],'armed_tail',[0x1c2f8]), (item,'kernel_sha256','00'*32),
                                       (item['parents_sha256'],q.STOPPED_ENCLAVE_EPOCH_CUSTODY,'00'*32)]:
                with self.subTest(profile=name,key=key),patch.dict(member,{key:wrong}):
                    with self.assertRaisesRegex(ValueError,'completed CPU invalidation'):
                        select()
            with patch.dict(live['conditional_completed_cpu_epoch_invalidation'], kernel_sha256='00'*32):
                with self.assertRaisesRegex(ValueError, 'completed CPU invalidation'):
                    q.matched_worker_exit(live, measurements, signed)

    def test_stopped_enclave_epoch_custody_preserves_both_parent_identities_and_platform_gaps(self):
        q = qualified
        paths = (q.STOPPED_ENCLAVE_EPOCH_CUSTODY, q.LIFECYCLE, q.BOOTSTRAP_PID1, q.EIF_BOOTSTRAP_IDENTITY,
                 q.INTERLEAVED_EPOCH_CUSTODY, q.RETIRED_BYTE_CUSTODY)
        evidence = {p: json.loads((gate.ROOT / p).read_bytes()) for p in paths}
        item = evidence[paths[0]]
        for name, service in item['service_sha256'].items():
            def select():
                return q.selected_stopped_enclave_epoch_custody(name, service, evidence)
            selected = select()
            teardown = q.selected_profile(name)['ordinary_worker_teardown']
            self.assertEqual(selected, teardown['conditional_stopped_enclave_epoch_custody'])
            self.assertEqual(selected['strict_theorems'], 11)
            with self.assertRaisesRegex(ValueError, 'stopped enclave custody'):
                q.selected_stopped_enclave_epoch_custody(name, '00' * 32, evidence)
            for obj, field, wrong in [
                    (item, 'init_sha256', '00' * 32), (item['native'], 'pid1_wait', item['native']['controller']),
                    (item['parents_sha256'], q.BOOTSTRAP_PID1, '00' * 32),
                    (item['scope'], 'source_and_destination_pins', False),
                    (item['scope'], 'platform_freeze_separate_from_stop', False),
                    (item['scope'], 'eventual_disposition_required', True),
                    (item['scope'], 'deployment_population_verified', True)]:
                with self.subTest(profile=name, field=field), patch.dict(obj, {field: wrong}):
                    with self.assertRaisesRegex(ValueError, 'stopped enclave custody'):
                        select()

    def test_stopped_retired_byte_custody_on_selected_workers(self):
        q=qualified
        paths=(q.RETIRED_BYTE_CUSTODY,q.RETIRED_INTERVAL_COVERAGE,q.INTERLEAVED_EPOCH_CUSTODY)
        evidence={path:json.loads((gate.ROOT/path).read_bytes()) for path in paths}
        for name,row in evidence[paths[0]]['profiles'].items():
            service=row['service_sha256']
            selected=q.selected_retired_byte_custody(name,service,evidence)
            self.assertEqual(selected,q.selected_profile(name)['ordinary_worker_teardown']['conditional_retired_byte_custody'])
            self.assertTrue(selected['zero_at_authorized_grant_derived_from_earlier_clear'])
            self.assertFalse(selected['native_successor_publication'])
            with self.assertRaisesRegex(ValueError,'retired byte custody'):
                q.selected_retired_byte_custody(name,'00'*32,evidence)
            for k in ('physical_erasure','unknown_event_revokes_all_reports'):
                scope=evidence[paths[0]]['scope']
                with patch.dict(scope,{k:not scope[k]}),self.assertRaisesRegex(ValueError,'retired byte custody'):
                    q.selected_retired_byte_custody(name,service,evidence)

    def test_retired_interval_byte_coverage_on_selected_workers(self):
        q = qualified
        paths = (q.RETIRED_INTERVAL_COVERAGE, q.RETIRED_EPOCH_HANDOFF,
                 q.GUEST_WORKER_REUSED_FRAME_CLEAR, q.INTERLEAVED_EPOCH_CUSTODY)
        evidence = {p: json.loads((gate.ROOT/p).read_bytes()) for p in paths}
        for name,row in evidence[paths[0]]['profiles'].items():
            service = row['service_sha256']
            selected = q.selected_retired_interval_coverage(name,service,evidence)
            self.assertEqual(q.selected_profile(name)['ordinary_worker_teardown']['conditional_retired_interval_coverage'], selected)
            self.assertEqual(selected['alignments_coverable_before_last_page_clear'],255)
            self.assertFalse(selected['native_successor_publication'])
            self.assertTrue(selected['requires_authenticated_incarnations_and_current_exclusive_ownership'])
            with self.assertRaisesRegex(ValueError,'retired interval coverage'):
                q.selected_retired_interval_coverage(name,'00'*32,evidence)
            with patch.dict(evidence[paths[0]]['scope'],{'safe_reassignment_of_whole_frames':True}):
                with self.assertRaisesRegex(ValueError,'retired interval coverage'):
                    q.selected_retired_interval_coverage(name,service,evidence)

    def test_reclaimed_worker_frame_reaches_clear_return_without_publication(self):
        from exercise_reference_releases import proof_fields
        q = qualified
        leaf = q.GUEST_WORKER_REUSED_FRAME_CLEAR
        parents = (q.GUEST_WORKER_PAGE_RELEASE, q.GUEST_WORKER_ANONYMOUS_PTE, q.CANCELLED_WORKER_RETURN_WORD)
        evidence = {k: json.loads((gate.ROOT / k).read_bytes()) for k in (*parents, leaf)}
        item = evidence[leaf]
        for name, row in item['profiles'].items():
            service = row['service_sha256']
            def select():
                return q.selected_reused_frame_clear(name, service, evidence)
            chosen = select()
            selected = q.selected_profile(name)
            teardown = selected['ordinary_worker_teardown']
            self.assertEqual(teardown['conditional_reused_frame_clear'], chosen)
            self.assertEqual(dict(proof_fields(chosen)), {'/proof_sha256': q.RECEIPTS[leaf]})
            self.assertEqual(chosen['stopped_prefixes'], 526336)
            self.assertEqual(chosen['word_zero_before_full_clear'], 260352)
            self.assertTrue(chosen['return_before_pte_publication'])
            self.assertFalse(chosen['physical_erasure'])
            signed = {'sha256': service}
            measurements = {'bootstrap_components': selected['eif_bootstrap_profile']['components'],
                            'customer_ramdisk_files': {'rootfs/service': signed}}
            previous = {k: v for k, v in teardown.items() if k != 'conditional_reused_frame_clear'}
            self.assertEqual(q.matched_worker_exit(teardown, measurements, signed),
                             q.matched_worker_exit(previous, measurements, signed))
            for obj, key, value in [
                    (row, 'service_sha256', 'wrong'), (item, 'kernel_sha256', 'wrong'),
                    (row, 'public_word_hex_at_qualified_cancel_exit', '00' * 8),
                    (item['parents_sha256'], q.GUEST_WORKER_PAGE_RELEASE, 'wrong'),
                    (item['per_block'][0], 'arbitrary_eight_bytes_fully_covered_min_max', [3, 1023]),
                    (item['per_block'][0], 'word_zero_before_full_clear', 0),
                    (item['native_traces'][0], 'same_frame_returned', False),
                    (item['scope'], 'publication_in_this_trace', True), (item['scope'], 'physical_erasure', 0),
                    (item['scope'], 'requires_no_intervening_data_writes_for_known_word_before_clear', False)]:
                with self.subTest(name=name, key=key), patch.dict(obj, {key: value}):
                    with self.assertRaisesRegex(ValueError, 'worker frame clear'):
                        select()

    def test_public_return_word_pins_native_value_and_stopped_custody_on_both_services(self):
        from exercise_reference_releases import proof_fields
        q = qualified
        leaf = q.CANCELLED_WORKER_RETURN_WORD
        parents = (q.RETIRED_DECODER_BOUNDARY, q.RETIRED_DECODER_RESPONSE_WRITE, q.WORKER_LIFETIME_CONTINUATION,
                   q.CANCELLED_WORKER_LIFETIME, q.INTERLEAVED_EPOCH_CUSTODY)
        evidence = {k: json.loads((gate.ROOT / k).read_bytes()) for k in (*parents, leaf)}
        item = evidence[leaf]
        for name, row in item['profiles'].items():
            service = row['service_sha256']
            def select():
                return q.selected_public_return_word(name, service, evidence)
            selected = q.selected_profile(name)
            teardown = selected['ordinary_worker_teardown']
            chosen = select()
            self.assertEqual(teardown['conditional_public_return_word_at_cancel_exit'], chosen)
            self.assertEqual(dict(proof_fields(chosen)), {'/proof_sha256': q.RECEIPTS[leaf]})
            self.assertEqual(chosen['by_allocator_page_bytes']['4096']['match']['known_zero_bytes_lower_bound'], 93)
            self.assertFalse(chosen['by_allocator_page_bytes']['65536']['frame_error']['complete_word_preserved'])
            self.assertFalse(chosen['retained_secret_established'])
            signed = {'sha256': service}
            measured = {'bootstrap_components': selected['eif_bootstrap_profile']['components'],
                        'customer_ramdisk_files': {'rootfs/service': signed}}
            historical = {k: v for k, v in teardown.items() if k != 'conditional_public_return_word_at_cancel_exit'}
            self.assertEqual(q.matched_worker_exit(teardown, measured, signed),
                             q.matched_worker_exit(historical, measured, signed))
            for subject, field, changed in [
                    (row, 'service_sha256', '0' * 64), (row, 'little_endian_hex', '00' * 8),
                    (row, 'word_relative_to_close_sp', [-3143, -3135]),
                    (row['by_allocator_page_bytes']['65536']['frame_error'], 'complete_word_preserved', True),
                    (row['by_allocator_page_bytes']['4096']['match'], 'known_nonzero_bytes', 0),
                    (item['parents_sha256'], q.INTERLEAVED_EPOCH_CUSTODY, 'wrong'),
                    (item['scope'], 'value_class', 'private application bytes'),
                    (item['scope'], 'retained_secret_established', True),
                    (item['scope'], 'physical_erasure', True), (item['scope'], 'live_worker_observed', 0)]:
                with self.subTest(name=name, field=field), patch.dict(subject, {field: changed}):
                    with self.assertRaisesRegex(ValueError, 'public return word'):
                        select()

    def test_interleaved_epoch_custody_has_distinct_generations_and_complete_pins(self):
        from exercise_reference_releases import proof_fields
        q = qualified
        keys = (q.INTERLEAVED_EPOCH_CUSTODY, q.RETIRED_EPOCH_HANDOFF, q.RETIRED_FRAME_TRANSLATIONS)
        evidence = {k:json.loads((gate.ROOT/k).read_bytes()) for k in keys}
        item = evidence[keys[0]]
        for name,row in item['profiles'].items():
            service=row['service_sha256']
            def select():
                return q.selected_interleaved_epoch_custody(name,service,evidence)
            chosen = select()
            for obj, field, changed in [
                    (item['parents_sha256'],keys[1],'wrong'),(item['parent_modules_sha256'],'proof/retired-epoch-handoff/ledger.rs','wrong'),
                    (row,'service_sha256','wrong'),(item,'kernel_sha256','wrong'),
                    (item['scope'],'complete_active_workers_and_frames_required',False),
                    (item['scope'],'joint_disposal_of_concurrently_shared_frame',True),
                    (item['scope'],'generation_is_common_allocation_position',False),
                    (item['vectors'][name],'old_native_grant_stale_on_later_tape',0)]:
                with self.subTest(name=name,field=field),patch.dict(obj,{field:changed}):
                    with self.assertRaisesRegex(ValueError,'interleaved custody'):
                        select()
            live=q.selected_profile(name)['ordinary_worker_teardown']
            self.assertEqual(live['conditional_interleaved_epoch_custody'],chosen)
            old=live['conditional_retired_epoch_handoff']
            signed={'sha256':service}
            measured={'bootstrap_components':{'kernel':{'sha256':chosen['kernel_sha256']}},
                      'customer_ramdisk_files':{'rootfs/service':signed}}
            def join():
                return q.matched_worker_exit(live,measured,signed)
            joined=join()
            self.assertEqual(joined['conditional_epoch_handoff'],{
                'epoch_handoff_proof_sha256':old['proof_sha256'],**{k:v for k,v in old.items() if k!='proof_sha256'}})
            result=joined['conditional_interleaved_epoch_custody']
            self.assertEqual(result['interleaved_custody_proof_sha256'],q.RECEIPTS[keys[0]])
            self.assertEqual(dict(proof_fields(result)),{})
            self.assertTrue(result['requires_other_private_material_disposition'])
            self.assertFalse(result['deployed_worker_history_observed'])
            selected=live['conditional_interleaved_epoch_custody']
            for k,value in [('proof_sha256','wrong'),('single_epoch_proof_sha256','wrong'),('translation_proof_sha256','wrong'),
                            ('kernel_sha256','wrong'),('service_sha256','wrong'),('physical_erasure',True)]:
                with self.subTest(name=name,k=k),patch.dict(selected,{k:value}):
                    with self.assertRaisesRegex(ValueError,'interleaved custody differs from measured'):
                        join()

    def test_retired_epoch_handoff_requires_all_frames_before_stop(self):
        from exercise_reference_releases import proof_fields
        q = qualified
        keys=(q.RETIRED_EPOCH_HANDOFF,q.CANCELLED_WORKER_LIFETIME,q.GUEST_WORKER_EXIT_MM,q.GUEST_WORKER_PRESENT_PTE,
              q.GUEST_WORKER_PAGE_RELEASE,q.GUEST_WORKER_ANONYMOUS_PTE,q.RETIRED_FRAME_TRANSLATIONS)
        ev={k:json.loads((gate.ROOT/k).read_bytes()) for k in keys}
        item=ev[keys[0]]
        for name,row in item['profiles'].items():
            service=row['service_sha256']
            def select():
                return q.selected_retired_epoch_handoff(name,service,ev)
            good=select()
            for obj,k,value in [
                    (item['parents_sha256'],q.GUEST_WORKER_PAGE_RELEASE,'wrong'),
                    (row,'service_sha256','wrong'),(item,'translation_module_sha256','wrong'),
                    (item['scope'],'number_of_va_pages',[2]),(item['scope'],'deployment_safe_reassignment',True),
                    (item['scope'],'requires_separate_other_vmid_privileged_and_dma_custody',False),
                    (item['vectors'][name],'three_page_alignments',0)]:
                with self.subTest(name=name,k=k),patch.dict(obj,{k:value}):
                    with self.assertRaisesRegex(ValueError,'epoch handoff'):
                        select()
            live=q.selected_profile(name)['ordinary_worker_teardown']
            selected=live['conditional_retired_epoch_handoff']
            self.assertEqual(selected,good)
            signed={'sha256':service}
            measured={'bootstrap_components':{'kernel':{'sha256':good['kernel_sha256']}},
                      'customer_ramdisk_files':{'rootfs/service':signed}}
            def join():
                return q.matched_worker_exit(live,measured,signed)
            result=join()['conditional_epoch_handoff']
            self.assertEqual(result['epoch_handoff_proof_sha256'],q.RECEIPTS[keys[0]])
            self.assertEqual(dict(proof_fields(result)),{})
            self.assertTrue(result['requires_separate_other_epoch_material_disposition'])
            self.assertFalse(result['deployment_safe_reassignment'])
            for k,value in [('proof_sha256','wrong'),('allocator_proof_sha256','wrong'),('kernel_sha256','wrong'),
                            ('service_sha256','wrong'),('alias_proof_sha256','wrong'),('physical_erasure',True)]:
                with self.subTest(name=name,k=k),patch.dict(selected,{k:value}):
                    with self.assertRaisesRegex(ValueError,'epoch handoff differs from the measured'):
                        join()

    def test_guest_worker_page_release_preserves_same_frame_and_stopping_premises(self):
        from exercise_reference_releases import proof_fields
        q = qualified
        key = q.GUEST_WORKER_PAGE_RELEASE
        ev = {k: json.loads((gate.ROOT/k).read_bytes()) for k in (key,q.GUEST_WORKER_PRESENT_PTE,q.GUEST_WORKER_ANONYMOUS_PTE)}
        item = ev[key]
        for profile, row in item['profiles'].items():
            service = row['service_sha256']
            def select():
                return q.selected_guest_worker_page_release(profile,service,ev)
            original = select()
            self.assertTrue(original['next_anonymous_clear_receives_same_pfn'])
            self.assertFalse(original['observed_reallocation'])
            for obj, field, changed, expected in [
                    (row,'service_sha256','wrong','selected kernel'),
                    (item,'kernel_sha256','wrong','selected kernel'),
                    (item['parents_sha256'],q.GUEST_WORKER_ANONYMOUS_PTE,'wrong','selected kernel'),
                    (item['native'][0],'percpu_inserted',True,'allocator or clear'),
                    (item['native'][-1],'same_frame_returned',False,'allocator or clear'),
                    (item['scope'],'requires_progress_past_each_cut',False,'isolation scope'),
                    (item['scope'],'gather_count_at_checked_release',2,'isolation scope'),
                    (item['scope'],'requires_same_cpu_zone_migration_class_and_intact_hot_head',False,'isolation scope'),
                    (item['scope'],'safe_reuse_proved',True,'isolation scope')]:
                with self.subTest(profile=profile,field=field), patch.dict(obj,{field:changed}):
                    with self.assertRaisesRegex(ValueError,expected):
                        select()
            live = q.selected_profile(profile)['ordinary_worker_teardown']
            selected = live['conditional_guest_worker_page_release']
            self.assertEqual(selected,original)
            signed = {'sha256':service}
            measurements = {'bootstrap_components':{'kernel':{'sha256':original['kernel_sha256']}},
                            'customer_ramdisk_files':{'rootfs/service':signed}}
            def join():
                return q.matched_worker_exit(live,measurements,signed)
            report = join()['conditional_page_release_and_reallocation']
            self.assertEqual(report['page_release_proof_sha256'], q.RECEIPTS[key])
            self.assertEqual(dict(proof_fields(report)), {})
            self.assertTrue(report['held_reference_blocks_allocator_release'])
            self.assertTrue(report['requires_outer_allocators_reach_checked_cuts'])
            for field in ('observed_reallocation','guaranteed_eventual_reuse','physical_erasure','safe_reuse_proved'):
                self.assertIs(report[field],False)
            for field in ('proof_sha256','service_sha256','kernel_sha256','previous_pte_proof_sha256','next_fault_proof_sha256'):
                with self.subTest(profile=profile,field=field), patch.dict(selected,{field:'wrong'}):
                    with self.assertRaisesRegex(ValueError,'page release differs from the measured'):
                        join()

    def test_anonymous_pte_reference_and_measured_fault_are_conditional(self):
        q = qualified
        key = q.GUEST_WORKER_ANONYMOUS_PTE
        deps = (key,q.GUEST_WORKER_PRESENT_PTE,q.GUEST_WORKER_CONTEXT_SWITCH,q.RETIRED_FRAME_TRANSLATIONS)
        evidence = {k: json.loads((gate.ROOT / k).read_bytes()) for k in deps}
        item = evidence[key]
        for name, row in item['profiles'].items():
            selected_service = row['service_sha256']
            def select():
                return q.selected_guest_worker_anonymous_pte(name, selected_service, evidence)
            result = select()
            self.assertTrue(result['published_pte_non_global'])
            for obj, field, changed, reason in [
                (row,'service_sha256','wrong','selected guest'),
                (item,'kernel_sha256','wrong','selected guest'),
                (item['parents_sha256'],q.RETIRED_FRAME_TRANSLATIONS,'wrong','selected guest'),
                (item['native']['clear_iterations'][9],'block_bytes',4096,'page coverage'),
                (item['native']['faults'][0],'store','wrong','page coverage'),
                (item['native']['faults'][2],'pte_writes',1,'page coverage'),
                (item['scope'],'requires_architectural_zva_effect',False,'isolation scope'),
                (item['scope'],'same_frame_reallocated_observed',True,'isolation scope'),
                (item['scope'],'dma_exclusion',True,'isolation scope')]:
                with self.subTest(profile=name, field=field), patch.dict(obj,{field: changed}):
                    with self.assertRaisesRegex(ValueError, reason):
                        select()
            profile = q.selected_profile(name)
            teardown = profile['ordinary_worker_teardown']
            actual = teardown['conditional_guest_worker_anonymous_pte']
            self.assertEqual(result, actual)
            kernel = {'sha256': result['kernel_sha256']}
            service = {'sha256': selected_service}
            measurements = {'bootstrap_components': {'kernel': kernel},'customer_ramdisk_files': {'rootfs/service': service}}
            def matched():
                return q.matched_worker_exit(teardown, measurements, service)
            report = matched()['conditional_private_anonymous_fault']
            self.assertEqual(report['anonymous_pte_proof_sha256'],q.RECEIPTS[key])
            self.assertEqual(report['dc_zva_coverage_bytes'],4096)
            for field in ('requires_architectural_zva_effect','requires_same_translation_source',
                          'requires_no_intervening_writes','requires_ordinary_private_anonymous_write_fault'):
                self.assertIs(report[field],True)
            for field in ('worker_fault_observed','same_frame_reallocated_observed','cow_copy_route_proved',
                          'all_aliases_revoked','remote_tlb_invalidation_proved','dma_exclusion','physical_erasure','safe_reuse_proved'):
                self.assertIs(report[field],False)
            for field in ('proof_sha256','service_sha256','kernel_sha256','previous_page_proof_sha256',
                          'previous_switch_proof_sha256','translations_proof_sha256'):
                with self.subTest(profile=name, field=field), patch.dict(actual, {field:'wrong'}):
                    with self.assertRaisesRegex(ValueError,'anonymous PTE proof differs from the measured'):
                        matched()

    def test_guest_worker_context_switch_binds_local_cpu_and_pending_rollover(self):
        q=qualified
        ev={k:json.loads((gate.ROOT/k).read_bytes()) for k in
                (q.GUEST_WORKER_CONTEXT_SWITCH,q.GUEST_WORKER_PRESENT_PTE,q.GUEST_WORKER_EXIT_MM)}
        item=ev[q.GUEST_WORKER_CONTEXT_SWITCH]
        for name,row in item['profiles'].items():
            service=row['service_sha256']
            def select():
                return q.selected_guest_worker_context_switch(name,service,ev)
            self.assertTrue(select()['pending_cpu_local_vmalle1_before_incoming_ttbr'])
            self.assertFalse(select()['fast_path_issues_tlbi'])
            self.assertFalse(select()['remote_tlb_invalidation_proved'])
            for obj,key,value,expected in (
                    (item,'kernel_sha256','x','previous PTE'),(row,'service_sha256','x','previous PTE'),
                    (item['parents_sha256'],q.GUEST_WORKER_PRESENT_PTE,'x','previous PTE'),
                    (item['control'],'boot_tcr_a1',0,'register installation'),
                    (item['control'],'local_vmalle1','0','register installation'),
                    (item['native']['context_switches'][0],'local_vmalle1',0,'register installation'),
                    (item['scope'],'requires_completed_serialized_rollover',False,'isolation scope'),
                    (item['scope'],'hardware_tlb_effect_assumed',False,'isolation scope'),
                    (item['scope'],'remote_tlb_invalidation_proved',True,'isolation scope'),
                    (item['scope'],'all_aliases_revoked',True,'isolation scope')):
                with self.subTest(profile=name,key=key), patch.dict(obj,{key:value}):
                    with self.assertRaisesRegex(ValueError,expected):
                        select()

    def test_guest_worker_present_pte_selector_preserves_the_per_page_and_tlb_boundary(self):
        q=qualified
        ev={k:json.loads((gate.ROOT/k).read_bytes()) for k in (q.GUEST_WORKER_PRESENT_PTE,q.GUEST_WORKER_EXIT_MM)}
        item=ev[q.GUEST_WORKER_PRESENT_PTE]
        for name,row in item['profiles'].items():
            service=row['service_sha256']
            def select():
                return q.selected_guest_worker_present_pte(name,service,ev)
            self.assertTrue(select()['present_pte_cleared'])
            self.assertFalse(select()['all_aliases_revoked'])
            self.assertEqual(select()['page_bytes'],4096)
            for obj,key,value,expected in (
                    (item,'kernel_sha256','','prior mapping'),(row,'service_sha256','','prior mapping'),
                    (item['parents_sha256'],q.GUEST_WORKER_EXIT_MM,'x','prior mapping'),
                    (item['sites'],'pte_clear','0','native page'),
                    (item['scope'],'page_bytes',16384,'native page'),
                    (item['numeric']['full_mm_tlb_cuts'][0],'tlbi_instructions',1,'native page'),
                    (item['scope'],'later_segment_requires_reached_cursor',False,'disposition'),
                    (item['scope'],'remote_tlb_invalidation_proved',True,'disposition'),
                    (item['scope'],'all_aliases_revoked',True,'disposition'),
                    (item['scope'],'safe_reuse_proved',True,'disposition')):
                with self.subTest(profile=name,key=key), patch.dict(obj,{key:value}):
                    with self.assertRaisesRegex(ValueError,expected):
                        select()

    def test_guest_worker_exit_mm_selects_the_same_syscall_kernel_and_vma(self):
        q=qualified
        keys=(q.GUEST_WORKER_EXIT_MM,q.EIF_BOOTSTRAP_IDENTITY,q.CANCELLED_WORKER_LIFETIME)
        ev={key:json.loads((gate.ROOT/key).read_bytes()) for key in keys}
        item=ev[q.GUEST_WORKER_EXIT_MM]
        for name,row in item['profiles'].items():
            service=row['service_sha256']
            def select():
                return q.selected_guest_worker_exit_mm(name,service,ev)
            self.assertEqual(select()['bytes_in_page_range_request'],8168)
            self.assertTrue(select()['last_mm_user_required_for_unmap'])
            self.assertFalse(select()['pte_removal_proved'])
            for obj,key,value,expected in (
                    (item,'kernel_sha256','','different kernel'),
                    (item['parents_sha256'],q.CANCELLED_WORKER_LIFETIME,'x','different kernel'),
                    (row,'service_sha256','','different kernel'),
                    (row,'exit_syscall',[93,0],'unmap request'),
                    (item['detach'],'clear_store','0','unmap request'),
                    (item['native_proof']['retired_range'],'retired_bytes_in_request',0,'unmap request'),
                    (item['scope'],'requires_stack_vma_in_same_mm',False,'physical disposition'),
                    (item['scope'],'last_mm_user_required_for_unmap',False,'physical disposition'),
                    (item['scope'],'pte_removal_proved',True,'physical disposition'),
                    (item['scope'],'deployed_kernel_selected',True,'physical disposition')):
                with self.subTest(profile=name,key=key), patch.dict(obj,{key:value}):
                    with self.assertRaisesRegex(ValueError,expected):
                        select()

    def test_cancelled_worker_lifetime_binds_the_exit_cut_and_earlier_zero_counts(self):
        q = qualified
        keys = (q.CANCELLED_WORKER_LIFETIME,q.WORKER_LIFETIME_CONTINUATION,q.WORKER_CANCELLATION,q.DECODER_RETURN_LIFETIME,q.LIFECYCLE)
        ev = {k:json.loads((gate.ROOT/k).read_bytes()) for k in keys}
        item = ev[q.CANCELLED_WORKER_LIFETIME]
        for name, row in item['profiles'].items():
            service = row['elf_sha256']
            def select():
                return q.selected_cancelled_worker_lifetime(name,service,ev)
            self.assertEqual(select()['close_entry_bytes_preserved'],8168)
            self.assertEqual(select()['receipt_bytes_and_known_zeros']['65536']['frame_error'],[7688,0])
            for obj,key,value,expected in (
                    (row,'elf_sha256','','service or snapshot'),
                    (item['parents_sha256'],q.WORKER_CANCELLATION,'x','service or snapshot'),
                    (item['scope'],'exit_horizon_requires_quiescent_linked_stdio',False,'platform limit'),
                    (item['scope'],'physical_erasure',True,'platform limit'),
                    (item['scope'],'supervisor_after_exact_reap','RESTART','platform limit'),
                    (item['scope'],'horizon','terminated','platform limit'),
                    (row['retired_snapshot'],'additional_zero_bytes',8168,'native case'),
                    (row['cases'][0],'kernel_mask_output',[0,16],'native case'),
                    (row['cases'][0],'exit_syscall',[94,1],'native case'),
                    (row['receipt_decision_equality_and_known_zeros']['4096'],'frame_error',[8168,88],'inherited receipt')):
                with self.subTest(profile=name,key=key), patch.dict(obj,{key:value}):
                    with self.assertRaisesRegex(ValueError,expected):
                        select()

    def test_worker_lifetime_preserves_the_same_receipt_snapshot_to_close(self):
        q = qualified
        keys = (q.WORKER_LIFETIME_CONTINUATION, q.DECODER_RETURN_LIFETIME,
                q.RETIRED_DECODER_RESPONSE_WRITE, q.SERVICE_HANDOFF, q.RETIRED_DECODER_BOUNDARY)
        evidence = {key: json.loads((gate.ROOT/key).read_bytes()) for key in keys}
        item = evidence[q.WORKER_LIFETIME_CONTINUATION]
        for name, row in item['profiles'].items():
            service = row['service_sha256']
            def select():
                return q.selected_worker_lifetime_continuation(name, service, evidence)
            self.assertEqual(select()['matched_previous_zero_bytes'], 88)
            self.assertEqual(select()['failure_by_page_size']['16384'], {'bytes':7880,'previous_zero_bytes':56})
            for obj, key, value, expected in (
                    (row, 'service_sha256', '', 'service or owner'),
                    (item['parents_sha256'], q.SERVICE_HANDOFF, 'x', 'service or owner'),
                    (item['scope'], 'stable_zero_log_filter', False, 'runtime or disposal'),
                    (item['scope'], 'physical_erasure', True, 'runtime or disposal'),
                    (row['ownership'], 'moved_from_zero', 0, 'original owner'),
                    (row['provider_and_error_abi'], 'allocator_requests_bytes', [8], 'original owner'),
                    (row['pages']['4096']['frame_error'], 'receipt_snapshot_bytes_preserved', 8168, 'per-page'),
                    (row['pages']['65536']['short_or_mismatch'], 'previous_zero_bytes_preserved', 88, 'per-page'),
                    (row['pages']['16384']['match'], 'preserved_worker_relative_interval', [0,0], 'per-page'),
                    (row['pages']['4096']['existing_small_slots'], 'previous_zero_bytes_preserved', 1, 'per-page')):
                with self.subTest(profile=name, field=key), patch.dict(obj, {key:value}):
                    with self.assertRaisesRegex(ValueError, expected):
                        select()

    def test_decoder_return_lifetime_binds_the_reset_snapshot_and_allocator(self):
        q = qualified
        keys = (q.DECODER_RETURN_LIFETIME, q.RETIRED_DECODER_RESPONSE_WRITE, q.WORKER_TEARDOWN)
        evidence = {k: json.loads((gate.ROOT / k).read_bytes()) for k in keys}
        item = evidence[q.DECODER_RETURN_LIFETIME]
        for name, row in item['images'].items():
            service = row['elf_sha256']
            def select():
                return q.selected_decoder_return_lifetime(name, service, evidence)
            self.assertEqual(select()['preserved_reset_entry_bytes'], 8168)
            self.assertFalse(select()['identical_to_receipt_decision_snapshot_at_close_proved'])
            for domain, key, value, diagnostic in (
                    (row, 'elf_sha256', '', 'native cleanup or service'),
                    (item['parents_sha256'], q.WORKER_TEARDOWN, 'x', 'native cleanup or service'),
                    (item['scope'], 'receipt_bytes_identified_through_entire_teardown', True, 'disposal scope'),
                    (item['scope'], 'typed_allocator_arena_required', False, 'disposal scope'),
                    (row['arms']['nonzero_status'], 'first', '0xb0d380', 'snapshot or exit'),
                    (row, 'additional_zero_bytes', 88, 'snapshot or exit'),
                    (row['receipt_to_first_provider_lookup'], 'before_pc', '0xb0d414', 'snapshot or exit'),
                    (row['allocator_rank'], 'max_simultaneous_group_frames', 1, 'allocator footprint'),
                    (row['nested_allocator_pages']['4096'], 'maximum_group_frames', 1, 'allocator footprint')):
                with self.subTest(name=name, key=key), patch.dict(domain, {key: value}):
                    with self.assertRaisesRegex(ValueError, diagnostic):
                        select()

    def test_retired_stack_during_io_preserves_the_selected_worker_snapshot(self):
        q = qualified
        keys = (q.RETIRED_DECODER_RESPONSE_WRITE, q.RETIRED_DECODER_BOUNDARY, q.SERVICE_RECEIPT)
        evidence = {k: json.loads((gate.ROOT / k).read_bytes()) for k in keys}
        for name, row in evidence[q.RETIRED_DECODER_RESPONSE_WRITE]['images'].items():
            def select():
                return q.selected_retired_decoder_response_write(name, row['elf_sha256'], evidence)
            self.assertEqual((select()['preserved_bytes'], select()['minimum_zero_bytes']), (8168, 88))
            with patch.dict(row, {'additional_zero_bytes_credited': 1}):
                with self.assertRaisesRegex(ValueError, 'inherited byte'):
                    select()
            with patch.dict(row['cutpoints'], {'digest_match': row['cutpoints']['digest_mismatch']}):
                with self.assertRaisesRegex(ValueError, 'return site'):
                    select()

    def test_retired_decoder_stack_credits_only_proved_writes_on_the_selected_image(self):
        q = qualified
        keys = (q.RETIRED_DECODER_BOUNDARY, q.NATIVE_SERVICE_RECORD_SITES)
        evidence = {k: json.loads((gate.ROOT / k).read_bytes()) for k in keys}
        item = evidence[q.RETIRED_DECODER_BOUNDARY]
        for name, row in item['images'].items():
            def select():
                return q.selected_retired_decoder_boundary(name, row['elf_sha256'], evidence)
            self.assertEqual(select()['minimum_zero_bytes'], 88)
            with patch.dict(row['response_write_entry'], {'zero_lower_bound': 256}):
                with self.assertRaisesRegex(ValueError, 'guaranteed writes'):
                    select()
            with patch.dict(item['scope'], {'all_session_copies_erased': True}):
                with self.assertRaisesRegex(ValueError, 'lifetime scope'):
                    select()

    def test_ordinary_bootstrap_pid1_requests_restart_once_per_matched_child(self):
        q = qualified
        evidence = {p: json.loads((gate.ROOT / p).read_bytes()) for p in (q.BOOTSTRAP_PID1, q.LIFECYCLE)}
        image_hashes = evidence[q.LIFECYCLE]['elf_sha256']
        for name, image in image_hashes.items():
            selected = q.selected_bootstrap_pid1_supervision(name, image, evidence)
            self.assertEqual(selected['linux_reboot_command'], 0x01234567)
            self.assertEqual(selected['max_pid1_fork_calls'], 1)
            self.assertIsNone(selected['physical_disposal'])
            self.assertTrue(selected['requires_matching_measured_init'])
            opposite = next(other for other in image_hashes.values() if other != image)
            with self.assertRaisesRegex(ValueError, 'bootstrap PID1 supervision'):
                q.selected_bootstrap_pid1_supervision(name, opposite, evidence)
            for row, field, change in [
                    ('scope', 'max_pid1_fork_calls', 2), ('scope', 'reboot_command', 0x4321fedc),
                    ('scope', 'kernel_restart_outcome', 'stopped'), ('init', 'sha256', '0' * 64)]:
                with patch.dict(evidence[q.BOOTSTRAP_PID1][row], {field: change}):
                    with self.assertRaisesRegex(ValueError, 'bootstrap PID1 supervision'):
                        q.selected_bootstrap_pid1_supervision(name, image, evidence)

    def test_worker_teardown_uses_the_accepted_descriptor_and_preserves_cleanup_order(self):
        q = qualified
        keys = (q.WORKER_CANCELLATION, q.WORKER_TEARDOWN, q.ACCEPTED_SOCKET, q.LIFECYCLE)
        evidence = {k: json.loads((gate.ROOT / k).read_bytes()) for k in keys}
        for profile, image in evidence[q.LIFECYCLE]['elf_sha256'].items():
            result = q.selected_worker_teardown(profile, image, evidence)
            self.assertEqual(result['ordinary_paths'], {'success': 2, 'error': 16})
            self.assertTrue(result['peer_eof_requires_separate_observation'])
            row = next(r for r in evidence[q.WORKER_TEARDOWN]['images'] if r['elf_sha256'] == image)
            self.assertEqual(result['pending_cancellation']['conditional_last_thread_status'], 0)
            cancel = next(r for r in evidence[q.WORKER_CANCELLATION]['images'] if r['elf_sha256'] == image)
            with patch.dict(cancel['common_native_result']['pending_close'], {'socket_close_syscalls': 1}):
                with self.assertRaisesRegex(ValueError, 'worker cancellation'):
                    q.selected_worker_teardown(profile, image, evidence)
            branch = row['post_service_ordinary_paths']['error']
            with patch.dict(branch, {'mandatory_calls': list(reversed(branch['mandatory_calls']))}):
                with self.assertRaisesRegex(ValueError, 'cleanup order'):
                    q.selected_worker_teardown(profile, image, evidence)
            with patch.dict(row, {'application_connection': {}}):
                with self.assertRaisesRegex(ValueError, 'accepted descriptor'):
                    q.selected_worker_teardown(profile, image, evidence)

    def test_accepted_socket_requires_consistent_frame_and_peer_observations(self):
        records = (qualified.ACCEPTED_SOCKET, qualified.RESPONSE_FRAME, qualified.TRANSPORT, qualified.LIFECYCLE)
        evidence = {path: json.loads((gate.ROOT / path).read_bytes()) for path in records}
        frame = evidence[qualified.RESPONSE_FRAME]['images']
        socket = evidence[qualified.ACCEPTED_SOCKET]
        for name, other in (('original', 'framed'), ('framed', 'original')):
            service = frame[name]['elf_sha256']
            row = next(row for row in socket['images'] if row['image'] == service)
            observed = row['vectors'][0]

            def check():
                qualified.selected_accepted_socket(name, service, evidence)

            for field in ('machine_report_sha256', 'socket_report_sha256'):
                with self.subTest(name=name, field=field), patch.dict(frame[name], {field: frame[other][field]}):
                    with self.assertRaisesRegex(ValueError, 'selected image report'):
                        check()
            for field, replacement, message in (
                    (socket, {'images': [row, row]}, 'unique report'),
                    (row, {'image': frame[other]['elf_sha256']}, 'unique report'),
                    (socket['source_inputs_sha256'], {qualified.LIFECYCLE: '00' * 32}, 'different lifecycle'),
                    (socket['source_inputs_sha256'], {qualified.RESPONSE_FRAME: '00' * 32}, 'different lifecycle'),
                    (row['machine']['worker'], {'receipt_reader': '0xb05c8c'}, 'call sites'),
                    (observed, {'accepted_fd': observed['listener_fd']}, 'observer contradicts'),
                    (observed, {'decoy_bytes': 4}, 'observer contradicts'),
                    (observed, {'recv_returns': [4, 35]}, 'observer contradicts'),
                    (observed, {'events': ['accept4']}, 'observer contradicts'),
                    (row, {'vectors': row['vectors'][:-1]}, 'cases are incomplete')):
                with self.subTest(name=name, change=next(iter(replacement))), patch.dict(field, replacement):
                    with self.assertRaisesRegex(ValueError, message):
                        check()

    def test_completed_nsm_response_distinguishes_an_empty_vector_from_a_missing_report(self):
        q = qualified
        needed = (q.NSM_RETURNED_RESPONSE, q.NSM_FAILED_ISSUANCE, q.NSM_REQUEST)
        evidence = {k: json.loads((gate.ROOT / k).read_bytes()) for k in needed}
        item = evidence[q.NSM_RETURNED_RESPONSE]
        for name, row in item['profiles'].items():
            def select():
                return q.selected_nsm_returned_response(name, row['elf_sha256'], evidence)
            self.assertEqual(select()['canonical_error_variants'], 9)
            with patch.dict(item['scope'], {'empty_attestation_document': 'Missing'}):
                with self.assertRaisesRegex(ValueError, 'public disclosure'):
                    select()
            with patch.dict(row['native_post_syscall']['EmptyIovec'], {'response_load_bytes': 1}):
                with self.assertRaisesRegex(ValueError, 'decoder result'):
                    select()

    def test_failed_nsm_issuance_distinguishes_a_pending_call_from_a_return(self):
        q = qualified
        keys = (q.NSM_FAILED_ISSUANCE, q.NSM_REQUEST, q.NSM_INTERVAL, q.CAUSAL_ISSUER_SAMPLER,
                q.ISSUANCE_COUPLING, q.ISSUANCE_REFINEMENT)
        evidence = {k: json.loads((gate.ROOT / k).read_bytes()) for k in keys}
        item = evidence[q.NSM_FAILED_ISSUANCE]
        for name, row in item['profiles'].items():
            def select():
                return q.selected_failed_nsm_issuance(name, row['elf_sha256'], evidence)
            self.assertFalse(select()['pending_emits_completed_round'])
            with patch.dict(item['scope'], {'returned': 'Denied'}):
                with self.assertRaisesRegex(ValueError, 'issuer prefix'):
                    select()
            with patch.dict(row['remaining_linux_errnos'], {'response_wipes': 0}):
                with self.assertRaisesRegex(ValueError, 'cleanup'):
                    select()

    def test_nsm_report_binds_the_service_and_the_measured_request(self):
        record = json.loads((gate.ROOT / qualified.NSM_REQUEST).read_bytes())
        for name, other in (('original', 'framed'), ('framed', 'original')):
            row, alternate = record['profiles'][name], record['profiles'][other]
            service, shared = row['elf_sha256'], record['shared_result']

            def check():
                qualified.selected_nsm_request(name, service, record)

            with patch.dict(row, {'cli_output_sha256': alternate['cli_output_sha256']}), self.subTest(name=name):
                with self.assertRaisesRegex(ValueError, 'differs from the selected image report'):
                    check()
            with patch.dict(shared, {'elf_sha256': alternate['elf_sha256']}):
                with self.assertRaisesRegex(ValueError, 'supplies its own service image'):
                    check()

            # Reissue the per-image hash after changing the claimed semantics.
            # Correctly hashing a different report cannot qualify that claim.
            for change in ({'stopped_before': '0xb891b0'}, {'entry': '0xb13ed0'},
                           {'canonical_definition_sha256': '00' * 32},
                           {'writer_calls': shared['writer_calls'][:-1] + [[76, 128, 2]]},
                           {'allocations': shared['allocations'][:-1] + [[0xb0f1e0, 4096]]},
                           {'solver_batches': {}}, {'symbolic_conditions': 0}):
                with self.subTest(name=name, field=next(iter(change))), patch.dict(shared, change):
                    raw = json.dumps({'elf_sha256': service, **shared}, indent=2, sort_keys=True) + '\n'
                    with patch.dict(row, {'cli_output_sha256': hashlib.sha256(raw.encode()).hexdigest()}):
                        with self.assertRaisesRegex(ValueError, 'NSM request report'):
                            check()

    def test_packaged_policy_wire_scope_uses_signed_bytes(self):
        pcrs = {f'PCR{i}': b * 48 for i, b in enumerate(('12', '34', '56'))}
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            for profile in ('original', 'framed'):
                selected = qualified.selected_profile(profile)
                manifest = dict(version=1, executable_sha256=selected['service_sha256'],
                                model_sha256=selected['model']['sha256'], tokenizer_sha256=selected['tokenizer_sha256'],
                                model_bytes=selected['model']['bytes'])
                source = directory / 'deployment.json'
                measurements = directory / 'measurements.json'
                policy_path = directory / 'client-policy.json'
                source.write_text(json.dumps(manifest, indent=2) + '\n')
                measurements.write_text(json.dumps({'Measurements': {'HashAlgorithm': 'Sha384', **pcrs}}))
                package.policy(source, measurements, policy_path)
                artifacts = {'client-policy.json': gate.record(policy_path)}
                parsed, raw = qualified.signed_json_snapshot(directory, artifacts, 'client-policy.json')
                self.assertTrue(qualified.packaged_policy.matches(raw, manifest, pcrs))
                self.assertFalse(qualified.packaged_policy.matches(raw, manifest, pcrs | {'PCR1': pcrs['PCR2']}))
                self.assertFalse(qualified.packaged_policy.matches(raw, manifest | {'model_bytes': 1}, pcrs))
                # Equivalent accepted JSON retains the existing decoded-policy evidence.
                policy_path.write_bytes(gate.canonical(parsed))
                with self.assertRaisesRegex(ValueError, 'signed artifact changed'):
                    qualified.signed_json_snapshot(directory, artifacts, 'client-policy.json')
                artifacts['client-policy.json'] = gate.record(policy_path)
                alternate, other = qualified.signed_json_snapshot(directory, artifacts, 'client-policy.json')
                self.assertEqual(parsed, alternate)
                self.assertFalse(qualified.packaged_policy.matches(other, manifest, pcrs))

    def test_selected_document_and_tag_reports(self):
        paths = (qualified.NSM_RESPONSE, qualified.NSM_INTERVAL, qualified.OFFER_WIRE, qualified.CLIENT_APPROVAL,
                 qualified.CLIENT_OPEN)
        fixed, interval, offer, approval, opening = (json.loads((gate.ROOT / p).read_bytes()) for p in paths)
        pair = offer['shared_result']['paired_socket_run']
        for name in ('original', 'framed'):
            with self.subTest(profile=name):
                profile = qualified.selected_profile(name)
                doc, tag = profile['attestation_document_to_client'], profile['client_second_flight_tag']
                self.assertEqual((doc['service_elf_sha256'], doc['client_elf_sha256']),
                                 (profile['service_sha256'], profile['client_sha256']))
                self.assertEqual(doc['request_report_sha256'], profile['service_nsm_request']['report_sha256'])
                self.assertEqual(doc['fixed_return_report_sha256'], fixed['profiles'][name]['cli_output_sha256'])
                self.assertEqual(doc['interval_report_sha256'], interval['profiles'][name]['cli_output_sha256'])
                self.assertEqual(doc['offer_wire_report_sha256'], offer['profiles'][name]['complete_cli_sha256'])
                self.assertEqual(doc['packaged_offer_verifier'], {'receipt_sha256': qualified.RECEIPTS[qualified.PACKAGED_OFFER],
                                 'policy_wire_sha256': qualified.RECEIPTS[qualified.POLICY_WIRE],
                                 'policy_fields_sha256': qualified.RECEIPTS[qualified.OFFER_POLICY_FIELDS], 'policy_bytes': 675})
                self.assertEqual(doc['historical_offer_verifier'], {'receipt_sha256': qualified.RECEIPTS[qualified.HISTORICAL_OFFER],
                                 'verification_unix_seconds': 1680004560, 'certificate_path_verified': True,
                                 'original_cose_signature_verified': True, 'service_claims_accepted': False})
                self.assertEqual(doc['partial_offer'], {'receipt_sha256': qualified.RECEIPTS[qualified.PARTIAL_OFFER],
                                 'frame_bytes': 4576, 'document_bytes': 4396, 'cut_positions_per_lane': 4577})
                self.assertEqual(doc['approval_report_sha256'], approval['complete_cli_sha256'])
                self.assertEqual(doc['client_root_der_sha256'], approval['checked_result']['root_der_sha256'])
                self.assertEqual((doc['canonical_document_bytes'], doc['offered_document_bytes'],
                                  doc['canonical_es384_approval_bytes'], doc['response_capacity'],
                                  doc['document_stream_offset']), ([0, 12262], [1, 12262], [364, 12262], 12288, 180))
                self.assertEqual((doc['issuer_return'], doc['client_approval_success']), ('0xb13a50', '0x384ee8'))
                self.assertEqual(doc['historical_pair'], dict(document_sha256=pair['document_sha256'],
                                 frame_sha256=pair['frame_sha256'], client_rejection='0x383458'))
                self.assertEqual(tag['client_elf_sha256'], profile['client_sha256'])
                self.assertEqual((tag['reader_call'], tag['open_entry'], tag['accept'], tag['reject']),
                                 ('0x3845e0', '0x5137d0', '0x3845f0', '0x384780'))
                self.assertEqual((tag['key_bytes'], tag['nonce'], tag['associated_data_bytes'],
                                  tag['ciphertext_bytes'], tag['tag_bytes'], tag['cleared_key_bytes']),
                                 (32, 0, 32, 0, 16, 32))
                self.assertEqual(tag['report_sha256'], qualified.RECEIPTS[qualified.CLIENT_OPEN])
                self.assertEqual(tag['kernel_log_sha256'], opening['kernel_transcript_sha256'])
                self.assertEqual(tuple(tag['statements_sha256']), qualified.CLIENT_OPEN_EXPORTS)
                self.assertEqual(tag['statements_sha256'], opening['theorem_statement_sha256'])
                self.assertEqual(tag['vectors_by_qemu_profile'], opening['vectors_by_qemu_profile'])

    def test_p384_verifier_joins_the_signed_message_arithmetic_and_offer_verdict(self):
        q = qualified
        paths = (q.CLIENT_APPROVAL, q.P384_DISPATCH, q.P384_SCALARS, q.P384_IMPORT, q.P384_ORDER,
                 q.P384_REMAINDER, q.P384_AFFINE_VERDICT, q.P384_VERDICT, q.P384_CALLER_WIDTH, q.COSE_SIGNATURE, q.HISTORICAL_OFFER, q.SHA384,
                 q.P384_INVERSE, q.P384_PRODUCTS, q.CLIENT_CERTIFICATES, q.P384_WIDE, q.P384_AFFINE, q.RUST_EVP,
                 q.P384_WINDOW, q.P384_MONT_PRODUCT, q.P384_WNAF, q.P384_POINT_MUL, q.P384_FIELD_ADD, q.P384_SCALAR_FLAGS,
                 q.P384_MONT_ENCODE, q.P384_MONT_DECODE, q.P384_POINT_ADD, q.P384_POINT_DOUBLE, q.P384_MONT_SHORT,
                 q.P384_MONT_CONTEXT, q.P384_FIELD_SUB, q.P384_ADD_ERRORS, q.P384_ACCUMULATOR_ERRORS,
                 q.P384_FIELD_SHIFT, q.P384_FIELD_HALF, q.P384_BATCH_AFFINE, q.P384_POINT_BLIND, q.P384_FIELD_INVERSION,
                 q.P384_BLIND_STORAGE, q.P384_CTR_DEVICE_FALLBACK, q.P384_CTR_PRIMARY_SOURCE, q.P384_CTR_PARENT_SEED, q.P384_CTR_INSTANTIATION, q.P384_RESEED_SCALAR_CONTINUITY, q.P384_DRBG_CTR_STREAM, q.P384_RESEED_AES_PHYSICAL, q.P384_CTR_POST_RESEED, q.P384_CTR_RESEED_TRANSITION, q.P384_CTR_FIRST_RETURN, q.P384_CTR_REKEY_LAW, q.P384_CTR_BLOCK_STATE, q.P384_RETAINED_DRAW, q.P384_BLINDING_RESERVE, q.P384_PRIVATE_BLINDING, q.P384_COMBINATION, q.P384_NATIVE_CONTRACT, q.P384_DIGEST_LIFETIME, q.P384_SIGNATURE_INPUT, q.P384_CONTEXT_POOL, q.P384_BLIND_GROWTH, q.P384_EQUATION, q.SHA384_PRIMITIVES, q.P384_KEY_FILTER, q.P384_KEY_OCTETS, q.P384_KEY_COPY, q.P384_BLIND_CALLER,
                 q.P384_SEC1, q.P384_COMPRESSED, q.P384_SET_AFFINE, q.P384_WIRE_EQUATION, q.P384_KEY_CHECK, q.P384_SQRT_POWER, q.OFFER_SIGNING_HISTORY,
                 q.CERTIFIED_SIGNING_GAME, q.OFFER_SIGNING_REDUCTION, q.OFFER_VERIFY_BUDGET, q.OFFER_VERIFY_QUERIES, q.APPROVAL_QUERY_ORIGIN, q.RECEIPT_OWNER_SIGNING, q.RECEIPT_OWNER_ADVANTAGE, q.SIGNING_REGISTRY_BUDGET, q.ONLINE_SIGNING_ADAPTER, q.INCREMENTAL_SIGNING_MONITOR, q.SIGNING_KEY_IDENTITY, q.MONITORED_SIGNING_CALLBACK, q.SIGNING_CAPACITY_BOUND, q.SIGNING_REGISTRY_PATTERN)
        evidence = {p: json.loads((gate.ROOT / p).read_bytes()) for p in paths}
        imports, order = evidence[q.P384_IMPORT], evidence[q.P384_ORDER]
        archive = evidence[q.COSE_SIGNATURE]['single_process_immutable_aws']
        historical = evidence[q.HISTORICAL_OFFER]['archived_aws']
        for profile in ('original', 'framed'):
            selection = q.selected_profile(profile)
            result = selection['client_signature_verification']
            client, revision = selection['client_sha256'], selection['same_client_session']['client_source_revision']

            def verify():
                return q.selected_client_signature(client, revision, evidence)

            self.assertEqual(verify(), result)
            self.assertEqual((result['point_encodings_bytes'], result['group_order_bits'], result['digest_bytes']), ([49, 97], 384, 48))
            self.assertEqual(result['historical_replay']['document_sha256'], historical['document_sha256'])
            self.assertIs(result['complete_native_ecdsa_proved'], False)
            affine = result['native_affine_and_verdict']
            self.assertEqual(affine['callback_status'], {'infinity': -1, 'equality': 1, 'inequality': 0})
            self.assertEqual(affine['aliased_field_division'], '0x3a80f4')
            self.assertTrue(affine['scope']['correct_group_result_and_coordinate_storage_required'])
            sampling = result['private_retained_draw']
            self.assertTrue(sampling['full_alphabet_law_is_conditional_benchmark'])
            actual_ctr = result['native_ctr_block_state']
            repeated = result['restricted_ideal_cipher']
            first = result['first_return_scalar_law']
            reseed = result['native_ctr_reseed_transition']
            post = result['post_reseed_scalar_law']
            physical_aes = result['physical_reseed_aes256']
            stream = result['native_drbg_ctr_stream']
            handoff = result['post_reseed_scalar_continuity']
            initial = result['native_ctr_instantiation']
            parent_seed = result['native_ctr_parent_seed']
            primary = result['native_ctr_primary_source']
            fallback = result['native_ctr_device_fallback']
            self.assertEqual(fallback['primary_source'], primary['proof_sha256'])
            self.assertEqual(fallback['result']['total_data_returns_max'], 156)
            self.assertIsNone(fallback['result']['old_readiness_retry_limit'])
            self.assertIsNone(fallback['scope']['deployment_fallback_frequency'])
            self.assertEqual(primary['parent_seed'], parent_seed['proof_sha256'])
            self.assertEqual(primary['result']['fixed_source_strength_parameter'], 1024)
            self.assertEqual(primary['result']['maximum_direct_returning_calls'], 144)
            self.assertFalse(primary['scope']['actual_kernel_entropy_quality'])
            self.assertEqual(parent_seed['child_instantiation'], initial['proof_sha256'])
            self.assertEqual(parent_seed['result']['parent_AES_blocks_without_reseed'], 21)
            self.assertEqual(parent_seed['result']['uniform_seed_event_gap_numerator'], 3*(1<<128)-2)
            self.assertEqual(parent_seed['result']['uniform_seed_event_gap_denominator'], 1<<256)
            self.assertFalse(parent_seed['scope']['internal_test_applies_to_public_transcript'])
            self.assertEqual(initial['post_reseed_handoff'], handoff['proof_sha256'])
            self.assertEqual(initial['result']['parent_seed_bytes'], 48)
            self.assertEqual(initial['result']['physical_AES_blocks'], 27)
            self.assertEqual(initial['result']['original_archive_subsequent_reseed_bytes'], 32)
            self.assertFalse(initial['scope']['entropy_distribution'])
            self.assertEqual(handoff['physical_stream'], stream['proof_sha256'])
            self.assertEqual(handoff['result']['returning_attempt_cap'], 100)
            self.assertEqual(handoff['result']['smallest_possible_import_lower_bound'], (1<<128)+2)
            self.assertFalse(handoff['result']['permutation_assumption'])
            self.assertFalse(handoff['scope']['entropy_law'])
            self.assertEqual(stream['physical_aes'], physical_aes['proof_sha256'])
            self.assertEqual(stream['result']['output_counter_offsets'], [1,2,3])
            self.assertEqual(stream['result']['key_counter_offsets'], [4,5])
            self.assertFalse(stream['scope']['entropy_law'])
            self.assertEqual(physical_aes['post_reseed_scalar_law'], post['proof_sha256'])
            self.assertEqual(physical_aes['result']['blocks_per_update'], [1, 3])
            self.assertEqual(physical_aes['result']['provider_schedule_offset'], 192)
            self.assertFalse(physical_aes['scope']['ideal_cipher_replacement'])
            self.assertEqual(post['native_reseed'], reseed['proof_sha256'])
            self.assertEqual(post['conditional_first_return'], first['proof_sha256'])
            self.assertEqual(post['result']['next_iv'], 'A2 xor W')
            self.assertFalse(post['scope']['deployment_collision_bound'])
            self.assertEqual(reseed['conditional_first_return'], first['proof_sha256'])
            self.assertEqual(reseed['archived_guard_causes'], ['parent epoch'])
            self.assertEqual(reseed['archived_child_reseeds'], 1)
            self.assertEqual(reseed['result']['parent_seed_bytes_on_reseed'], 32)
            self.assertFalse(reseed['scope']['proves_ideal_seed_freshness'])
            self.assertEqual(first['keyed_experiment'], repeated['proof_sha256'])
            self.assertEqual(first['result']['hundred_zero_reserved_strict_bits'], 531)
            self.assertFalse(first['result']['applies_to_first_rekey_collision_probability'])
            self.assertEqual(repeated['native_block_state'], actual_ctr['proof_sha256'])
            self.assertEqual(repeated['result']['per_row_pair_choices'], (2**128 - 3) * (2**128 - 4))
            self.assertEqual(repeated['result']['hundred_numerator'], '100*F+5050')
            self.assertFalse(repeated['scope']['real_AES_replacement'])
            self.assertEqual(actual_ctr['full_alphabet_benchmark'], sampling['proof_sha256'])
            self.assertEqual(actual_ctr['result']['over_range_triples'], 2**96-2**32-1)
            self.assertEqual(actual_ctr['result']['maximum_returning_attempts_without_uniformity'], 100)
            self.assertFalse(actual_ctr['result']['unconditional_iid_48_bytes'])

            self.assertEqual(sampling['private_generate'], '0x4ef4cc')
            self.assertEqual(sampling['law']['exhaustion_upper_bound_bits'], 25343)
            self.assertTrue(sampling['law']['finite_uniform_given_retention'])
            self.assertFalse(sampling['scope']['proves_deployment_entropy'])
            reserve = result['reached_blinding_workspace']
            self.assertEqual(reserve['retained_words'], [6, 6, 12, 0])
            self.assertEqual((reserve['maximum_coordinate_growth_requests'],reserve['maximum_post_draw_limb_bytes']), (3, 144))
            self.assertTrue(reserve['completion']['no_independent_six_success_premise'])
            self.assertFalse(reserve['proves_unconditional_heap_availability'])
            draw = result['native_private_coordinate_blinding']
            self.assertEqual((draw['private_draw_call'], draw['bytes_per_draw'], draw['maximum_draw_limb_growth_requests']),
                             ('0x3ac9f0', 48, 1))
            self.assertEqual(draw['combined_requested_limb_bytes'], 472)
            self.assertEqual(draw['range_failure'], {'status': 1, 'field_calls': 0, 'same_coordinates_and_flag': True})
            self.assertTrue(draw['partial_field_failure_may_return_one'])
            self.assertFalse(draw['scope']['proves_DRBG_entropy'])
            combined = result['native_point_combination']
            self.assertEqual((combined['theorem'], combined['affine_x_call'], combined['returned_group_element']),
                             ('ecdsa_point_at_affine_call', '0x3cbca0', '[u1]G + [u2]Q'))
            self.assertEqual(combined['scope']['blinding_field_successes_required'], 6)
            self.assertTrue(combined['slot_bounds_for_each_real_window'])
            self.assertEqual(combined['status_theorem'],'native_verified_status')
            self.assertTrue(combined['advance_iff_finite_affine_x_mod_order_equals_r'])
            inverse = result['native_order_inverse_and_scalars']
            self.assertEqual((inverse['inverse_theorem'], inverse['scalar_theorem'], inverse['point_mul_call']),
                             ('NATIVE_INVERSE', 'NATIVE_REDUCED_SCALARS', '0x3cbc84'))
            self.assertFalse(inverse['scope']['proves_ec_point_multiplication'])
            claim = result['conditional_numerical_equation']
            self.assertEqual(claim['theorem'], 'LINKED_CALLBACK_P384_WITNESS')
            self.assertEqual(claim['historical_signatures_checked'], 5)
            self.assertEqual(claim['required_completed_blinding_operations'], 6)
            wire_claim = result['conditional_wire_signature']
            self.assertEqual((wire_claim['theorem'], wire_claim['signature_bytes'], wire_claim['digest_bytes']),
                             ('RAW_ES384_ACCEPTS_IFF', 96, 48))
            self.assertEqual(result['offer_signing_history']['subject_key_from_signed_certificate'], 'signed_subject')
            self.assertEqual(result['offer_signing_history']['signature_checks_including_cose'], [2, 17])
            self.assertEqual(result['offer_signing_history']['signing_game']['bound'],
                             evidence[q.CERTIFIED_SIGNING_GAME]['games']['registry']['bound'])
            self.assertTrue(result['offer_signing_history']['signing_game']['source_query_projection']['rejected_returns_included'])
            self.assertEqual(result['offer_signing_history']['signing_game']['verifier_query_budget']['max_input_bytes'], 16297)
            wire_proof = evidence[q.P384_WIRE_EQUATION]
            certificates = result['signer_public_key']
            self.assertEqual(certificates['certified_encodings'], {'49': [2, 3], '97': [4]})
            self.assertEqual(certificates['coordinate_setter_entries'], {'49': '0x3c9ad0', '97': '0x3c73f4'})
            validation = evidence[q.P384_KEY_CHECK]
            self.assertTrue(certificates['native_validation']['finite_public_key_has_full_group_order'])
            coords = certificates['coordinate_reconstruction']
            self.assertEqual(coords['unique_finite_decoded_point_theorem'], 'SEC1_RAW_UNIQUE')
            self.assertTrue(coords['requires_ordinary_modular_arithmetic_and_storage'])
            power = evidence[q.P384_SQRT_POWER]
            self.assertEqual(coords['square_root_power']['word_intervals'], 27)
            math, compressed, affine = (evidence[k] for k in (q.P384_SEC1, q.P384_COMPRESSED, q.P384_SET_AFFINE))
            key_filter, key_decoder = evidence[q.P384_KEY_FILTER], evidence[q.P384_KEY_OCTETS]
            equation = evidence[q.P384_EQUATION]
            for target, field, change, why in (
                (evidence[q.SIGNING_REGISTRY_BUDGET], 'registry_transcript_sha256', '', 'signing budget'),
                (evidence[q.ONLINE_SIGNING_ADAPTER], 'charges_outstanding_request', False, 'online signing adapter'),
                (evidence[q.INCREMENTAL_SIGNING_MONITOR], 'registry_observation', {'prefix_state': '', 'loss': 'receipt_registry_law::loses'}, 'incremental signing monitor'),
                (evidence[q.SIGNING_KEY_IDENTITY], 'client_sha256', '', 'signing key identity'),
                (evidence[q.MONITORED_SIGNING_CALLBACK], 'authenticated_external_signing_history', True, 'monitored signing callback'),
                (evidence[q.SIGNING_CAPACITY_BOUND], 'interface', {**evidence[q.SIGNING_CAPACITY_BOUND]['interface'], 'driver': ''}, 'signing capacity bound'),
                (evidence[q.SIGNING_REGISTRY_PATTERN], 'observed_fields', [], 'signing registry comparison'),
                (evidence[q.RECEIPT_OWNER_ADVANTAGE], 'source_registry_online_adapter_required', False, 'adaptive receipt bound'),
                (evidence[q.RECEIPT_OWNER_SIGNING], 'epoch_must_precede_signing', False, 'receipt ownership'),
                (evidence[q.APPROVAL_QUERY_ORIGIN], 'same_document_for_approved_claims_and_queries', False, 'approval query origin'),
                (evidence[q.OFFER_VERIFY_QUERIES], 'covers_rejected_returns', False, 'query projection'),
                (evidence[q.OFFER_VERIFY_BUDGET], 'maximum_signed_input_bytes_per_attempt', 16384, 'query budget'),
                (evidence[q.P384_CTR_PARENT_SEED]['result'], 'reused_DF_bytes_at_successor', 0, 'native parent seed'),
                (evidence[q.P384_CTR_DEVICE_FALLBACK]['result'], 'total_data_returns_max', 144, 'native device fallback'),
                (evidence[q.P384_CTR_DEVICE_FALLBACK]['result'], 'old_readiness_retry_limit', 3, 'native device fallback'),
                (evidence[q.P384_CTR_DEVICE_FALLBACK]['scope'], 'deployment_fallback_frequency', 0, 'native device fallback'),
                (evidence[q.P384_CTR_DEVICE_FALLBACK]['joined_handoffs']['modern refusal'], 'publication', True, 'native device fallback'),
                (evidence[q.P384_CTR_DEVICE_FALLBACK]['strict_verus'], 'obligations', 0, 'native device fallback'),
                (evidence[q.P384_CTR_PRIMARY_SOURCE]['result'], 'fixed_source_strength_parameter', 384, 'native primary seed'),
                (evidence[q.P384_CTR_PRIMARY_SOURCE]['result'], 'maximum_direct_returning_calls', 48, 'native primary seed'),
                (evidence[q.P384_CTR_PRIMARY_SOURCE]['scope'], 'actual_kernel_entropy_quality', True, 'native primary seed'),
                (evidence[q.P384_CTR_PRIMARY_SOURCE]['scope'], 'uniform_child_seed_or_AES_advantage', True, 'native primary seed'),
                (evidence[q.P384_CTR_PRIMARY_SOURCE]['strict_verus'], 'obligations', 0, 'native primary seed'),
                (evidence[q.P384_CTR_PRIMARY_SOURCE]['archived']['max'][0], 'same_allocation_at_primary', False, 'native primary seed'),
                (evidence[q.P384_CTR_PRIMARY_SOURCE]['initial_AES_handoff'], 'parent_seed_bytes', 32, 'native primary seed'),
                (evidence[q.P384_CTR_PARENT_SEED]['result'], 'uniform_seed_event_gap_numerator', 1, 'native parent seed'),
                (evidence[q.P384_CTR_PARENT_SEED]['strict_verus'], 'obligations', 0, 'native parent seed'),
                (evidence[q.P384_CTR_PARENT_SEED]['issuance']['algorithm failure/1'], 'issued_bytes', 48, 'native parent seed'),
                (evidence[q.P384_CTR_PARENT_SEED]['scope'], 'entropy_distribution', True, 'native parent seed'),
                (evidence[q.P384_CTR_PARENT_SEED]['scope'], 'internal_test_applies_to_public_transcript', True, 'native parent seed'),
                (evidence[q.P384_CTR_PARENT_SEED]['archived']['max'][0], 'child_received_same_allocation', False, 'native parent seed'),
                (evidence[q.P384_CTR_INSTANTIATION]['result'], 'parent_seed_bytes', 32, 'native CTR instantiation'),
                (evidence[q.P384_CTR_INSTANTIATION]['result'], 'BCC_three_lane_batches', 5, 'native CTR instantiation'),
                (evidence[q.P384_CTR_INSTANTIATION]['first_key_install']['1'], 'returned_cache_bytes', 16, 'native CTR instantiation'),
                (evidence[q.P384_CTR_INSTANTIATION]['reported_failures']['install final CTR'], 'returned', 1, 'native CTR instantiation'),
                (evidence[q.P384_CTR_INSTANTIATION]['public_known_states']['max'][0], 'initial', '', 'native CTR instantiation'),
                (evidence[q.P384_CTR_INSTANTIATION]['archived']['max'][0], 'same_ECB_table_at_next_reseed', False, 'native CTR instantiation'),
                (evidence[q.P384_CTR_INSTANTIATION]['scope'], 'entropy_distribution', True, 'native CTR instantiation'),
                (evidence[q.P384_RESEED_SCALAR_CONTINUITY]['left_inverse'], 'independent_schedule_bits', 256, 'post-reseed scalar continuity'),
                (evidence[q.P384_RESEED_SCALAR_CONTINUITY]['state_handoff']['True'], 'protected_schedule_bytes_per_context', 240, 'post-reseed scalar continuity'),
                (evidence[q.P384_RESEED_SCALAR_CONTINUITY]['result'], 'returning_attempt_cap', 99, 'post-reseed scalar continuity'),
                (evidence[q.P384_RESEED_SCALAR_CONTINUITY]['result'], 'permutation_assumption', True, 'post-reseed scalar continuity'),
                (evidence[q.P384_RESEED_SCALAR_CONTINUITY]['scope'], 'entropy_law', True, 'post-reseed scalar continuity'),
                (evidence[q.P384_RESEED_SCALAR_CONTINUITY]['archived']['max'][0], 'same_imported_bignum_at_field_encoding', False, 'post-reseed scalar continuity'),
                (evidence[q.P384_DRBG_CTR_STREAM]['rekeys']['5/1'], 'key_set_on_return', False, 'native CTR stream'),
                (evidence[q.P384_DRBG_CTR_STREAM]['iv_refresh']['False'], 'final_cached_iv_length', 12, 'native CTR stream'),
                (evidence[q.P384_DRBG_CTR_STREAM]['provider_updates']['3/1/1'], 'batches', [3], 'native CTR stream'),
                (evidence[q.P384_DRBG_CTR_STREAM]['kernels']['eor3/2/1'], 'preserved_low_simd', 7, 'native CTR stream'),
                (evidence[q.P384_DRBG_CTR_STREAM]['result'], 'v_counter_offset', 5, 'native CTR stream'),
                (evidence[q.P384_DRBG_CTR_STREAM]['scope'], 'entropy_law', True, 'native CTR stream'),
                (evidence[q.P384_DRBG_CTR_STREAM]['native_archives']['max'][0], 'ctr32', ['0x3f1e20'], 'native CTR stream'),
                (evidence[q.P384_RESEED_AES_PHYSICAL]['schedule'], 'rounds', 12, 'physical AES'),
                (evidence[q.P384_RESEED_AES_PHYSICAL]['provider_installs']['ECB/0'], 'schedule_offset', 176, 'physical AES'),
                (evidence[q.P384_RESEED_AES_PHYSICAL]['block_cases']['48/in-place'], 'blocks', 2, 'physical AES'),
                (evidence[q.P384_RESEED_AES_PHYSICAL]['scope'], 'ideal_cipher_replacement', True, 'physical AES'),
                (evidence[q.P384_RESEED_AES_PHYSICAL]['scope'], 'ctr_mode_keystream_encryption', True, 'physical AES'),
                (evidence[q.P384_RESEED_AES_PHYSICAL]['native_archives']['max'][0], 'used_expansion_schedule', False, 'physical AES'),
                (evidence[q.P384_RESEED_AES_PHYSICAL]['native_known_answers']['cortex-a53'][0], 'ciphertext', '', 'physical AES'),
                (evidence[q.P384_CTR_POST_RESEED]['result'], 'exact_conditional_key_collision', '1/B^2', 'post-reseed key'),
                (evidence[q.P384_CTR_POST_RESEED]['result'], 'next_key', 'Y||Z', 'post-reseed key'),
                (evidence[q.P384_CTR_POST_RESEED]['result'], 'combined_two_sided_event_error', 'post_draw_error', 'post-reseed key'),
                (evidence[q.P384_CTR_POST_RESEED]['scope'], 'deployment_collision_bound', True, 'post-reseed key'),
                (evidence[q.P384_CTR_POST_RESEED]['ancestor_cut'], 'prefix_bytes', 2909, 'post-reseed key'),
                (evidence[q.P384_CTR_POST_RESEED]['scope'], 'real_AES_replacement', True, 'post-reseed key'),
                (evidence[q.P384_CTR_POST_RESEED]['exact_rational_example']['strict_bits'], 'self-loop label absent', 255, 'post-reseed key'),
                (evidence[q.P384_CTR_POST_RESEED]['archived']['max'][0], 'expansion_blocks', 2, 'post-reseed key'),
                (evidence[q.P384_CTR_POST_RESEED]['archived']['cortex-a53'][0], 'seed_bytes', 48, 'post-reseed key'),
                (evidence[q.P384_CTR_RESEED_TRANSITION]['result'], 'suffix_limit_for_99', 100, 'native reseed'),
                (evidence[q.P384_CTR_RESEED_TRANSITION]['result'], 'generation_after_failed_reseed', True, 'native reseed'),
                (evidence[q.P384_CTR_RESEED_TRANSITION]['result'], 'parent_generate_additional_bytes', 0, 'native reseed'),
                (evidence[q.P384_CTR_RESEED_TRANSITION]['scope'], 'proves_ideal_seed_freshness', True, 'native reseed'),
                (evidence[q.P384_CTR_RESEED_TRANSITION]['native']['max'][0], 'child_reseeds_during_draw', 0, 'native reseed'),
                (evidence[q.P384_CTR_RESEED_TRANSITION]['native']['cortex-a53'][0], 'cached_parent_epoch', 2, 'native reseed'),
                (evidence[q.P384_CTR_RESEED_TRANSITION]['nested_reseed']['child update failure'], 'status', 1, 'native reseed'),
                (evidence[q.P384_CTR_FIRST_RETURN]['result'], 'hundred_zero_reserved_strict_bits', 532, 'first-return scalar'),
                (evidence[q.P384_CTR_FIRST_RETURN]['result'], 'applies_to_first_rekey_collision_probability', True, 'first-return scalar'),
                (evidence[q.P384_CTR_FIRST_RETURN]['result'], 'first_over_rows', 2**96-2**32, 'first-return scalar'),
                (evidence[q.P384_CTR_FIRST_RETURN]['scope'], 'real_AES_replacement', True, 'first-return scalar'),
                (evidence[q.P384_CTR_REKEY_LAW]['result'], 'hundred_numerator', '100*F+4950', 'restricted ideal cipher'),
                (evidence[q.P384_CTR_REKEY_LAW]['result'], 'next_counter_block', 5, 'restricted ideal cipher'),
                (evidence[q.P384_CTR_REKEY_LAW]['experiment'], 'other_cipher_queries', 1, 'restricted ideal cipher'),
                (evidence[q.P384_CTR_REKEY_LAW]['experiment'], 'seed_key_fresh', False, 'restricted ideal cipher'),
                (evidence[q.P384_CTR_REKEY_LAW]['result'], 'reused_key_uses_installed_table', False, 'restricted ideal cipher'),
                (evidence[q.P384_CTR_REKEY_LAW]['scope'], 'real_AES_replacement', True, 'restricted ideal cipher'),
                (evidence[q.P384_CTR_REKEY_LAW], 'source_revision', '0'*40, 'restricted ideal cipher'),
                (evidence[q.P384_CTR_BLOCK_STATE]['result'], 'next_counter_block', 4, 'native CTR state'),
                (evidence[q.P384_CTR_BLOCK_STATE]['result'], 'zero_restart_possible_on_supported_import', True, 'native CTR state'),
                (evidence[q.P384_CTR_BLOCK_STATE]['result'], 'over_range_triples', 2**96-2**32, 'native CTR state'),
                (evidence[q.P384_CTR_BLOCK_STATE]['result'], 'unconditional_iid_48_bytes', True, 'native CTR state'),
                (evidence[q.P384_CTR_BLOCK_STATE]['scope'], 'proves_real_PRP_advantage', True, 'native CTR state'),
                (evidence[q.P384_CTR_BLOCK_STATE]['constructor'], 'target', '0x4ef4cc', 'native CTR state'),
                (evidence[q.P384_CTR_BLOCK_STATE]['native']['max']['archives'][0], 'key_width_bytes', 16, 'native CTR state'),
                (evidence[q.P384_RETAINED_DRAW]['law'], 'earliest_exhaustion_draw', 99, 'retained draw'),
                (evidence[q.P384_RETAINED_DRAW]['law'], 'exhaustion_upper_bound_bits', 25344, 'retained draw'),
                (evidence[q.P384_RETAINED_DRAW]['private_ctr'], '5', ['0x50', '0x4ef4cc'], 'retained draw'),
                (evidence[q.P384_RETAINED_DRAW]['native']['max'][0], 'advertised_maximum', 48, 'retained draw'),
                (evidence[q.P384_RETAINED_DRAW]['native_routes']['generator failure'], 'private_status', 1, 'retained draw'),
                (evidence[q.P384_RETAINED_DRAW], 'law_premises', [], 'retained draw'),
                (evidence[q.P384_RETAINED_DRAW]['scope'], 'proves_deployment_entropy', True, 'retained draw'),
                (evidence[q.P384_BLINDING_RESERVE]['source_flow']['generator'], 'Z_top', 6, 'blinding reserve'),
                (evidence[q.P384_BLINDING_RESERVE]['retained_pool']['15'], 'reborrowed_relative_slots', [0, 1, 2, 2], 'blinding reserve'),
                (evidence[q.P384_BLINDING_RESERVE]['native_heap'], 'class_index', 4, 'blinding reserve'),
                (evidence[q.P384_BLINDING_RESERVE]['conditional_preservation'], 'remaining_allocation_condition', '', 'blinding reserve'),
                (evidence[q.P384_BLINDING_RESERVE]['storage'], 'maximum_post_draw_limb_bytes', 96, 'blinding reserve'),
                (evidence[q.P384_BLINDING_RESERVE], 'proves_unconditional_heap_availability', True, 'blinding reserve'),
                (evidence[q.P384_PRIVATE_BLINDING]['capture'], 'bytes', 47, 'private blinding'),
                (evidence[q.P384_PRIVATE_BLINDING]['range_step']['exhausted'], 'comparison_calls', 1, 'private blinding'),
                (evidence[q.P384_PRIVATE_BLINDING]['wnaf'], 'partial_field_failure_may_return_one', False, 'private blinding'),
                (evidence[q.P384_PRIVATE_BLINDING]['storage'], 'maximum_draw_limb_growth_requests', 0, 'private blinding'),
                (evidence[q.P384_PRIVATE_BLINDING]['scope'], 'proves_DRBG_entropy', True, 'private blinding'),
                (evidence[q.P384_PRIVATE_BLINDING]['native']['max'], 'archive', [], 'private blinding'),
                (evidence[q.P384_COMBINATION]['schedule'], 'public_row_then_generator_row', False, 'native point combination'),
                (evidence[q.P384_COMBINATION]['schedule'], 'proves_per_window_slot_bounds', False, 'native point combination'),
                (evidence[q.P384_COMBINATION]['callback'], 'affine_x_call', '0x3cbc84', 'native point combination'),
                (evidence[q.P384_COMBINATION]['hol'], 'group_prefix_sha256', '0' * 64, 'native point combination'),
                (evidence[q.P384_COMBINATION]['scope'], 'assumes_digit_value_equations', True, 'native point combination'),
                (evidence[q.P384_COMBINATION]['verdict'], 'signature_test', '0x3831b0', 'native point combination'),
                (evidence[q.P384_COMBINATION], 'order_hex', evidence[q.P384_COMBINATION]['field_hex'], 'native point combination'),
                (evidence[q.P384_COMBINATION]['scope'], 'blinding_field_successes_required', 0, 'native point combination'),
                (evidence[q.P384_NATIVE_CONTRACT]['hol'], 'graph_definition_sha256', '0' * 64, 'native order inverse'),
                (evidence[q.P384_NATIVE_CONTRACT]['graph'], 'result_node', 486, 'native order inverse'),
                (evidence[q.P384_AFFINE_VERDICT], 'field_hex', evidence[q.P384_AFFINE_VERDICT]['order_hex'], 'affine verdict'),
                (evidence[q.P384_AFFINE_VERDICT]['bridge'], 'aliased_division_transfer', '0x3cbc84', 'affine verdict'),
                (evidence[q.P384_AFFINE_VERDICT]['bridge']['callback_status'], 'infinity', 0, 'affine verdict'),
                (evidence[q.P384_AFFINE_VERDICT]['scope'], 'proves_point_multiplication', True, 'affine verdict'),
                (evidence[q.P384_NATIVE_CONTRACT]['consumer'], 'physical_inverse_top', 1, 'native order inverse'),
                (evidence[q.P384_NATIVE_CONTRACT]['consumer'], 'second_destination_aliases_inverse', False, 'native order inverse'),
                (evidence[q.P384_NATIVE_CONTRACT]['scope'], 'proves_ec_point_multiplication', True, 'native order inverse'),
                (evidence[q.P384_DIGEST_LIFETIME]['pool'], 'digest_byte_range', [24, 48], 'P-384 digest lifetime'),
                (evidence[q.P384_DIGEST_LIFETIME]['pool']['routes_by_scalar_top']['1..5'],
                 'slots', [4, 2, 5], 'P-384 digest lifetime'),
                (evidence[q.P384_DIGEST_LIFETIME]['import_bound'],
                 'requires_default_allocation_and_owned_operand_frames', False, 'P-384 digest lifetime'),
                (evidence[q.P384_SIGNATURE_INPUT]['allocation'], 'maximum_malloc_calls', 4, 'P-384 signature input'),
                (evidence[q.P384_SIGNATURE_INPUT]['caller_cuts'], 'digest_error', '0x3a7f88', 'P-384 signature input'),
                (evidence[q.P384_CONTEXT_POOL]['callback'], 'scratch_offsets', [0, 24, 24, 72], 'P-384 scratch pool'),
                (evidence[q.P384_BLIND_GROWTH]['budget'], 'maximum_new_limb_allocations', 6, 'blinding growth'),
                (evidence[q.OFFER_SIGNING_REDUCTION], 'requires_accurate_ordered_online_embedding', False, 'registry'),
                (evidence[q.CERTIFIED_SIGNING_GAME]['games']['registry'], 'bound', '0', 'registry'),
                (evidence[q.OFFER_SIGNING_HISTORY], 'issuer_log_before_decision_required', False, 'issuance contract'),
                (evidence[q.OFFER_SIGNING_HISTORY], 'root_sha256', '', 'issuance contract'),
                (imports, 'client_sha256', selection['service_sha256'], 'different trusted client'),
                (imports, 'signature_import_calls', imports['signature_import_calls'][::-1], 'scalar or digest import'),
                (order['bn_num_bits'], 'result_bits', 383, 'order origin'),
                (evidence[q.P384_REMAINDER], 'ccmp_predicate_outcomes_checked', 1, 'coordinate reduction'),
                (evidence[q.P384_REMAINDER]['universal_success_queries'], 'callback_distinct', 0, 'coordinate reduction'),
                (evidence[q.P384_VERDICT]['cases_by_point_length']['49']['other_nonnegative'], 'end', '0x3831b0', 'client decision'),
                (evidence[q.P384_CALLER_WIDTH]['widths']['49']['cases']['approve'], 'instruction_trace_sha256', '', 'offer decision'),
                (archive, 'document_sha256', '', 'signed message'),
                (evidence[q.P384_INVERSE], 'exponent_hex', order['selected_order_hex'], 'different group order or exponent'),
                (evidence[q.P384_PRODUCTS], 'exact_product_limb_limit', 6, 'division helper or width'),
                (evidence[q.CLIENT_CERTIFICATES]['archive']['cpus']['max']['links'][1], 'parent_der_sha256', '', 'parent, child'),
                (evidence[q.P384_WIDE], 'verified_estimate_frame_and_spill_entries', 33, 'both scalar product calls'),
                (evidence[q.P384_WIDE], 'public_input_limit_exclusive', 2**384, 'both scalar product calls'),
                (evidence[q.P384_AFFINE]['native_paths']['general_z'], 'callback_cut', '', 'affine extraction'),
                (evidence[q.RUST_EVP]['original_instructions_and_obligations']['nonempty'], 'numerical_calls', [], 'digest operation'),
                (evidence[q.P384_WINDOW]['schedule'], 'digits', [0] * 77, 'inverse window'),
                (evidence[q.P384_WINDOW]['schedule'], 'six_word_core_calls', 485, 'inverse window'),
                (evidence[q.P384_POINT_MUL]['recoding_rows'][0], 'scalar', 'u1', 'scalar row'),
                (evidence[q.P384_POINT_MUL]['callback'], 'affine_x_call', '', 'coordinate callback'),
                (evidence[q.P384_MONT_PRODUCT]['parameters']['order'], 'n0', '0x1', 'Montgomery parameters'),
                (evidence[q.P384_MONT_PRODUCT], 'short_top_fallback_dispatch_classes', 0, 'six-word caller'),
                (evidence[q.P384_WNAF]['exported_theorem'], 'maximum_emitted_bytes', 384, 'signed-digit recoding'),
                (evidence[q.P384_WNAF]['ordinary_caller_windows'][2], 'minimum_bits', 71, 'signed-digit recoding'),
                (evidence[q.P384_SCALAR_FLAGS]['scope'], 'requires_readable_capacity_when_flagged', False, 'scalar flags'),
                (evidence[q.P384_SCALAR_FLAGS]['scope'], 'flag_clearance_required', True, 'scalar flags'),
                (evidence[q.P384_FIELD_ADD], 'field_prime_hex', order['selected_order_hex'], 'field addition'),
                (evidence[q.P384_FIELD_ADD]['point_call_sites'], 'ossl_ec_GFp_simple_add', [], 'field addition'),
                (evidence[q.P384_MONT_DECODE]['parameters']['order'], 'canonical_input_limit_exclusive', hex(2**768), 'conversion boundary'),
                (evidence[q.P384_MONT_ENCODE]['successful_classes']['field_selected'][0], 'rr_physical_top', 5, 'physical RR width'),
                (evidence[q.P384_POINT_ADD], 'public_double_entry', '', 'doubling destination'),
                (evidence[q.P384_POINT_DOUBLE]['field_theorems'], 'closed', [], 'group-law case'),
                (evidence[q.P384_MONT_SHORT], 'same_source_square_tops', [0, 1, 2, 3, 5], 'short Montgomery product'),
                (evidence[q.P384_MONT_CONTEXT]['contexts']['field'], 'rr_top', 5, 'Montgomery context'),
                (evidence[q.P384_MONT_CONTEXT]['contexts']['order'], 'n0_hex', '1', 'Montgomery context'),
                (evidence[q.P384_MONT_CONTEXT]['group_fields'], 'a_montgomery_hex', '0', 'group coefficients'),
                (evidence[q.P384_MONT_CONTEXT]['group_fields'], 'precomputation_pointer_is_null', False, 'precomputation'),
                (evidence[q.P384_MONT_CONTEXT]['storage_model'], 'relative_to_concrete_addresses', False, 'allocation scope'),
                (evidence[q.P384_FIELD_SUB], 'field_prime_hex', order['selected_order_hex'], 'field subtraction'),
                (evidence[q.P384_FIELD_SUB]['point_call_sites'], 'ossl_ec_GFp_simple_invert', [], 'field subtraction'),
                (evidence[q.P384_FIELD_SUB]['scope'], 'covers_in_place_either_input', False, 'field subtraction'),
                (evidence[q.P384_ADD_ERRORS]['add'], 'failure_cases', 0, 'point-addition error coverage'),
                (evidence[q.P384_ADD_ERRORS]['callers'], 'verifier_signed_int', 1, 'point-addition error'),
                (evidence[q.P384_ADD_ERRORS]['callers']['add_calls'], 'odd_table', '', 'point-addition error'),
                (evidence[q.P384_ADD_ERRORS]['callers']['cases']['digit_row_0'], 'released_points', 0, 'point-addition error'),
                (evidence[q.P384_ACCUMULATOR_ERRORS]['loop_frame'], 'native_caller_stores', 1, 'accumulator failure frame'),
                (evidence[q.P384_ACCUMULATOR_ERRORS]['returns_by_window']['4,4'], 'released_points', 0, 'accumulator failure frame'),
                (evidence[q.P384_FIELD_SHIFT], 'excluded_named_group_site', '', 'field shift'),
                (evidence[q.P384_FIELD_SHIFT]['point_call_sites']['ossl_ec_GFp_simple_dbl'], '0x3d40b4', 2, 'field shift'),
                (evidence[q.P384_FIELD_HALF]['scope'], 'native_shift_widths_in_words', list(range(7)), 'field halving'),
                (evidence[q.P384_FIELD_HALF]['selected_caller']['original_calls'], 'BN_add', '', 'field halving'),
                (evidence[q.P384_BATCH_AFFINE], 'encodings', ['0x3d4978'], 'batch affine'),
                (evidence[q.P384_BATCH_AFFINE], 'selected_caller_counts', [2, 16], 'batch affine'),
                (evidence[q.P384_POINT_BLIND]['classified_returns']['field-3'], 'return', 0, 'blinding return status'),
                (evidence[q.P384_POINT_BLIND], 'completed_field_calls', [], 'coordinate blinding'),
                (evidence[q.P384_FIELD_INVERSION], 'exponent_hex', order['selected_order_hex'], 'field inversion'),
                (evidence[q.P384_FIELD_INVERSION]['sliding_schedule'], 'products', 486, 'field inversion'),
                (evidence[q.P384_FIELD_INVERSION]['fixed_schedule'], 'total_products', 460, 'field inversion'),
                (evidence[q.P384_FIELD_INVERSION], 'zero_callback_result', 1, 'field inversion'),
                (evidence[q.P384_FIELD_INVERSION], 'actual_callback_flag_masks', [[4, 4, 4]], 'field inversion'),
                (evidence[q.P384_BLIND_CALLER]['native'], 'copy_to_wrapper_caller_stores', 1, 'blinding caller'),
                (evidence[q.P384_BLIND_CALLER]['hol'], 'closed', [], 'one-use theorem'),
                (evidence[q.P384_BLIND_CALLER]['public_replay']['archived_signature_schedules'][0],
                 'caller_invocations', 2, 'blinding caller schedules'),
                (evidence[q.P384_BLIND_STORAGE]['resource_invariant'], 'first_free_bignum_words', 11, 'blinding storage'),
                (evidence[q.P384_BLIND_STORAGE]['resource_invariant'], 'unused_frame_slots', 1, 'blinding storage'),
                (evidence[q.SHA384_PRIMITIVES], 'elf_sha256', '', 'conditional P-384 equation'),
                (evidence[q.P384_KEY_COPY]['caller_route'], 'coordinates', ['x', 'y'], 'copied signer key'),
                (evidence[q.P384_KEY_COPY], 'callback_comparison', [], 'signature callback'),
                (key_filter['profile'], 'store_free_return', False, 'certified span'),
                (validation['machine']['joined_caller'], 'decodes', [], 'affine coordinates'),
                (validation['machine']['named_group_cofactors'], 'key_attached', 'zero', 'group order'),
                (validation['mathematics'], 'closed', ['VALID_KEY_DECODE_BOTH'], 'group order'),
                (wire_proof, 'closed', ['ENCODED_ES384_ACCEPTS_IFF'], 'wire signature theorem'),
                (wire_proof, 'ordered_component_imports', imports['signature_import_calls'][::-1], 'signature split'),
                (wire_proof, 'key_getter_return', '0x0', 'decoded key'),
                (math['hol'], 'closed', [], 'SEC 1 decoding theorem'),
                (math['public']['archived_points']['leaf'], 'uncompressed_sha256', '', 'different certificate'),
                (power['scope'], 'concludes_modular_power', False, 'operand contract'),
                (power, 'sqrt_exponent', '0x1', 'square-root power'),
                (power['fixed_window'], 'products', 452, 'native scan'),
                (power['word_intervals'][-1], 'high', 2**64 - 2, 'word-interval'),
                (power['seven_word_field_spill']['field_division_windows'], '7', 1, 'limb width'),
                (compressed['field_interface'], 'root_exponent', '0x0', 'compressed signer key'),
                (compressed['scope'], 'ordinary_field_power_is_conditional', False, 'field contract'),
                (affine['decoded_program'], 'unit_flag', 0, 'affine signer key'),
                (affine['curve_comparison_return'], '-1', 1, 'affine signer key'),
                (key_filter['accepted_encodings'], '97', [4, 6, 7], 'signer key encoding'),
                (key_filter['profile'], 'encoded_point_starts_at_content_plus', 0, 'certified span'),
                (key_filter['field_prime'], 'big_endian', order['selected_order_hex'], 'selected field'),
                (key_decoder['case_partition'], 'Bitwuzla', 'sat', 'signer key decoder'),
                (key_decoder['cases']['tag_02_exact_x1_y1_parity1'], 'end', '0x3c73f4', 'coordinate setter'),
                (key_decoder['cases']['tag_04_exact_x1_y1_parity1'], 'helper_calls', [], 'coordinate slice'),
                (equation['hol'], 'closed', equation['hol']['closed'][:-1], 'conditional P-384 equation'),
                (equation['hol'], 'generator', 'Q', 'conditional P-384 equation'),
                (equation['callback'], 'infinity', 1, 'conditional P-384 equation'),
                (equation, 'required_completed_blinding', [], 'conditional P-384 equation'),
                (equation['parents_sha256'], q.P384_BATCH_AFFINE, '', 'conditional P-384 equation'),
                (equation, 'historical_equations', {}, 'historical P-384 equation'),
                (equation['historical_equations']['root/ca1'], 'parent_key_sha256', '', 'historical P-384 equation'),
                (equation['historical_equations']['COSE'], 'digest_sha384', '', 'historical P-384 equation'),
                (equation['historical_equations']['COSE'], 'changed_digest_rejected', False, 'historical P-384 equation'),
                (historical, 'service_claims_accepted', True, 'signed message'),
            ):
                with self.subTest(profile=profile, field=field), patch.dict(target, {field: change}), self.assertRaisesRegex(ValueError, why):
                    verify()

    def test_session_evidence_uses_the_same_client_offer_clock_and_record(self):
        q = qualified
        paths = (q.RETURNED_PREFIX_OBSERVER,
                 q.REPEATED_HEADER_DEADLINE,
                 q.ISSUED_EXECUTION_HISTORY,
                 q.PUBLIC_ALLOCATION_HEADER,
                 q.CANCELLED_CLIENT_RESPONSE_WIPE,
                 q.ISSUED_HEADER_TRANSFER,
                 q.RETURNED_HEADER_BANK, q.INTERLEAVED_ISSUED_APPLICATION, q.OBSERVER_ENVIRONMENT,
                 q.NATIVE_CLIENT_BUFFER_WIPE,
                 q.ISSUED_MODEL_HANDLER,
                 q.CAUSAL_ISSUED_APPLICATION,
                 q.CLIENT_BUFFER_LIFETIME,
                 q.ENCODER_HEADER_RESOLUTION,
                 q.STOPPED_PRIVATE_RECEIPT_HEADER,
                 q.NATIVE_ATTESTATION_TIME, q.CLIENT_CERTIFICATES,
                 q.NATIVE_ENCODER_ACCESS,
                 q.REQUEST_HEADER_SOURCE_VIEW,
                 q.CLIENT_APPROVAL_CLOCK,
                 q.NATIVE_REQUEST_QUEUE,
                 q.CAUSAL_IDEAL_SUBMISSION,
                 q.IDEAL_RESPONDER_ORIGIN, q.CAUSAL_ROUND,
                 q.JOINT_APPROVAL_GAME, q.FIXED_ROUTE_APPROVAL_FRONTIER, q.FIXED_ROUTE_ISSUED_SERVICE,
                 q.TRANSPARENT_ISSUED_SERVICE, q.FORWARDED_OFFER_RECEIPT, q.ISSUED_RESPONDER_APPLICATION,
                 q.NATIVE_REFERENCE_APPROVAL,
                 q.ISSUED_RESPONDER_FLIGHT,
                 q.SINGLE_CHALLENGE_FORK,
                 q.APPROVAL_GAME_MARGINALS, q.FEEDBACK_RESPONDER_READER, q.CAUSAL_TCP_FLIGHT,
                 q.PUBLIC_RESPONSE_RECEIPT, q.METERED_RECEIPT_BANK, q.RECEIVED_BYTE_RECEIPT_BUDGET,
                 q.TOTAL_RESPONDER_ENROLLMENT,
                 q.APPROVAL_STATEMENT_REUSE, q.APPROVAL_SIGNING_SLOTS, q.GENERATED_RESPONDER_COMMIT,
                 q.TOTAL_PUBLIC_RANK, q.STOPPED_RING_SCHEDULE,
                 q.DISTINCT_APPROVAL_QUOTA, q.STOPPED_READER_SCHEDULE_LOSS,
                 q.BOUNDED_COMMITTED_READER,
                 q.FRESH_RESPONDER_TICKETS, q.GUEST_VSOCK_DEQUEUE, q.GUEST_WORKER_EXIT_MM,
                 q.STOPPED_COMMITTED_READER,
                 q.FRESH_ISSUER_RESPONDER, q.MEASURED_SERVICE_PRELUDE,
                 q.PACKET_ENVIRONMENT, q.PACKET_BLIND_WORK, q.PACKET_EXPOSED_INTEGRITY, q.PACKET_UNIFORM_SIZE_GUARD, q.PACKET_EXPOSED_TESTER_WORK, q.PACKET_PRIMITIVE_CERTIFICATES, q.EMPTY_HANDSHAKE_PRIVACY, q.TRAFFIC_PRIVACY, q.HKDF_PRF, q.HASH_COLLISION, q.PACKET_ODH_EXTRACT, q.ENTROPY_KEY_HAZARDS, q.STOPPED_ENTROPY_APPLICATION, q.JOINT_WORKLOAD_REFINEMENT, q.RELEASE_WORKLOAD_ESTIMATE, q.OFFER_VERIFY_BUDGET, q.COMMITTED_TCP_READER, q.STOPPED_NATIVE_FRAGMENT_DRIVER,
                 q.PACKET_BLIND_INTEGRITY, q.FRESH_ISSUER_COVERAGE, q.ARCHIVE_HISTORY_BOUND, q.APPROVAL_GAME, q.ISSUER_ORIGIN,
                 q.OBSERVED_FULL_BYTE_DRIVER,
                 q.DIRECTED_SESSION_WIRE,
                 q.PACKET_RESOURCE_FRONTIER, q.PACKET_RUNTIME, q.HASH_CARRIER,
                 q.NATIVE_CONDITIONED_PREFIX,
                 q.SHARED_ONLINE_APPLICATION_DRIVER,
                 q.ISSUER_PACKET_APPLICATION, q.MIDDLE_PACKET,
                 q.ONLINE_APPLICATION_PREFIX_DRIVER,
                 q.STOPPED_ISSUER_HANDOFF, q.CAUSAL_ISSUER_SAMPLER, q.ISSUANCE_REFINEMENT,
                 q.PAIRED_RECEIPT_POLICY_LAW,
                 q.BRANCHING_PREFIX_RESERVATION,
                 q.PAIRED_SOCKET_PREFIX_PROJECTION,
                 q.FINAL_BYTE_PREFIX_CREDIT,
                 q.APPLICATION_PREFIX_COUPLING, q.JOINT_BUDGET,
                 q.FINAL_BYTE_CHOICE_COUPLING,
                 q.NATIVE_LAST_RESPONSE_BYTE,
                 q.NATIVE_PARTIAL_HANDSHAKE_STOP, q.SECOND_FLIGHT_INGRESS,
                 q.READY_POLICY_COST,
                 q.SNOW_LAST_RESPONSE_BYTE,
                 q.PARTIAL_SESSION_CANCELLATION,
                 q.READY_DELIVERY_SCHEDULER,
                 q.QUEUED_AUTHENTICATION_VERDICT,
                 q.STREAMING_FIFO_SCHEDULER,
                 q.QUEUED_NATIVE_ACCESS,
                 q.BLOCKED_CLIENT_PACKET_REPLAY,
                 q.CLIENT_BODY_STOP_OBSERVER,
                 q.BLOCKED_CLIENT_CONTINUATIONS,
                 q.OVERLAPPING_PACKET_ARBITER, q.STOPPED_PUBLIC_OBSERVER,
                 q.NATIVE_OVERLAP_PROJECTION,
                 q.MULTIROUND_AUTHENTICATION_COVERAGE,
                 q.TWO_CLIENT_ACCESS_OBSERVATION,
                 q.ONLINE_AUTHENTICATION_COVERAGE,
                 q.CLIENT_ACCESS_MONITOR,
                 q.PENDING_PACKET_ACTIVATIONS,
                 q.OPTIMAL_AUTHENTICATION_COVERAGE,
                 q.NATIVE_SERVICE_RECORD_SITES, q.ACCEPTED_REQUEST, q.SERVICE_RECEIPT,
                 q.PAUSED_NATIVE_CLIENT,
                 q.NATIVE_CLIENT_PROVIDER_PREFIXES,
                 q.AUTHENTICATION_COVERAGE,
                 q.SERVICE_REQUEST_OPEN_PREFIX,
                 q.PACKET_SCHEDULER_RESOURCES,
                 q.NATIVE_CLIENT_RECORD_SITES, q.CLIENT_APPLICATION_VERDICT,
                 q.NATIVE_PACKET_EVENTS, q.PAIRED_PEERS,
                 q.SOURCE_RECORD_INTEGRITY,
                 q.APPLICATION_AUTH_BOUND,
                 q.PACKET_AUTH_ORIGIN,
                 q.ACTIVE_RECORD_EXCHANGE,
                 q.CAUSAL_RECORD_AUTH,
                 q.PACKET_AUTH_COST, q.PACKET_MATH, q.LENGTH_DUMMY, q.QUERY_DRIVER,
                 q.RELAYED_HANDLER_OUTPUT,
                 q.INTERRUPTED_CLIENT_EXCHANGE,
                 q.INTERRUPTED_SERVICE_RESPONSE,
                 q.RECEIPT_INTERRUPTION_REPLAY, q.QWEN, q.APPLICATION,
                 q.MULTIPLEXED_RELAY,
                 q.OWNED_NOISE_EXCHANGE,
                 q.DUPLEX_TRAFFIC_KEYS, q.CLIENT_REQUEST_SEAL, q.CLIENT_RESPONSE_OPEN, q.COMPLETE_OPEN, q.TRANSPORT, q.SOURCE_TRANSPORT_HANDOFF, q.CLIENT_HANDOFF, q.SERVICE_HANDOFF,
                 q.OWNED_DUPLEX_SESSION,
                 q.MONITORED_CLIENT_SESSION,
                 q.DUPLEX_RESPONSE,
                 q.MONITORED_SESSION_OWNER, q.MONITORED_SIGNING_CALLBACK, q.SIGNING_KEY_IDENTITY, q.RECEIPT_OWNER_SIGNING,
                 q.ATTESTED_SESSION, q.SESSION_BUILD, q.SESSION_FRAMES, q.OBSERVED_CLIENT, q.CLOCK_WINDOW, q.CLIENT_APPROVAL,
                 q.OFFER_WIRE, q.NATIVE_RELAY, q.HISTORICAL_OFFER, q.PAIRED_MODEL)
        evidence = {path: json.loads((gate.ROOT / path).read_bytes()) for path in paths}
        native = evidence[q.OBSERVED_CLIENT]
        for profile in ('original', 'framed'):
            details = q.selected_profile(profile)
            def check():
                return q.selected_client_session(profile, details['service_sha256'], details['client_sha256'], evidence)
            selected = check()
            from exercise_reference_releases import proof_fields
            prefix = selected['returned_prefix_observer']
            indexed = [(ptr, digest) for ptr, digest in proof_fields(selected)
                       if digest == q.RECEIPTS[q.RETURNED_PREFIX_OBSERVER]]
            self.assertEqual(indexed, [('/returned_prefix_observer/proof_sha256', q.RECEIPTS[q.RETURNED_PREFIX_OBSERVER])])
            self.assertEqual(prefix['service_sha256'], details['service_sha256'])
            self.assertEqual(prefix['client_sha256'], details['client_sha256'])
            self.assertEqual(prefix['latch_widths'], [0, 1, 2, 3, 4])
            self.assertEqual(prefix['pending_inside_actual_raw'], 28)
            self.assertIsNone(prefix['deployment_probability'])
            actual = selected['issued_execution_history']
            self.assertEqual(actual['unknown_vote_interval'], [0, 1])
            self.assertEqual(actual['mixed_fixture']['unmatched_weight'], 1)
            self.assertIsNone(actual['deployment_population'])
            scoped = selected['stopped_entropy_application']
            self.assertEqual(scoped['example_final_vote_interval'], [31,39])
            self.assertIsNone(scoped['production_epsilon'])
            refinement = selected['joint_workload_refinement']
            self.assertEqual(refinement['fixture_outer_edge_weight'], 5)
            self.assertIsNone(refinement['production_epsilon'])
            interleaved = selected['interleaved_issued_application']
            self.assertEqual(interleaved['marginal_counterexample']['joint_equal_votes'], [2, 0])
            self.assertTrue(interleaved['scope']['requires_genuine_partial_effects_and_population_marginals'])
            self.assertIsNone(interleaved['scope']['native_scheduler_or_socket_law'])
            causal_issued = selected['causal_issued_application']
            self.assertTrue(causal_issued['scope']['client_flush_failure_implies_no_private_delivery'])
            self.assertIsNone(causal_issued['scope']['v1_demand_timing_match'])
            stopped_private = selected['stopped_private_receipt_header']
            self.assertFalse(stopped_private['scope']['private_length_or_verdict_sent_as_signal'])
            self.assertEqual(stopped_private['vectors']['two_equal_marginals_possible_intersections'], [1, 0])
            header_view = selected['request_header_source_view']
            self.assertEqual(header_view['vectors']['single_release_best_hits_by_cut'], [8192, 8192, 8192, 256, 1])
            self.assertIsNone(header_view['scope']['universal_prior_traffic_length_event'])
            deferred = selected['causal_ideal_submission']
            self.assertTrue(deferred['scope']['callback_supplied_after_authenticated_request'])
            self.assertEqual(deferred['wire_fixture']['sessions'], 26)
            self.assertIsNone(deferred['scope']['selected_trusted_client_allocation_publicly_visible'])
            fork = selected['single_challenge_fork']
            self.assertEqual(fork['scope']['original_honest_attempts'], 1)
            self.assertEqual(fork['scope']['ordered_pair_denominator'], 'W*D^2')
            self.assertIsNone(fork['scope']['all_permitted_simulators_covered'])

            queue = selected['native_request_queue']
            self.assertEqual(queue['native_runs'], 30)
            self.assertEqual(queue['last_bucket_from_wire_bytes'], 16388)
            self.assertFalse(queue['scope']['relay_observes_client_send_completion'])

            temporal = selected['native_attestation_time']
            self.assertEqual(temporal['historical_temporal_window'], [1680004557, 1680004860])
            self.assertEqual((temporal['future_ms_inclusive'], temporal['past_ms_inclusive']), (30000, 300000))
            self.assertEqual(temporal['historical_path_seconds_per_cpu'], 34)
            self.assertEqual(temporal['historical_service_document_result'], 'Document')
            self.assertIsNone(temporal['scope']['truth_of_UTC'])

            realtime = selected['native_approval_clock']
            self.assertEqual(realtime['realtime_clock_id'], 0)
            self.assertEqual(realtime['approval_seconds_register'], 'X25')
            self.assertEqual(realtime['window_forwarding_positions_checked'], 54946)
            self.assertFalse(realtime['fallback_status_checked_by_musl'])
            self.assertIsNone(realtime['scope']['kernel_or_vdso_time_truth'])

            self.assertEqual(selected['native_encoder_access']['native_runs'], 40)
            self.assertEqual(selected['client_buffer_lifetime']['maximum_declared_owner_bytes'], 155693)
            self.assertEqual(selected['native_client_buffer_wipe']['closed_hol_theorems'], 16)
            self.assertEqual(selected['cancelled_client_response_wipe']['scope']['exact_initialized_record_length'], 10)
            self.assertEqual(selected['encoder_header_resolution']['summary']['4096']['full_hits'], [3,3])
            root_decision = selected['native_reference_approval']
            self.assertEqual(root_decision['checked_root_bytes'], 533)
            self.assertEqual(root_decision['observed_cpus'], ['cortex-a53', 'max'])
            self.assertFalse(root_decision['scope']['successful_native_approval'])

            marginals = selected['approval_game_marginals']
            self.assertEqual(marginals['proof_sha256'], q.RECEIPTS[q.APPROVAL_GAME_MARGINALS])
            self.assertEqual(marginals['calculations']['hypothetical']['advantage_floor'], '4/15')
            reuse = selected['approval_statement_reuse']
            self.assertEqual(reuse['proof_sha256'], q.RECEIPTS[q.APPROVAL_STATEMENT_REUSE])
            self.assertEqual(reuse['signing_slots']['parent_sha256'], reuse['proof_sha256'])
            self.assertEqual(reuse['signing_slots']['proof_sha256'], q.RECEIPTS[q.APPROVAL_SIGNING_SLOTS])
            guest = selected['guest_vsock_dequeue']
            self.assertEqual(guest['kernel_sha256'], evidence[q.GUEST_WORKER_EXIT_MM]['kernel_sha256'])
            self.assertEqual(guest['service_sha256'], details['service_sha256'])
            self.assertFalse(guest['client_tcp_kernel_covered'])
            tcp = selected['committed_tcp_reader']
            self.assertEqual(tcp['service_sha256'], details['service_sha256'])
            self.assertEqual(tcp['per_cpu']['native_returns'], 108)
            self.assertEqual(tcp['transport'], 'IPv4 loopback TCP')
            self.assertFalse(tcp['partial_guest_buffers_observed'])
            self.assertIsNone(tcp['production_probability'])

            reader_schedule = selected['stopped_reader_schedule_loss']
            self.assertEqual(reader_schedule['selected_service_sha256'], details['service_sha256'])
            self.assertEqual(reader_schedule['common_client_sha256'], details['client_sha256'])
            self.assertEqual(reader_schedule['middle_terms'], 1)
            self.assertIsNone(reader_schedule['deployment_schedule_probability'])
            bounded_cut = selected['stopped_ring_schedule']
            self.assertEqual(bounded_cut['selected_service_sha256'], details['service_sha256'])
            self.assertEqual(bounded_cut['common_client_sha256'], details['client_sha256'])
            self.assertTrue(bounded_cut['both_first_discrepancy_counts_preserved'])
            self.assertIsNone(bounded_cut['deployment_probability'])
            emitted = selected['generated_responder_commit']
            self.assertEqual(emitted['selected_service_sha256'], details['service_sha256'])
            self.assertEqual(emitted['common_client_sha256'], details['client_sha256'])
            self.assertEqual(emitted['fixture_mismatch_tickets'], [7,12])
            self.assertIsNone(emitted['production_key_law'])
            total_setup=selected['total_responder_enrollment']
            self.assertEqual(total_setup['selected_service_sha256'], details['service_sha256'])
            self.assertEqual(total_setup['common_client_sha256'], details['client_sha256'])
            self.assertFalse(total_setup['positive_rank_refusal'])
            self.assertEqual(total_setup['simulator_rank_bits'],128)
            feedback=selected['feedback_responder_reader']
            self.assertEqual(feedback['selected_service_sha256'], details['service_sha256'])
            self.assertEqual(feedback['common_client_sha256'], details['client_sha256'])
            self.assertEqual(feedback['conditional_model_comparisons'],424)
            self.assertTrue(feedback['aligned_window_law_required'])
            self.assertEqual(check(), details['same_client_session'])
            self.assertEqual(check()['authenticated_reference_suffix_payload_bytes'], [48, 48, 47, 36, 32])
            self.assertFalse(check()['historical_service_claims_accepted'])
            build = check()['client_build']
            self.assertEqual(build['selected_elf_sha256'], details['client_sha256'])
            self.assertEqual(build['common_mir_bodies'], 23)
            self.assertEqual(len(build['linked_function_bytes']), 6)
            for target, field, bad, message in [
                (evidence[q.MONITORED_SESSION_OWNER], 'caller_supplied_check_positions', True, 'monitored session owner'),
                (evidence[q.DUPLEX_RESPONSE], 'requires_directional_noise_agreement', False, 'duplex application proof'),
                (evidence[q.MONITORED_CLIENT_SESSION], 'production_issuer_law_proved', True, 'monitored client session'),
                (evidence[q.OWNED_DUPLEX_SESSION], 'approval_snapshot_after_success_before_first_noise_write', False, 'owned duplex session'),
                (evidence[q.DUPLEX_TRAFFIC_KEYS], 'application', {**evidence[q.DUPLEX_TRAFFIC_KEYS]['application'], 'unconditional_key_agreement': True}, 'duplex traffic proof'),
                (evidence[q.OWNED_NOISE_EXCHANGE], 'issuer_decision_snapshot_retained', False, 'owned Noise exchange'),
                (evidence[q.MULTIPLEXED_RELAY], 'requires_correct_connection_association', False, 'multiplexed relay'),
                (evidence[q.RECEIPT_INTERRUPTION_REPLAY], 'platform', 'arm64-nitro', 'interrupted model replay'),
                (evidence[q.INTERRUPTED_SERVICE_RESPONSE], 'reference_projection_is_actual_receipt_delivery', True, 'returning service'),
                (evidence[q.INTERRUPTED_CLIENT_EXCHANGE], 'requires_service_success', True, 'interrupted exchange'),
                (evidence[q.RELAYED_HANDLER_OUTPUT], 'service_event_count_premise', True, 'relayed handler output'),
                (evidence[q.PACKET_AUTH_COST], 'game_sha256', '0' * 64, 'packet authentication price'),
                (evidence[q.CAUSAL_RECORD_AUTH], 'projected_requests_include_recorded_replies', True, 'causal record authentication'),
                (evidence[q.ACTIVE_RECORD_EXCHANGE], 'fifo_relay_required', True, 'active record exchange'),
                (evidence[q.PACKET_AUTH_ORIGIN], 'whole_run_ordered', True, 'packet authentication origin'),
                (evidence[q.APPLICATION_AUTH_BOUND], 'full_game_weight_for_both_queries', False, 'application authentication bound'),
                (evidence[q.SOURCE_RECORD_INTEGRITY], 'uniform_or_secret_keys_assumed', True, 'source record integrity'),
                (evidence[q.NATIVE_PACKET_EVENTS], 'complete_native_interleaving_measured', True, 'native packet events'),
                (evidence[q.NATIVE_CLIENT_RECORD_SITES], 'requires_live_admission_and_history_completeness', False, 'native client record sites'),
                (evidence[q.PACKET_SCHEDULER_RESOURCES], 'charged_ports', [], 'packet scheduler resources'),
                (evidence[q.SERVICE_REQUEST_OPEN_PREFIX], 'requires_response_emission', True, 'service request opening'),
                (evidence[q.AUTHENTICATION_COVERAGE]['scope'], 'directional_cost_weight', 'V', 'partial authentication coverage'),
                (evidence[q.NATIVE_CLIENT_PROVIDER_PREFIXES]['scope'], 'finite_prefix', False, 'native provider prefixes'),
                (evidence[q.PAUSED_NATIVE_CLIENT], 'peer_gated_runs', 0, 'paused native client'),
                (evidence[q.NATIVE_SERVICE_RECORD_SITES], 'completed_model_inference_in_this_replay', True, 'native service record sites'),
                (evidence[q.OPTIMAL_AUTHENTICATION_COVERAGE], 'population_or_cryptographic_assumptions_discharged', True, 'optimal authentication coverage'),
                (evidence[q.PENDING_PACKET_ACTIVATIONS], 'actual_backend_calls', [], 'pending packet activations'),
                (evidence[q.CLIENT_ACCESS_MONITOR]['scope'], 'deployed_observer_qualified', True, 'client access monitor'),
                (evidence[q.ONLINE_AUTHENTICATION_COVERAGE], 'new_deployment_assumptions_discharged', True, 'online authentication coverage'),
                (evidence[q.TWO_CLIENT_ACCESS_OBSERVATION]['scope'], 'fresh_nitro_approval', True, 'two-client access observation'),
                (evidence[q.MULTIROUND_AUTHENTICATION_COVERAGE]['scope'], 'uniform_deployment_bound', True, 'multiround authentication coverage'),
                (evidence[q.NATIVE_OVERLAP_PROJECTION]['scope'], 'security_advantage_derived', True, 'native overlap projection'),
                (evidence[q.OVERLAPPING_PACKET_ARBITER]['scope'], 'unconditional_commutation', True, 'overlapping packet arbiter'),
                (evidence[q.BLOCKED_CLIENT_CONTINUATIONS]['scope'], 'continuation_after_other_exit', False, 'blocked client continuation'),
                (evidence[q.CLIENT_BODY_STOP_OBSERVER]['scope'], 'new_site', '0x3842c8', 'response-body stop observer'),
                (evidence[q.BLOCKED_CLIENT_PACKET_REPLAY]['scope'], 'all_cuts_validated_before_any_suffix', False, 'blocked Snow replay'),
                (evidence[q.QUEUED_NATIVE_ACCESS]['scope'], 'native_operand_or_result_identification_from_access_word', True, 'queued native access'),
                (evidence[q.STREAMING_FIFO_SCHEDULER]['host_vectors'], 'matches_archived_delivery_order', True, 'streaming FIFO scheduler'),
                (evidence[q.QUEUED_AUTHENTICATION_VERDICT]['live']['continuations']['corrupt'], 'own_actual_open', [], 'queued authentication verdict'),
                (evidence[q.QUEUED_AUTHENTICATION_VERDICT]['scope'], 'arbitrary_silent_implies_authentication_failure', True, 'queued authentication verdict'),
                (evidence[q.READY_DELIVERY_SCHEDULER], 'game_sha256', '', 'ready delivery scheduler'),
                (evidence[q.READY_DELIVERY_SCHEDULER]['host_vectors'], 'policy_reply_lanes', [1, 0], 'ready delivery scheduler'),
                (evidence[q.READY_DELIVERY_SCHEDULER]['host_vectors']['profiles']['max'], 'wires', [], 'ready delivery scheduler'),
                (evidence[q.READY_DELIVERY_SCHEDULER]['host_vectors']['contrasts'], 'blocked_reply_lanes', [0, 1], 'ready delivery scheduler'),
                (evidence[q.READY_DELIVERY_SCHEDULER]['scope'], 'native_hidden_service_order', [1, 0], 'ready delivery scheduler'),
                (evidence[q.READY_DELIVERY_SCHEDULER]['scope'], 'production_probability', 1, 'ready delivery scheduler'),
                (evidence[q.PARTIAL_SESSION_CANCELLATION], 'game_sha256', '', 'partial session cancellation'),
                (evidence[q.PARTIAL_SESSION_CANCELLATION]['runtime'], 'new_stopped_owner_calls', 1, 'partial session cancellation'),
                (evidence[q.PARTIAL_SESSION_CANCELLATION]['runtime'], 'foreign_initiator_finishes', 0, 'partial session cancellation'),
                (evidence[q.PARTIAL_SESSION_CANCELLATION]['scope'], 'quota_requires_served_operation', False, 'partial session cancellation'),
                (evidence[q.PARTIAL_SESSION_CANCELLATION]['scope'], 'physical_socket_or_process_cleanup', True, 'partial session cancellation'),
                (evidence[q.PARTIAL_SESSION_CANCELLATION]['scope'], 'production_probability', 1, 'partial session cancellation'),
                (evidence[q.SNOW_LAST_RESPONSE_BYTE], 'source_game_sha256', '', 'last response byte'),
                (evidence[q.SNOW_LAST_RESPONSE_BYTE], 'verdict_codes', 'R'*256+'E', 'last response byte'),
                (evidence[q.SNOW_LAST_RESPONSE_BYTE]['class_rows']['eof'], 'response_opens', 1, 'last response byte'),
                (evidence[q.SNOW_LAST_RESPONSE_BYTE]['class_rows']['accept'], 'receipt_wire_hex', '', 'last response byte'),
                (evidence[q.SNOW_LAST_RESPONSE_BYTE]['scope'], 'native_future_word_input', True, 'last response byte'),
                (evidence[q.SNOW_LAST_RESPONSE_BYTE]['scope'], 'production_probability', 1, 'last response byte'),
                (evidence[q.READY_POLICY_COST], 'parent_sha256', {}, 'ready policy cost'),
                (evidence[q.READY_POLICY_COST]['bounds'], 'decision_owner_reads_upper', 'D', 'ready policy cost'),
                (evidence[q.READY_POLICY_COST]['host_vectors']['runs'][2], 'refused_scans', 0, 'ready policy cost'),
                (evidence[q.READY_POLICY_COST]['scope'], 'allocator_copy_bytes', 0, 'ready policy cost'),
                (evidence[q.NATIVE_PARTIAL_HANDSHAKE_STOP], 'client_sha256', '', 'native partial handshake stop'),
                (evidence[q.NATIVE_PARTIAL_HANDSHAKE_STOP]['scope'], 'ordinary_nonreentrant_cleanup_required', False, 'native partial handshake stop'),
                (evidence[q.NATIVE_PARTIAL_HANDSHAKE_STOP]['scope'], 'production_probability', 1, 'native partial handshake stop'),
                (evidence[q.NATIVE_PARTIAL_HANDSHAKE_STOP]['symbolic']['main_cleanup'], 'reachable_request_or_release', True, 'native partial handshake stop'),
                (evidence[q.NATIVE_PARTIAL_HANDSHAKE_STOP]['cuts']['profiles']['max'], 'proper_offsets', [51], 'native partial handshake stop'),
                (evidence[q.NATIVE_PARTIAL_HANDSHAKE_STOP]['cuts']['profiles']['cortex-a53'], 'after_EOF_addressed_calls', 1, 'native partial handshake stop'),
                (evidence[q.NATIVE_LAST_RESPONSE_BYTE]['scope'], 'fresh_socket_runs', 514, 'native last response byte'),
                (evidence[q.NATIVE_LAST_RESPONSE_BYTE], 'accepted_last_byte', 85, 'native last response byte'),
                (evidence[q.NATIVE_LAST_RESPONSE_BYTE]['profiles']['max']['class_rows']['reject'], 'response_opens', 0, 'native last response byte'),
                (evidence[q.NATIVE_LAST_RESPONSE_BYTE]['profiles']['max']['class_rows']['eof'], 'receipt_bytes', 36, 'native last response byte'),
                (evidence[q.NATIVE_LAST_RESPONSE_BYTE]['profiles']['cortex-a53'], 'expanded_rows_sha256', '0'*64, 'native last response byte'),
                (evidence[q.FINAL_BYTE_CHOICE_COUPLING]['scope'], 'prefix_supplied', False, 'final-byte choice coupling'),
                (evidence[q.FINAL_BYTE_CHOICE_COUPLING]['profiles']['max'], 'compared_rows', 256, 'final-byte choice coupling'),
                (evidence[q.APPLICATION_PREFIX_COUPLING]['scope'], 'same_environment_and_host_on_positive_tickets', False, 'application prefix coupling'),
                (evidence[q.APPLICATION_PREFIX_COUPLING]['scope'], 'costs', [], 'application prefix coupling'),
                (evidence[q.APPLICATION_PREFIX_COUPLING]['scope'], 'middle_epsilon_instantiated_from_scheduler_game', True, 'application prefix coupling'),
                (evidence[q.APPLICATION_PREFIX_COUPLING]['scope'], 'deployed_kernel_law', True, 'application prefix coupling'),
                (evidence[q.APPLICATION_PREFIX_COUPLING]['fixture'], 'eligible_child_survivors', 4, 'application prefix coupling'),
                (evidence[q.FINAL_BYTE_PREFIX_CREDIT]['scope'], 'fixed_seed_prefix_residual', 1, 'final-byte prefix credit'),
                (evidence[q.FINAL_BYTE_PREFIX_CREDIT]['scope'], 'full_credit_for_arbitrary_mixed_attachment', True, 'final-byte prefix credit'),
                (evidence[q.FINAL_BYTE_PREFIX_CREDIT]['scope'], 'deployment_trial_marginals_established', True, 'final-byte prefix credit'),
                (evidence[q.FINAL_BYTE_PREFIX_CREDIT]['profiles']['max'], 'never_stop_active_exhaustion', 0, 'final-byte prefix credit'),
                (evidence[q.FINAL_BYTE_PREFIX_CREDIT]['scope'], 'terminal_visible_only_at_completion', False, 'final-byte prefix credit'),
                (evidence[q.RECEIVED_BYTE_RECEIPT_BUDGET]['scope'], 'header_bytes_plus_body_bytes', 'sender writes', 'received byte receipt budget'),
                (evidence[q.RECEIVED_BYTE_RECEIPT_BUDGET]['scope'], 'global_delivery_budget_or_native_time', 72, 'received byte receipt budget'),
                (evidence[q.RECEIVED_BYTE_RECEIPT_BUDGET]['executable']['profiles']['max']['eof_after_header'], 'hash_input_bytes', 63, 'received byte receipt budget'),
                (evidence[q.METERED_RECEIPT_BANK]['executable']['final'], 'hash_input_bytes', 61527, 'metered receipt bank'),
                (evidence[q.METERED_RECEIPT_BANK]['scope'], 'registration_cap_and_consumed_body_budget_required', False, 'metered receipt bank'),
                (evidence[q.METERED_RECEIPT_BANK]['sha256_padding'], 'max_blocks', 960, 'metered receipt bank'),
                (evidence[q.PUBLIC_RESPONSE_RECEIPT]['scope'], 'first_possible_digest_octet', 4, 'public response receipt'),
                (evidence[q.PUBLIC_RESPONSE_RECEIPT]['scope'], 'requires_public_attempt_and_transfer_cut', False, 'public response receipt'),
                (evidence[q.PUBLIC_RESPONSE_RECEIPT]['runtime']['profiles']['max']['after_header'], 'digest_calls', 0, 'public response receipt'),
                (evidence[q.PAIRED_SOCKET_PREFIX_PROJECTION]['scope'], 'sibling_fionread_after_four_receipt_bytes', 36, 'paired socket prefix projection'),
                (evidence[q.PAIRED_SOCKET_PREFIX_PROJECTION]['profiles']['max']['after_header'], 'observed_receipt_completed_at', [87, 54], 'paired socket prefix projection'),
                (evidence[q.PAIRED_SOCKET_PREFIX_PROJECTION]['scope'], 'per_lane_eof_is_pair_terminal', True, 'paired socket prefix projection'),
                (evidence[q.PAIRED_SOCKET_PREFIX_PROJECTION]['scope'], 'production_probability', 1.0, 'paired socket prefix projection'),
                (evidence[q.BRANCHING_PREFIX_RESERVATION]['scope'], 'measured_deployment_weights', True, 'branching prefix reservation'),
                (evidence[q.BRANCHING_PREFIX_RESERVATION]['scope'], 'requires_matching_next_laws_on_live_prefixes', False, 'branching prefix reservation'),
                (evidence[q.BRANCHING_PREFIX_RESERVATION]['scope'], 'whole_subtree_refinement', 'F*m=b*R', 'branching prefix reservation'),
                (evidence[q.BRANCHING_PREFIX_RESERVATION]['scope'], 'application_cost', ['two middle epsilons'], 'branching prefix reservation'),
                (evidence[q.BRANCHING_PREFIX_RESERVATION]['profiles']['max'], 'whole_experiment_authentic_share', '1/6', 'branching prefix reservation'),
                (evidence[q.BRANCHING_PREFIX_RESERVATION]['profiles']['cortex-a53'], 'early_stop_rule_terminal_exhausted', [3,3,0], 'branching prefix reservation'),
                (evidence[q.PAIRED_RECEIPT_POLICY_LAW]['scope'], 'first_distinct_operation', 16, 'paired receipt policy law'),
                (evidence[q.PAIRED_RECEIPT_POLICY_LAW]['scope'], 'policies_selected_before_trial_but_hidden_from_socket_observer', False, 'paired receipt policy law'),
                (evidence[q.PAIRED_RECEIPT_POLICY_LAW]['lab_example'], 'premature_announcement_at_first_event', [0,0], 'paired receipt policy law'),
                (evidence[q.PAIRED_RECEIPT_POLICY_LAW]['lab_example'], 'live_gap_reduced', [0,1], 'paired receipt policy law'),
                (evidence[q.PAIRED_RECEIPT_POLICY_LAW]['scope'], 'production_probability', 1.0, 'paired receipt policy law'),
                (evidence[q.STOPPED_ISSUER_HANDOFF], 'parents_sha256', {}, 'stopped issuer handoff'),
                (evidence[q.STOPPED_ISSUER_HANDOFF]['finite_cases']['same_logs_different_sealed_state'],
                 'protected', 0, 'stopped issuer handoff'),
                (evidence[q.STOPPED_ISSUER_HANDOFF]['identities'], 'actual',
                 'claims + responses', 'stopped issuer handoff'),
                (evidence[q.STOPPED_ISSUER_HANDOFF]['scope'], 'aws_authorization', True, 'stopped issuer handoff'),
                (evidence[q.ONLINE_APPLICATION_PREFIX_DRIVER]['scope'], 'local_integer_cells_required', False, 'online prefix driver'),
                (evidence[q.ONLINE_APPLICATION_PREFIX_DRIVER]['scope'], 'uniform_rank_independent_of_tapes', False, 'online prefix driver'),
                (evidence[q.ONLINE_APPLICATION_PREFIX_DRIVER]['scope'], 'native_elapsed_time_bound', 1, 'online prefix driver'),
                (evidence[q.ONLINE_APPLICATION_PREFIX_DRIVER]['scope'], 'horizon_is_terminal', True, 'online prefix driver'),
                (evidence[q.ONLINE_APPLICATION_PREFIX_DRIVER]['profiles']['max'], 'u32_rejected', 0, 'online prefix driver'),
                (evidence[q.ONLINE_APPLICATION_PREFIX_DRIVER]['profiles']['cortex-a53'], 'weights', [5,3,2], 'online prefix driver'),
                (evidence[q.ISSUER_PACKET_APPLICATION], 'parents_sha256', {}, 'issuer packet application'),
                (evidence[q.ISSUER_PACKET_APPLICATION], 'selected_game_sha256', '0'*64, 'issuer packet application'),
                (evidence[q.ISSUER_PACKET_APPLICATION]['scope'], 'excess', 'dL + epsilon + dR', 'issuer packet application'),
                (evidence[q.ISSUER_PACKET_APPLICATION]['scope'], 'cv_assignments_instantiated', True, 'issuer packet application'),
                (evidence[q.SHARED_ONLINE_APPLICATION_DRIVER]['scope'], 'per_arm_denominator', 'A*W', 'shared online application driver'),
                (evidence[q.SHARED_ONLINE_APPLICATION_DRIVER]['scope'], 'hidden_functionality_simulated', True, 'shared online application driver'),
                (evidence[q.SHARED_ONLINE_APPLICATION_DRIVER]['scope'], 'deployment_probability', 0, 'shared online application driver'),
                (evidence[q.SHARED_ONLINE_APPLICATION_DRIVER]['compiled_examples'], 'first_rejection', 0, 'shared online application driver'),
                (evidence[q.NATIVE_CONDITIONED_PREFIX]['roles']['framed'], 'service_sha256', evidence[q.NATIVE_RELAY]['native_image_sha256']['service_sha256']['original'], 'native conditioned prefix'),
                (evidence[q.NATIVE_CONDITIONED_PREFIX]['roles']['original'], 'client_sha256', '', 'native conditioned prefix'),
                (evidence[q.NATIVE_CONDITIONED_PREFIX]['measured'], 'full_byte_shared_events_short_vs_answer', 77, 'native conditioned prefix'),
                (evidence[q.NATIVE_CONDITIONED_PREFIX]['measured']['next_event'], 'source', 'original/client', 'native conditioned prefix'),
                (evidence[q.NATIVE_CONDITIONED_PREFIX]['scope'], 'profiles_are_security_game_arms', True, 'native conditioned prefix'),
                (evidence[q.NATIVE_CONDITIONED_PREFIX]['scope'], 'conditional_on_same_run_prefix', False, 'native conditioned prefix'),
                (evidence[q.NATIVE_CONDITIONED_PREFIX]['scope'], 'deployment_execution_law', True, 'native conditioned prefix'),
                (evidence[q.ENTROPY_KEY_HAZARDS]['scope'], 'physical_entropy', True, 'entropy/key'),
                (evidence[q.ENTROPY_KEY_HAZARDS]['public_examples'][profile]['paired']['first'], 'repeated_key', 0, 'entropy/key'),
                (evidence[q.ENTROPY_KEY_HAZARDS]['source_publications']['modern refusal'], 'publication', True, 'entropy/key'),
                (evidence[q.ENTROPY_KEY_HAZARDS]['public_setter_runs'][profile], 'elf_sha256', '0'*64, 'entropy/key'),
                (evidence[q.ENTROPY_KEY_HAZARDS]['parents_sha256'], q.P384_CTR_DEVICE_FALLBACK, '', 'entropy/key'),
                (evidence[q.STOPPED_ENTROPY_APPLICATION]['profiles'][profile]['pricing'], 'new_union_tickets', 22, 'stopped entropy application'),
                (evidence[q.STOPPED_ENTROPY_APPLICATION]['profiles'][profile]['excluded_duplicate_policy'], 'paid_after_prior_losses', 29, 'stopped entropy application'),
                (evidence[q.STOPPED_ENTROPY_APPLICATION]['scope'], 'production_epsilon', 0, 'stopped entropy application'),
                (evidence[q.JOINT_WORKLOAD_REFINEMENT]['profiles'][profile], 'independent_target_weight', 16, 'joint workload refinement'),
                (evidence[q.JOINT_WORKLOAD_REFINEMENT]['profiles'][profile]['strata'], 'matched/refused', 0, 'joint workload refinement'),
                (evidence[q.JOINT_WORKLOAD_REFINEMENT]['scope'], 'production_epsilon', 0, 'joint workload refinement'),
                (evidence[q.RELEASE_WORKLOAD_ESTIMATE]['formal']['ordinary_packet_port'], 'first_refusal_weights', [0,0], 'workload'),
                (evidence[q.RELEASE_WORKLOAD_ESTIMATE]['examples']['profiles'][profile]['signed_multiplicities'], 'dh_extract_units', 0, 'workload'),
                (evidence[q.RELEASE_WORKLOAD_ESTIMATE], 'registry_event_added_to_application', True, 'workload'),
                (evidence[q.PACKET_ODH_EXTRACT]['pricing']['row']['expand'][4], 'side_dh_evaluations', 3, 'DH-Extract'),
                (evidence[q.PACKET_ODH_EXTRACT]['pricing']['row']['extract'], 'full_related_queries', 0, 'DH-Extract'),
                (evidence[q.PACKET_ODH_EXTRACT]['scope'], 'actual_dh_extract_upper', 0, 'DH-Extract'),
                (evidence[q.HASH_COLLISION]['pricing']['rows'][0], 'weight', 1, 'hash collision'),
                (evidence[q.HASH_COLLISION]['pricing']['prf_odh'], 'local_queries', [4, 4], 'hash collision'),
                (evidence[q.HASH_COLLISION]['scope'], 'real_fixed_compression_upper', 0, 'hash collision'),
                (evidence[q.HKDF_PRF]['pricing']['rows'][5]['tests'][1], 'challenge_queries', 1, 'HKDF PRF'),
                (evidence[q.HKDF_PRF]['pricing'], 'expand_tester_weight', 26, 'HKDF PRF'),
                (evidence[q.HKDF_PRF]['scope'], 'real_hmac_advantage', 0, 'HKDF PRF'),
                (evidence[q.TRAFFIC_PRIVACY]['pricing']['rows'][0]['generic_test_work'], 'full_block_queries', 257, 'traffic privacy'),
                (evidence[q.TRAFFIC_PRIVACY]['pricing'], 'four_privacy_tester_weight', 8, 'traffic privacy'),
                (evidence[q.TRAFFIC_PRIVACY]['scope'], 'real_privacy_certified_by_default', True, 'traffic privacy'),
                (evidence[q.EMPTY_HANDSHAKE_PRIVACY]['cv']['selected']['37'], 'queries_per_key', 2, 'empty handshake privacy'),
                (evidence[q.EMPTY_HANDSHAKE_PRIVACY]['pricing'], 'unpriced_remaining_weight', 94, 'empty handshake privacy'),
                (evidence[q.EMPTY_HANDSHAKE_PRIVACY]['scope'], 'deployment_estimate', 0, 'empty handshake privacy'),
                (evidence[q.PACKET_PRIMITIVE_CERTIFICATES]['example']['nine'][5], 'through_queries', 258, 'packet primitive certificates'),
                (evidence[q.PACKET_PRIMITIVE_CERTIFICATES]['example']['nine_only'], 'missing_coefficient', 83, 'packet primitive certificates'),
                (evidence[q.PACKET_PRIMITIVE_CERTIFICATES]['scope'], 'deployment_rates', 0, 'packet primitive certificates'),
                (evidence[q.PACKET_EXPOSED_TESTER_WORK]['worked']['source_sized']['weighted_coordinate_caps'], 'mac', 39047, 'exposed tester work'),
                (evidence[q.PACKET_EXPOSED_TESTER_WORK]['worked']['source_sized']['rows'][1]['signed_time'], 'argument', 'time_17', 'exposed tester work'),
                (evidence[q.PACKET_EXPOSED_TESTER_WORK]['scope'], 'timing_rate_certificate', 0, 'exposed tester work'),
                (evidence[q.PACKET_UNIFORM_SIZE_GUARD]['ranges'], 'response_send', [10, 61451], 'uniform packet size guard'),
                (evidence[q.PACKET_UNIFORM_SIZE_GUARD]['scope'], 'arbitrary_original_cut_masses', 0, 'uniform packet size guard'),
                (evidence[q.PACKET_UNIFORM_SIZE_GUARD]['fixture']['tight']['true'], 'first_cut', 0, 'uniform packet size guard'),
                (evidence[q.PACKET_EXPOSED_INTEGRITY]['worked']['rows'][0]['source_sized'], 'degree', 3, 'exposed packet integrity'),
                (evidence[q.PACKET_EXPOSED_INTEGRITY]['scope'], 'production_advantage', 0, 'exposed packet integrity'),
                (evidence[q.PACKET_EXPOSED_INTEGRITY]['worked']['totals']['provider_sized'], 'weighted_ideal_units', 156336, 'exposed packet integrity'),
                (evidence[q.PACKET_BLIND_WORK]['worked']['weighted_reduction_work'], 'mac_blocks', 15427, 'blind packet work'),
                (evidence[q.PACKET_BLIND_WORK]['scope'], 'reported_elapsed_time', 0, 'blind packet work'),
                (evidence[q.PACKET_BLIND_WORK]['cv_bindings']['24'], 'port', 'c_N_resp_recv', 'blind packet work'),
                (evidence[q.PACKET_BLIND_INTEGRITY]['worked'], 'tag_units', 12, 'blind packet integrity'),
                (evidence[q.PACKET_BLIND_INTEGRITY]['scope'], 'encrypt_queries', 1, 'blind packet integrity'),
                (evidence[q.PACKET_BLIND_INTEGRITY]['scope'], 'block_zero_prf_advantage', 0, 'blind packet integrity'),
                (evidence[q.PACKET_RESOURCE_FRONTIER], 'application_sha256', '0'*64, 'packet resource frontier'),
                (evidence[q.PACKET_RESOURCE_FRONTIER]['worked']['metered_traffic']['primitive_coefficients'],
                 'Pcoll1rand', 0, 'packet resource frontier'),
                (evidence[q.PACKET_RESOURCE_FRONTIER]['worked']['original_packet_driver'],
                 'each_hash_strict_upper', '1/84', 'packet resource frontier'),
                (evidence[q.PACKET_RESOURCE_FRONTIER]['scope'], 'production_primitive_estimates', {},
                 'packet resource frontier'),
                (evidence[q.DIRECTED_SESSION_WIRE]['scope'], 'v2_frames', 6, 'directed session wire'),
                (evidence[q.DIRECTED_SESSION_WIRE]['scope'], 'remote_service_receipt_consumption_proved', True, 'directed session wire'),
                (evidence[q.DIRECTED_SESSION_WIRE]['synthetic_seven_frames'], 'v1_reports_complete_word', True, 'directed session wire'),
                (evidence[q.OBSERVED_FULL_BYTE_DRIVER]['scope'], 'native_wire_confidentiality_assumed', True, 'full-byte observer'),
                (evidence[q.OBSERVED_FULL_BYTE_DRIVER]['scope'], 'required_correspondence', 'independent length marginal', 'full-byte observer'),
                (evidence[q.OBSERVED_FULL_BYTE_DRIVER]['scope'], 'direct_additional_numerator', 'EL+ER', 'full-byte observer'),
                (evidence[q.OBSERVED_FULL_BYTE_DRIVER]['scope'], 'middle_terms', 2, 'full-byte observer'),
                (evidence[q.OBSERVED_FULL_BYTE_DRIVER]['native_image_roles']['framed'], 'service_sha256', '', 'full-byte observer'),
                (evidence[q.OBSERVED_FULL_BYTE_DRIVER]['native_vectors']['cases']['immediate'], 'first_bad', [[0,3]], 'full-byte observer'),
                (evidence[q.OBSERVED_FULL_BYTE_DRIVER]['native_vectors']['cases']['independent_model_length_future'], 'missing', 0, 'full-byte observer'),
                (evidence[q.CANCELLED_CLIENT_RESPONSE_WIPE]['scope'], 'normal_return_of_error_helpers_required', False, 'cancelled client response wipe'),
                (evidence[q.CANCELLED_CLIENT_RESPONSE_WIPE]['linked']['direct_edges'], '0x38ab10', 0x389194, 'cancelled client response wipe'),
                (evidence[q.CANCELLED_CLIENT_RESPONSE_WIPE]['scope'], 'guard_reaches_stdout', True, 'cancelled client response wipe'),
                (evidence[q.NATIVE_CLIENT_BUFFER_WIPE]['scope'], 'inlined_protocol_cleanup', True, 'native client buffer wipe'),
                (evidence[q.NATIVE_CLIENT_BUFFER_WIPE]['linked']['direct_calls']['response_output_error'], 'target', 0x389194, 'native client buffer wipe'),
                (evidence[q.NATIVE_CLIENT_BUFFER_WIPE]['scope'], 'positive_capacity_cut', 'after deallocation', 'native client buffer wipe'),
                (evidence[q.CLIENT_BUFFER_LIFETIME]['scope'], 'cleanup_after_abrupt_stop', True, 'client buffer lifetime'),
                (evidence[q.CLIENT_BUFFER_LIFETIME]['synthetic_owner_traces']['Success/16384/61440'], 'peak_declared_owner_bytes', 155692, 'client buffer lifetime'),
                (evidence[q.CLIENT_BUFFER_LIFETIME], 'strict_obligations', 13, 'client buffer lifetime'),
                (evidence[q.NATIVE_REQUEST_QUEUE]['scope'], 'relay_observes_client_send_completion', True, 'native request queue'),
                (evidence[q.NATIVE_REQUEST_QUEUE]['cases_by_prompt_length']['224']['late'][-1], 'counts_only', '1', 'native request queue'),
                (evidence[q.NATIVE_REQUEST_QUEUE], 'runs', 15, 'native request queue'),
                (evidence[q.NATIVE_ATTESTATION_TIME]['result'], 'past_ms_inclusive', 300001, 'native attestation time'),
                (evidence[q.NATIVE_ATTESTATION_TIME]['historical'], 'combined_temporal_window', [1, 2], 'native attestation time'),
                (evidence[q.NATIVE_ATTESTATION_TIME]['scope'], 'truth_of_UTC', True, 'native attestation time'),
                (evidence[q.NATIVE_ATTESTATION_TIME]['scope'], 'signature_or_policy_implied_by_time', True, 'native attestation time'),
                (evidence[q.CLIENT_APPROVAL_CLOCK]['result'], 'clock_id', 1, 'native approval clock'),
                (evidence[q.CLIENT_APPROVAL_CLOCK]['result'], 'fallback_status_checked_by_musl', True, 'native approval clock'),
                (evidence[q.CLIENT_APPROVAL_CLOCK]['scope'], 'kernel_or_vdso_time_truth', True, 'native approval clock'),
                (evidence[q.CLIENT_APPROVAL_CLOCK]['archived_time_queries'], 'admitted_forwarding_positions', 54945, 'native approval clock'),
                (evidence[q.ENCODER_HEADER_RESOLUTION]['scope'], 'known_base_residue', False, 'encoder header resolution'),
                (evidence[q.ENCODER_HEADER_RESOLUTION]['residues']['64'][0], 'third_hits', 7478, 'encoder header resolution'),
                (evidence[q.ENCODER_HEADER_RESOLUTION], 'strict_obligations', 10, 'encoder header resolution'),
                (evidence[q.NATIVE_ENCODER_ACCESS]['scope'], 'deployed_client_view_delivered', True, 'native encoder access'),
                (evidence[q.NATIVE_ENCODER_ACCESS]['cases']['223'], 'predicted_header', '000000ff', 'native encoder access'),
                (evidence[q.NATIVE_ENCODER_ACCESS], 'sessions', 20, 'native encoder access'),
                (evidence[q.NATIVE_REFERENCE_APPROVAL]['scope'], 'live_attestation_checked', True, 'native reference approval'),
                (evidence[q.NATIVE_REFERENCE_APPROVAL]['root_guard']['result'], 'all_first_mismatch_positions', 532, 'native reference approval'),
                (evidence[q.NATIVE_REFERENCE_APPROVAL]['profiles'][profile]['cpus']['max'], 'prompt_bytes_consumed', 1, 'native reference approval'),
                (evidence[q.SINGLE_CHALLENGE_FORK], 'signing_game_model_sha256', '0' * 64, 'single challenge fork'),
                (evidence[q.SINGLE_CHALLENGE_FORK]['scope'], 'ideal_issuer_granted_by_v1', True, 'single challenge fork'),
                (evidence[q.SINGLE_CHALLENGE_FORK]['scope'], 'all_permitted_simulators_covered', True, 'single challenge fork'),
                (evidence[q.SINGLE_CHALLENGE_FORK]['examples']['mixed_denominators'], 'pair_total', 18, 'single challenge fork'),
                (evidence[q.APPROVAL_GAME_MARGINALS], 'parents_sha256', {}, 'approval game marginals'),
                (evidence[q.APPROVAL_GAME_MARGINALS], 'joint_loss_expression', '0', 'approval game marginals'),
                (evidence[q.APPROVAL_GAME_MARGINALS]['scope'], 'v1_grants_online_issuer', True, 'approval game marginals'),
                (evidence[q.APPROVAL_GAME_MARGINALS]['calculations']['hypothetical'], 'totals', [5,6,6], 'approval game marginals'),
                (evidence[q.APPROVAL_GAME_MARGINALS]['calculations'], 'observed_deployment_approvals', 1, 'approval game marginals'),
                (evidence[q.APPROVAL_SIGNING_SLOTS], 'parent_sha256', '', 'approval statement reuse'),
                (evidence[q.APPROVAL_SIGNING_SLOTS], 'strict_join_with_resources', 0, 'approval statement reuse'),
                (evidence[q.APPROVAL_SIGNING_SLOTS]['scope'], 'external_challenger_realization', False, 'approval statement reuse'),
                (evidence[q.APPROVAL_STATEMENT_REUSE], 'parents_sha256', {}, 'approval statement reuse'),
                (evidence[q.APPROVAL_STATEMENT_REUSE]['cryptoverif'], 'bound', '0', 'approval statement reuse'),
                (evidence[q.APPROVAL_STATEMENT_REUSE]['cryptoverif'], 'time_definitions', {}, 'approval statement reuse'),
                (evidence[q.APPROVAL_STATEMENT_REUSE]['scope'], 'compiled_physical_game_law', True, 'approval statement reuse'),
                (evidence[q.APPROVAL_STATEMENT_REUSE]['scope'], 'issuer_granted_by_v1', True, 'approval statement reuse'),
                (evidence[q.APPROVAL_STATEMENT_REUSE]['native'], 'signature_sha256', '', 'approval statement reuse'),
                (evidence[q.DISTINCT_APPROVAL_QUOTA], 'parents_sha256', {}, 'distinct approval quota'),
                (evidence[q.DISTINCT_APPROVAL_QUOTA]['example'], 'ideal_total', 4, 'distinct approval quota'),
                (evidence[q.DISTINCT_APPROVAL_QUOTA]['scope'], 'issuer_granted_by_v1', True, 'distinct approval quota'),
                (evidence[q.DISTINCT_APPROVAL_QUOTA]['scope'], 'deployment_rate', 1, 'distinct approval quota'),
                (evidence[q.DISTINCT_APPROVAL_QUOTA]['scope'], 'same_physical_ledger_proved', True, 'distinct approval quota'),
                (evidence[q.DISTINCT_APPROVAL_QUOTA]['native'], 'valid_attestations_measured', 1, 'distinct approval quota'),
                (evidence[q.FRESH_RESPONDER_TICKETS], 'parents_sha256', {}, 'retained ticket population'),
                (evidence[q.FRESH_RESPONDER_TICKETS]['example'], 'retained_minimum', 9, 'retained ticket population'),
                (evidence[q.FRESH_RESPONDER_TICKETS]['scope'], 'production_allowances', {}, 'retained ticket population'),
                (evidence[q.FRESH_RESPONDER_TICKETS]['scope'], 'physical_peer_correspondence_proved', True, 'retained ticket population'),
                (evidence[q.FRESH_ISSUER_RESPONDER], 'parents_sha256', {}, 'fresh issuer responder'),
                (evidence[q.FRESH_ISSUER_RESPONDER]['scope'], 'alternatives', ['retained'], 'fresh issuer responder'),
                (evidence[q.FRESH_ISSUER_RESPONDER]['scope'], 'partial_final_flush_has_retained_handle', True, 'fresh issuer responder'),
                (evidence[q.FRESH_ISSUER_RESPONDER]['scope'], 'production_issuer_granted', True, 'fresh issuer responder'),
                (evidence[q.FRESH_ISSUER_COVERAGE], 'parents_sha256', {}, 'fresh issuer coverage'),
                (evidence[q.FRESH_ISSUER_COVERAGE]['scope'], 'minimum', 'one online call', 'fresh issuer coverage'),
                (evidence[q.FRESH_ISSUER_COVERAGE]['scope'], 'measured_issuer_granted', True, 'fresh issuer coverage'),
                (evidence[q.FRESH_ISSUER_COVERAGE]['scope'], 'production_probability', True, 'fresh issuer coverage'),
                (evidence[q.COMMITTED_TCP_READER]['scope'], 'guest_partial_buffers_observed', True, 'committed TCP'),
                (evidence[q.COMMITTED_TCP_READER]['scope'], 'production_socket_association_proved', True, 'committed TCP'),
                (evidence[q.COMMITTED_TCP_READER]['profiles'][profile+'/max'], 'partial_io_returns', 103, 'committed TCP'),
                (evidence[q.COMMITTED_TCP_READER]['observations']['staggered_pair'], 'pending', [], 'committed TCP'),
                (evidence[q.COMMITTED_TCP_READER]['observations']['half_closed_pairs']['51']['A'], 'kind', 'channel', 'committed TCP'),
                (evidence[q.COMMITTED_TCP_READER]['images'], profile, '', 'committed TCP'),
                (evidence[q.STOPPED_NATIVE_FRAGMENT_DRIVER]['scope'], 'global_terminal_on_eof', True, 'stopped native fragments'),
                (evidence[q.STOPPED_NATIVE_FRAGMENT_DRIVER]['scope'], 'same_row_fragment_shape_required', False, 'stopped native fragments'),
                (evidence[q.STOPPED_NATIVE_FRAGMENT_DRIVER]['scope'], 'pending_emits', 1, 'stopped native fragments'),
                (evidence[q.STOPPED_NATIVE_FRAGMENT_DRIVER]['images'], 'client', '', 'stopped native fragments'),
                (evidence[q.STOPPED_NATIVE_FRAGMENT_DRIVER]['native']['max']['unit_weight_final_errors'], 'last/run', 53, 'stopped native fragments'),
                (evidence[q.STOPPED_NATIVE_FRAGMENT_DRIVER]['native']['cortex-a53'], 'source_after_eof_calls', 1, 'stopped native fragments'),
                (evidence[q.STOPPED_COMMITTED_READER]['scope'], 'initial_backlog', 'arbitrary bytes', 'committed reader'),
                (evidence[q.STOPPED_COMMITTED_READER]['scope'], 'hidden_enqueues_public', True, 'committed reader'),
                (evidence[q.STOPPED_COMMITTED_READER]['scope'], 'write_cost_retained', False, 'committed reader'),
                (evidence[q.STOPPED_COMMITTED_READER]['scope'], 'qualified_external_eof_required', False, 'committed reader'),
                (evidence[q.STOPPED_COMMITTED_READER]['scope'], 'passive_observer', 'combined schedule', 'committed reader'),
                (evidence[q.STOPPED_COMMITTED_READER]['runtime']['scenarios']['pending'], 'addressed_read_events', 3, 'committed reader'),
                (evidence[q.STOPPED_COMMITTED_READER]['images'], 'client', '', 'committed reader'),
                (evidence[q.BOUNDED_COMMITTED_READER], 'parents_sha256', {}, 'bounded stream reader'),
                (evidence[q.BOUNDED_COMMITTED_READER]['scope'], 'allocates_in_step', True, 'bounded stream reader'),
                (evidence[q.BOUNDED_COMMITTED_READER]['scope'], 'copy_iterations', 'only delivered bytes', 'bounded stream reader'),
                (evidence[q.BOUNDED_COMMITTED_READER]['scope'], 'needs_valid_receiver_commitment', False, 'bounded stream reader'),
                (evidence[q.BOUNDED_COMMITTED_READER]['fixture']['tcp_archive'], 'cases', 1, 'bounded stream reader'),
                (evidence[q.STOPPED_READER_SCHEDULE_LOSS]['scope'], 'middle_terms', 2, 'reader schedule loss'),
                (evidence[q.STOPPED_READER_SCHEDULE_LOSS]['scope'], 'pending_is_public_terminal', True, 'reader schedule loss'),
                (evidence[q.STOPPED_READER_SCHEDULE_LOSS]['scope'], 'coding_rule_discloses_ghost_commits', True, 'reader schedule loss'),
                (evidence[q.STOPPED_READER_SCHEDULE_LOSS]['scope'], 'exact_coded_word_required', True, 'reader schedule loss'),
                (evidence[q.STOPPED_READER_SCHEDULE_LOSS]['scope'], 'one_shared_simulator', False, 'reader schedule loss'),
                (evidence[q.STOPPED_READER_SCHEDULE_LOSS]['scope'], 'direct_denominator', 'A*B', 'reader schedule loss'),
                (evidence[q.STOPPED_READER_SCHEDULE_LOSS]['runtime']['reports']['9'], 'payload', 999, 'reader schedule loss'),
                (evidence[q.STOPPED_READER_SCHEDULE_LOSS]['scope'], 'deployment_schedule_probability', 0, 'reader schedule loss'),
                (evidence[q.TOTAL_PUBLIC_RANK]['scope'], 'mass_max', 2**32, 'total public rank'),
                (evidence[q.TOTAL_PUBLIC_RANK]['scope'], 'uniform_draw_bits', 32, 'total public rank'),
                (evidence[q.TOTAL_PUBLIC_RANK]['scope'], 'public_common_table_and_calibration_required', False, 'total public rank'),
                (evidence[q.TOTAL_PUBLIC_RANK]['scope'], 'deployment_entropy_or_time', 0, 'total public rank'),
                (evidence[q.STOPPED_RING_SCHEDULE]['scope'], 'pending_is_eof', True, 'stopped ring schedule'),
                (evidence[q.STOPPED_RING_SCHEDULE]['scope'], 'workspace_limit', '2*b', 'stopped ring schedule'),
                (evidence[q.STOPPED_RING_SCHEDULE]['scope'], 'stopped_tail_capacity_required', True, 'stopped ring schedule'),
                (evidence[q.STOPPED_RING_SCHEDULE]['scope'], 'includes_write_generation', True, 'stopped ring schedule'),
                (evidence[q.STOPPED_RING_SCHEDULE]['scope'], 'unqualified_failure_mass_requires_bound', False, 'stopped ring schedule'),
                (evidence[q.STOPPED_RING_SCHEDULE]['runtime']['work']['9'], 'copy_sum', 0, 'stopped ring schedule'),
                (evidence[q.STOPPED_RING_SCHEDULE]['runtime']['tallies']['9'], 'payload', 0, 'stopped ring schedule'),
                (evidence[q.STOPPED_RING_SCHEDULE]['scope'], 'whole_simulator_time', 0, 'stopped ring schedule'),
                (evidence[q.GENERATED_RESPONDER_COMMIT]['scope'],'external_ciphertext_input',True,'generated responder commit'),
                (evidence[q.GENERATED_RESPONDER_COMMIT]['scope'],'requires_session_and_key_coupling',False,'generated responder commit'),
                (evidence[q.GENERATED_RESPONDER_COMMIT]['scope'],'production_key_law',{},'generated responder commit'),
                (evidence[q.GENERATED_RESPONDER_COMMIT]['runtime']['identities']['B'],'mixed_loss',0,'generated responder commit'),
                (evidence[q.GENERATED_RESPONDER_COMMIT]['runtime']['identities']['A'],'second','00','generated responder commit'),
                (evidence[q.GENERATED_RESPONDER_COMMIT]['runtime'],'same_code_retry_after_full',False,'generated responder commit'),
                (evidence[q.TOTAL_RESPONDER_ENROLLMENT]['scope'], 'same_residue', False, 'total responder enrollment'),
                (evidence[q.TOTAL_RESPONDER_ENROLLMENT]['scope'], 'positive_rank_refusal', True, 'total responder enrollment'),
                (evidence[q.TOTAL_RESPONDER_ENROLLMENT]['scope'], 'zero_priority', [], 'total responder enrollment'),
                (evidence[q.TOTAL_RESPONDER_ENROLLMENT]['scope'], 'public_draw_exposed_independently', True, 'total responder enrollment'),
                (evidence[q.TOTAL_RESPONDER_ENROLLMENT]['scope'], 'requires_key_session_and_schedule_coupling', False, 'total responder enrollment'),
                (evidence[q.TOTAL_RESPONDER_ENROLLMENT]['runtime'], 'old_u32_refusals_per_pair', 0, 'total responder enrollment'),
                (evidence[q.IDEAL_RESPONDER_ORIGIN], 'parents_sha256', {}, 'ideal responder origin'),
                (evidence[q.IDEAL_RESPONDER_ORIGIN]['scope'], 'hidden_audit_is_an_observation', True, 'ideal responder origin'),
                (evidence[q.IDEAL_RESPONDER_ORIGIN]['scope'], 'issuer_factory_granted_by_v1', True, 'ideal responder origin'),
                (evidence[q.IDEAL_RESPONDER_ORIGIN]['scope'], 'ambient_reachable_service_forbidden_by_v1', True, 'ideal responder origin'),
                (evidence[q.IDEAL_RESPONDER_ORIGIN]['ordinary'], 'entered_slot_order', [0, 0, 2], 'ideal responder origin'),
                (evidence[q.ISSUED_MODEL_HANDLER], 'model', {}, 'issued model handler'),
                (evidence[q.ISSUED_MODEL_HANDLER]['scope'], 'whole_native_execution_proved', True, 'issued model handler'),
                (evidence[q.ISSUED_MODEL_HANDLER]['ordinary'], 'accepted_attestations', 1, 'issued model handler'),
                (evidence[q.JOINT_APPROVAL_GAME], 'parents_sha256', {}, 'joint approval game'),
                (evidence[q.JOINT_APPROVAL_GAME]['reference_profiles'][profile], 'policy_sha256', '', 'joint approval game'),
                (evidence[q.JOINT_APPROVAL_GAME]['scope'], 'joint_game_losses_per_pair', 2, 'joint approval game'),
                (evidence[q.JOINT_APPROVAL_GAME]['scope'], 'all_v1_simulators_covered', True, 'joint approval game'),
                (evidence[q.JOINT_APPROVAL_GAME]['staged_sha256'], 'fork_origin.rs', '', 'joint approval game'),
                (evidence[q.JOINT_APPROVAL_GAME]['examples']['hypothetical_joint'], 'approval_upper', '1/4', 'joint approval game'),
                (evidence[q.FIXED_ROUTE_APPROVAL_FRONTIER], 'parents_sha256', {}, 'fixed route approval frontier'),
                (evidence[q.FIXED_ROUTE_APPROVAL_FRONTIER]['reference_profiles'][profile], 'policy_sha256', '', 'fixed route approval frontier'),
                (evidence[q.FIXED_ROUTE_APPROVAL_FRONTIER]['scope'], 'shared_service_granted_by_v1', True, 'fixed route approval frontier'),
                (evidence[q.FIXED_ROUTE_APPROVAL_FRONTIER]['scope'], 'unconditional_impossibility', True, 'fixed route approval frontier'),
                (evidence[q.FIXED_ROUTE_APPROVAL_FRONTIER]['verified_rust'], 'setup.rs', '', 'fixed route approval frontier'),
                (evidence[q.FIXED_ROUTE_APPROVAL_FRONTIER]['examples']['mixture_without_independence'], 'public_gap_floor', '1', 'fixed route approval frontier'),
                (evidence[q.FIXED_ROUTE_ISSUED_SERVICE], 'parents_sha256', {}, 'fixed route issued service'),
                (evidence[q.FIXED_ROUTE_ISSUED_SERVICE]['scope'], 'requires_preexisting_legal_provider_in_each_experiment', False, 'fixed route issued service'),
                (evidence[q.FIXED_ROUTE_ISSUED_SERVICE]['scope'], 'route_resource_added_to_functionality', True, 'fixed route issued service'),
                (evidence[q.FIXED_ROUTE_ISSUED_SERVICE]['scope'], 'maximum_policy_callbacks_per_entry', 3, 'fixed route issued service'),
                (evidence[q.FIXED_ROUTE_ISSUED_SERVICE]['ordinary'], 'approved_attestations', 1, 'fixed route issued service'),
                (evidence[q.TRANSPARENT_ISSUED_SERVICE], 'parents_sha256', {}, 'transparent issued service'),
                (evidence[q.TRANSPARENT_ISSUED_SERVICE]['scope'], 'physical_responder_granted_by_v1', True, 'transparent issued service'),
                (evidence[q.TRANSPARENT_ISSUED_SERVICE]['ordinary'], 'accepted_attestations', 2, 'transparent issued service'),
                (evidence[q.TRANSPARENT_ISSUED_SERVICE]['scope'], 'maximum_public_decisions', 3, 'transparent issued service'),
                (evidence[q.FORWARDED_OFFER_RECEIPT]['scope'], 'maximum_preimages_per_public_encoding', 1, 'forwarded offer receipt'),
                (evidence[q.FORWARDED_OFFER_RECEIPT]['scope'], 'mandatory_ideal_issuer', True, 'forwarded offer receipt'),
                (evidence[q.FORWARDED_OFFER_RECEIPT], 'receipt_query_expression_sha256', '', 'forwarded offer receipt'),
                (evidence[q.ISSUED_RESPONDER_APPLICATION], 'parents_sha256', {}, 'issued responder application'),
                (evidence[q.ISSUED_RESPONDER_APPLICATION]['scope'], 'positive_public_write_at_header_byte', 0, 'issued responder application'),
                (evidence[q.ISSUED_RESPONDER_APPLICATION]['scope'], 'receipt_hash_after_framed_read', False, 'issued responder application'),
                (evidence[q.ISSUED_RESPONDER_APPLICATION]['scope'], 'receipt_proves_sender_identity', True, 'issued responder application'),
                (evidence[q.ISSUED_RESPONDER_APPLICATION]['scope'], 'ideal_issuer_granted', True, 'issued responder application'),
                (evidence[q.REQUEST_HEADER_SOURCE_VIEW], 'production_boundary_tree_sha256', '0' * 64, 'request header source view'),
                (evidence[q.STOPPED_PRIVATE_RECEIPT_HEADER], 'game_sha256', '', 'stopped private observer'),
                (evidence[q.INTERLEAVED_ISSUED_APPLICATION]['scope'], 'native_scheduler_or_socket_law', True, 'interleaved issued application'),
                (evidence[q.INTERLEAVED_ISSUED_APPLICATION]['scope'], 'first_uncovered_ticket_charged_once', 1, 'interleaved issued application'),
                (evidence[q.INTERLEAVED_ISSUED_APPLICATION]['inputs_sha256'], 'proof/multiplexed-session-relay/relay.rs', '', 'interleaved issued application'),
                (evidence[q.INTERLEAVED_ISSUED_APPLICATION]['ordinary'], 'protected_owners', [23, 19], 'interleaved issued application'),
                (evidence[q.INTERLEAVED_ISSUED_APPLICATION]['marginal_counterexample'], 'joint_equal_votes', [2, 2], 'interleaved issued application'),
                (evidence[q.RETURNED_HEADER_BANK], 'parents_sha256', {}, 'returned header bank'),
                (evidence[q.RETURNED_HEADER_BANK]['staged_sha256'], 'dispatch.rs', '', 'returned header bank'),
                (evidence[q.RETURNED_HEADER_BANK]['scope'], 'shared_law_residual_discharged', True, 'returned header bank'),
                (evidence[q.RETURNED_HEADER_BANK]['ordinary'], 'new_physical_output_on_install', 1, 'returned header bank'),
                (evidence[q.RETURNED_HEADER_BANK]['ordinary'], 'finish_order', [19, 23], 'returned header bank'),
                (evidence[q.REPEATED_HEADER_DEADLINE]['staged_sha256'], 'joint.rs', '0'*64, 'repeated header deadline'),
                (evidence[q.REPEATED_HEADER_DEADLINE]['ordinary']['trees']['3/3']['shared'], 'wins', 8, 'repeated header deadline'),
                (evidence[q.REPEATED_HEADER_DEADLINE]['scope'], 'deployment_escape_mass', 0, 'repeated header deadline'),
                (evidence[q.REPEATED_HEADER_DEADLINE]['scope'], 'all_simulator_coverage', True, 'repeated header deadline'),
                (evidence[q.PUBLIC_ALLOCATION_HEADER]['scope'], 'deployment_event_delivery', True, 'public allocation header'),
                (evidence[q.PUBLIC_ALLOCATION_HEADER]['scope'], 'v1_epsilon', 0, 'public allocation header'),
                (evidence[q.PUBLIC_ALLOCATION_HEADER]['native'], 'parent_cut_sha256', '0'*64, 'public allocation header'),
                (evidence[q.PUBLIC_ALLOCATION_HEADER]['staged_sha256'], 'joint.rs', '0'*64, 'public allocation header'),
                (evidence[q.ISSUED_HEADER_TRANSFER]['native_header'], 'cut_set_sha256', '0'*64, 'issued header transfer'),
                (evidence[q.ISSUED_HEADER_TRANSFER]['native_header'], 'entry_sha256', '0'*64, 'issued header transfer'),
                (evidence[q.ISSUED_HEADER_TRANSFER]['scope'], 'native_whole_execution', True, 'issued header transfer'),
                (evidence[q.ISSUED_HEADER_TRANSFER]['scope'], 'production_time_law', 0, 'issued header transfer'),
                (evidence[q.CAUSAL_ISSUED_APPLICATION], 'receipt_game_sha256', '', 'causal issued application'),
                (evidence[q.CAUSAL_ISSUED_APPLICATION]['staged_sha256'], 'transparent_origin.rs', '0'*64, 'causal issued application'),
                (evidence[q.CAUSAL_ISSUED_APPLICATION]['scope'], 'private_value_exposed_to_public_participant', 0, 'causal issued application'),
                (evidence[q.CAUSAL_ISSUED_APPLICATION]['scope'], 'client_flush_failure_implies_no_private_delivery', False, 'causal issued application'),
                (evidence[q.CAUSAL_ISSUED_APPLICATION]['scope'], 'default_ideal_live_responder', True, 'causal issued application'),
                (evidence[q.STOPPED_PRIVATE_RECEIPT_HEADER], 'staged_writer_sha256', '', 'stopped private observer'),
                (evidence[q.STOPPED_PRIVATE_RECEIPT_HEADER]['scope'], 'receipt_base', 152, 'stopped private observer'),
                (evidence[q.STOPPED_PRIVATE_RECEIPT_HEADER]['scope'], 'private_length_or_verdict_sent_as_signal', True, 'stopped private observer'),
                (evidence[q.STOPPED_PRIVATE_RECEIPT_HEADER]['scope'], 'same_real_reach_or_marginal_required', 0, 'stopped private observer'),
                (evidence[q.REQUEST_HEADER_SOURCE_VIEW]['scope'], 'first_logical_demand', 33, 'request header source view'),
                (evidence[q.REQUEST_HEADER_SOURCE_VIEW]['scope'], 'nonreturn_fabricated', 0, 'request header source view'),
                (evidence[q.REQUEST_HEADER_SOURCE_VIEW]['scope'], 'trusted_client_allocation_visible_to_relay', True, 'request header source view'),
                (evidence[q.REQUEST_HEADER_SOURCE_VIEW]['vectors'], 'two_release_exact_third_byte_hits', 256, 'request header source view'),
                (evidence[q.CAUSAL_IDEAL_SUBMISSION], 'production_boundary_tree_sha256', '0' * 64, 'causal ideal submission'),
                (evidence[q.CAUSAL_IDEAL_SUBMISSION]['scope'], 'callback_supplied_after_authenticated_request', False, 'causal ideal submission'),
                (evidence[q.CAUSAL_IDEAL_SUBMISSION]['scope'], 'response_length_auto_disclosed', 0, 'causal ideal submission'),
                (evidence[q.CAUSAL_IDEAL_SUBMISSION]['scope'], 'relay_or_native_leakage_law', True, 'causal ideal submission'),
                (evidence[q.CAUSAL_IDEAL_SUBMISSION]['wire_fixture'], 'requests_without_read_capability', 0, 'causal ideal submission'),
                (evidence[q.ISSUED_RESPONDER_FLIGHT], 'parents_sha256', {}, 'issued responder flight'),
                (evidence[q.ISSUED_RESPONDER_FLIGHT]['scope'], 'scheduler_receives_static_secret', True, 'issued responder flight'),
                (evidence[q.ISSUED_RESPONDER_FLIGHT]['scope'], 'more_v1_issuer_access', True, 'issued responder flight'),
                (evidence[q.ISSUED_RESPONDER_FLIGHT]['scope'], 'wrong_route_consumes_waiting_slot', True, 'issued responder flight'),
                (evidence[q.ISSUED_RESPONDER_FLIGHT]['scope'], 'new_native_attestation_measurements', 1, 'issued responder flight'),
                (evidence[q.CAUSAL_TCP_FLIGHT]['scope'], 'actual_first_before_generation', False, 'causal TCP flight'),
                (evidence[q.CAUSAL_TCP_FLIGHT]['scope'], 'initial_second_flight_bytes', False, 'causal TCP flight'),
                (evidence[q.CAUSAL_TCP_FLIGHT]['scope'], 'attestation_executed', True, 'causal TCP flight'),
                (evidence[q.CAUSAL_TCP_FLIGHT]['profiles'][profile+'/max'], 'fixed_pair_comparisons', 1, 'causal TCP flight'),
                (evidence[q.FEEDBACK_RESPONDER_READER]['scope'], 'idle_is_eof', True, 'feedback responder reader'),
                (evidence[q.FEEDBACK_RESPONDER_READER]['scope'], 'maximum_read_required_of_native', True, 'feedback responder reader'),
                (evidence[q.FEEDBACK_RESPONDER_READER]['scope'], 'max_owner_returns_per_window', 2, 'feedback responder reader'),
                (evidence[q.FEEDBACK_RESPONDER_READER]['scope'], 'aligned_window_law_required', False, 'feedback responder reader'),
                (evidence[q.FEEDBACK_RESPONDER_READER]['runtime'], 'positive_reads', 0, 'feedback responder reader'),
                (evidence[q.FEEDBACK_RESPONDER_READER]['runtime'], 'mixed_class', [], 'feedback responder reader'),
                (evidence[q.ISSUED_EXECUTION_HISTORY]['scope'], 'timestamps', True, 'issued execution history'),
                (evidence[q.ISSUED_EXECUTION_HISTORY]['ordinary']['finite_link_example'], 'unmatched_weight', 0, 'issued execution history'),
                (evidence[q.ISSUED_EXECUTION_HISTORY]['ordinary']['observer_values'], 'raw_before_install', False, 'issued execution history'),
                (evidence[q.ISSUED_EXECUTION_HISTORY]['ordinary']['captured_words']['completed'], 'covered_word', [], 'issued execution history'),
                (evidence[q.ISSUED_EXECUTION_HISTORY]['staged_sha256']['workload'], 'portable.rs', '', 'issued execution history'),
                (evidence[q.RETURNED_PREFIX_OBSERVER]['scope'], 'unknown_private', None, 'returned prefix observer'),
                (evidence[q.RETURNED_PREFIX_OBSERVER]['scope'], 'header_prelude_bytes', 0, 'returned prefix observer'),
                (evidence[q.RETURNED_PREFIX_OBSERVER]['ordinary'], 'pending_inside_actual_raw', 0, 'returned prefix observer'),
                (evidence[q.RETURNED_PREFIX_OBSERVER]['ordinary'], 'failed_finish_private_status', False, 'returned prefix observer'),
                (evidence[q.RETURNED_PREFIX_OBSERVER]['staged_sha256']['participant'], 'journal.rs', '', 'returned prefix observer'),
                (evidence[q.ATTESTED_SESSION]['inputs_sha256'], 'tee/boundary/src/nitro_client.rs', '', 'different client sources'),
                (evidence[q.SESSION_FRAMES]['parents_sha256'], q.NATIVE_RELAY, '', 'different native exchange'),
                (evidence[q.SESSION_FRAMES]['archive_shapes']['native_completed_suffixes'][profile], 'frame_sha256', {}, 'different native exchange'),
                (evidence[q.CLOCK_WINDOW]['immutable_aws_replay'], 'intersection_seconds', [0, 1], 'different certificate'),
                (evidence[q.SESSION_BUILD], 'session_proof_sha256', '', 'different signed-session inputs'),
                (evidence[q.SESSION_BUILD]['erasure']['read_frame'], 'staged', '', 'different set of compiler bodies'),
                (evidence[q.SESSION_BUILD]['native']['confined_boundary::effects::connect'], 'different_panic_lines', {}, 'different linked connection'),
                (native['inputs_sha256'], 'tee/release/observe_client_session.py', '', 'observer source differs'),
                (native, 'client_sha256', '', 'different native client'),
                (native['runs'][1], 'archive_exists', True, 'different native client'),
            ]:
                with self.subTest(profile=profile, field=field), patch.dict(target, {field: bad}), self.assertRaisesRegex(ValueError, message):
                    check()

    def test_document_selection_rejects_reissued_or_mixed_reports(self):
        paths = (qualified.NSM_REQUEST, qualified.NSM_RESPONSE, qualified.NSM_INTERVAL,
                 qualified.CLIENT_APPROVAL, qualified.OFFER_WIRE, qualified.PARTIAL_OFFER, qualified.HISTORICAL_OFFER,
                 qualified.POLICY_WIRE, qualified.OFFER_POLICY_FIELDS, qualified.PACKAGED_OFFER)
        evidence = {path: json.loads((gate.ROOT / path).read_bytes()) for path in paths}
        approval = evidence[qualified.CLIENT_APPROVAL]
        approved = approval['checked_result']
        for name, other in (('original', 'framed'), ('framed', 'original')):
            interval, wire = evidence[qualified.NSM_INTERVAL], evidence[qualified.OFFER_WIRE]
            row, state = interval['profiles'][name], interval['shared_result']
            offer_row, shared = wire['profiles'][name], wire['shared_result']
            service = row['elf_sha256']

            def check():
                return qualified.selected_document(name, service, approved['client_sha256'],
                                                   approved['client_source'], evidence)

            packed = evidence[qualified.PACKAGED_OFFER]
            for target, field in ((packed['parents_sha256'], qualified.OFFER_POLICY_FIELDS),
                                  (packed['inputs_sha256'], 'tee/nitro/deploy/package.py'),
                                  (packed['inputs_sha256'], 'tee/nitro/aws-root.der')):
                with self.subTest(profile=name, changed=field), patch.dict(target, {field: '45' * 32}):
                    with self.assertRaisesRegex(ValueError, 'raw policy approval selects'):
                        check()

            historical = evidence[qualified.HISTORICAL_OFFER]
            archive = historical['archived_aws']
            for mapping, field, value in ((historical['inputs_sha256'], 'tee/nitro/aws-root.der', 'ab' * 32),
                                           (historical['production_boundary_sha256'], 'nitro_client.rs', 'ab' * 32),
                                           (archive, 'document_sha256', '00' * 32),
                                           (archive, 'verification_unix_seconds', 0),
                                           (archive, 'service_claims_accepted', True)):
                with self.subTest(profile=name, field=field), patch.dict(mapping, {field: value}):
                    with self.assertRaisesRegex(ValueError, 'historical offer verifier differs'):
                        check()

            prefix = evidence[qualified.PARTIAL_OFFER]['public_fixture']
            for target, field, changed in ((prefix['profiles'], name, prefix['profiles'][other]),
                                           (prefix, 'archived_sends', list(reversed(prefix['archived_sends']))),
                                           (prefix, 'document_sha256', '0'*64)):
                with self.subTest(profile=name, changed=field), patch.dict(target, {field: changed}):
                    with self.assertRaisesRegex(ValueError, 'partial offer proof'):
                        check()

            for target, field, bad in ((row, 'elf_sha256', interval['profiles'][other]['elf_sha256']),
                                       (row, 'cli_output_sha256', interval['profiles'][other]['cli_output_sha256']),
                                       (offer_row, 'complete_cli_sha256', wire['profiles'][other]['complete_cli_sha256'])):
                with self.subTest(profile=name, substituted=field), patch.dict(target, {field: bad}):
                    with self.assertRaisesRegex(ValueError, 'differs'):
                        check()
            for field, bad in (('fixed_map_prefix', '00'), ('response_capacity', 65536),
                               ('maximum_document_length', 12263), ('intervals', state['intervals'][1:])):
                with self.subTest(profile=name, field=field), patch.dict(state, {field: bad}):
                    digest = qualified.formatted_report_sha256(dict(elf_sha256=service,
                               fixed_response_cli_sha256=row['fixed_response_cli_sha256'], **state))
                    with patch.dict(row, cli_output_sha256=digest), self.assertRaisesRegex(ValueError, 'NSM document interval'):
                        check()
            pair, controls = shared['paired_socket_run'], shared['semantic_controls']
            for target, field, bad in ((pair, 'document_sha256', '00' * 32),
                                       (pair, 'receive_counts', pair['receive_counts'][1:]),
                                       (controls, 'wrong Vec pointer', {'counterexample': 'request buffer'}),
                                       (controls, 'borrowed slice shifted', {'counterexample': 'shifted slice'})):
                with self.subTest(profile=name, field=field), patch.dict(target, {field: bad}):
                    digest = qualified.formatted_report_sha256(dict(profile=name, service_sha256=service, **shared))
                    with patch.dict(offer_row, complete_cli_sha256=digest), self.assertRaisesRegex(ValueError, 'byte-preserving'):
                        check()
            yes = approved['verdicts']['approve']
            rejected = approved['verdicts']['signature_rejected']
            for target, field, bad in ((yes, 'calls', [c for c in yes['calls'] if c != 'COSE signature']),
                                       (rejected, 'endpoint', yes['endpoint']),
                                       (approved, 'root_der_sha256', '00' * 32)):
                with self.subTest(profile=name, field=field), patch.dict(target, {field: bad}):
                    digest = qualified.formatted_report_sha256(approved)
                    with patch.dict(approval, complete_cli_sha256=digest), self.assertRaisesRegex(ValueError, 'authorization'):
                        check()

    def test_client_tag_rejects_wrong_image_dispatch_key_and_vectors(self):
        paths = (qualified.CLIENT_OPEN, qualified.CLIENT_SECOND)
        evidence = {path: json.loads((gate.ROOT / path).read_bytes()) for path in paths}
        record = evidence[qualified.CLIENT_OPEN]
        client = record['selected_elf_sha256']
        const, vec = record['verified_constants'], record['vectors_by_qemu_profile']['max']
        for target, field, bad in ((record, 'selected_elf_sha256', '00' * 32),
                                   (record['verified_symbols']['client_open'], 'pc', '0x3845e0'),
                                   (const['cipher_decrypt'], 'target', const['cipher_set']['target']),
                                   (const['cipher_zero_key'], 'sha256', '00' * 32),
                                   (vec, 'changed_tag', 511)):
            with self.subTest(field=field), patch.dict(target, {field: bad}):
                with self.assertRaisesRegex(ValueError, 'key slot, native target or vector verdict'):
                    qualified.selected_client_tag(client, evidence)

    def test_rehashed_client_transcript_requires_exact_tag_verdict(self):
        path = qualified.CLIENT_OPEN_LOG
        record = json.loads((gate.ROOT / qualified.CLIENT_OPEN).read_bytes())
        raw = gzip.decompress((gate.ROOT / path).read_bytes()).decode()
        for theorem, old, new, reason in (
                ('CANDIDATE_CLIENT_OPEN_SECOND_FLIGHT', 'bitval', 'bitnot', 'client tag verdict'),
                ('CANDIDATE_CLIENT_SECOND_READ_TAG_BRANCH', '3687920', '3688320', 'client tag verdict'),
                ('CANDIDATE_CLIENT_SECOND_READ_TAG_BRANCH', 'bytes256 obj', 'bytes128 obj', 'client tag verdict'),
                ('CANDIDATE_CLIENT_OPEN_SECOND_FLIGHT', 'ensures arm', 'ensures arm ==> ensures arm', 'without call premises')):
            begin, end = f'BEGIN {theorem}\n', f'\nEND {theorem}'
            before, tail = raw.split(begin)
            claim, after = tail.split(end)
            self.assertIn(old, claim)
            changed = claim.replace(old, new)
            hashes = {**record['theorem_statement_sha256'], theorem: hashlib.sha256(changed.encode()).hexdigest()}
            text = (before + begin + changed + end + after).encode()
            with self.subTest(theorem=theorem, changed=old), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                target = root / path
                target.parent.mkdir(parents=True)
                target.write_bytes(gzip.compress(text))
                with patch.object(gate, 'ROOT', root), self.assertRaisesRegex(ValueError, reason):
                    qualified.checked_machine_exports(path, qualified.CLIENT_OPEN_EXPORTS,
                                                      hashlib.sha256(text).hexdigest(), hashes)

    def test_transport_reports_cannot_cross_profiles_or_models(self):
        records = (qualified.TRANSPORT_OPEN, qualified.OPEN32, qualified.OPEN_LENGTH, qualified.OPEN_VERDICT,
                   qualified.PUBLIC_OPEN, qualified.COMPLETE_OPEN)
        evidence = {path: json.loads((gate.ROOT / path).read_bytes()) for path in records}
        for name, other in (('original', 'framed'), ('framed', 'original')):
            service = evidence[qualified.TRANSPORT_OPEN]['images'][name]['elf_sha256']
            for path in records:
                images = evidence[path]['images']
                for field, digest in images[other].items():
                    if field == 'elf_sha256':
                        continue
                    with self.subTest(name=name, path=path, field=field), patch.dict(images[name], {field: digest}):
                        with self.assertRaisesRegex(ValueError, 'differs from the selected image report'):
                            qualified.selected_transport_open(name, service, evidence)

            # A report recomputed for the correct ELF must also select the
            # exact linked caller/callee, model and authenticated length proof.
            verdict = evidence[qualified.OPEN_VERDICT]
            for fields, expected in (
                    (('native_symbols', 'aead_detached_decrypt', 'pc'), 'linked code or entry PCs'),
                    (('six_class_lock_sha256',), 'instruction models'), (('extension_lock_sha256',), 'instruction models'),
                    (('matching_log_sha256',), 'kernel proofs')):
                changed = copy.deepcopy(verdict['common_results'])
                parent = changed
                for f in fields[:-1]:
                    parent = parent[f]
                parent[fields[-1]] = '0' * len(parent[fields[-1]])
                raw = (json.dumps({'elf_sha256': service, **changed}, indent=2) + '\n').encode()
                digest = hashlib.sha256(raw).hexdigest()
                with self.subTest(name=name, fields=fields), patch.dict(verdict, common_results=changed), \
                        patch.dict(verdict['images'][name], verdict_report_sha256=digest):
                    with self.assertRaisesRegex(ValueError, expected):
                        qualified.selected_transport_open(name, service, evidence)

            with patch.dict(verdict['common_results'], elf_sha256=verdict['images'][other]['elf_sha256']), \
                    patch.dict(verdict['images'][name], verdict_report_sha256=verdict['images'][other]['verdict_report_sha256']):
                with self.assertRaisesRegex(ValueError, 'supplies its own service image'):
                    qualified.selected_transport_open(name, service, evidence)

    def test_public_execution_cannot_retain_a_native_call_premise(self):
        receipt = json.loads((gate.ROOT / qualified.COMPLETE_OPEN).read_bytes())
        claims = receipt['common_results']['statements_sha256'].copy()
        raw = gzip.decompress((gate.ROOT / qualified.OPEN_LOG).read_bytes()).decode()
        name = qualified.OPEN_EXPORTS[-1]
        begin, end = f'ZDR_THEOREM {name}\n', f'\nZDR_END_THEOREM {name}'
        statement = raw.split(begin)[1].split(end)[0]
        conditional = statement.replace('ensures arm', 'ensures arm ==> ensures arm', 1)
        changed = raw.replace(statement, conditional).encode()
        claims[name] = hashlib.sha256(conditional.encode()).hexdigest()
        with tempfile.TemporaryDirectory() as tmp, patch.object(gate, 'ROOT', Path(tmp)):
            path = gate.ROOT / qualified.OPEN_LOG
            path.parent.mkdir(parents=True)
            path.write_bytes(gzip.compress(changed))
            with self.assertRaisesRegex(ValueError, 'without call premises'):
                qualified.checked_machine_exports(qualified.OPEN_LOG, qualified.OPEN_EXPORTS,
                                                  hashlib.sha256(changed).hexdigest(), claims)

    def test_client_and_original_responder_scopes_cannot_cross(self):
        records = (qualified.CLIENT_SECOND, qualified.RESPONDER_OWNER, qualified.INTEGRATION, qualified.AGREEMENT,
                   qualified.CONSTRUCTOR, qualified.STANDARD_WRITER, qualified.ACCEPTED_REQUEST)
        evidence = {p: json.loads((gate.ROOT / p).read_bytes()) for p in records}
        original = qualified.selected_profile('original')
        framed = qualified.selected_profile('framed')
        service, client = original['service_sha256'], original['client_sha256']
        transport = original['service_transport_open']
        for receipt, field, substituted in (
                (qualified.RESPONDER_OWNER, 'service_elf', framed['service_sha256']),
                (qualified.CLIENT_SECOND, 'original_service_elf', framed['service_sha256']),
                (qualified.CLIENT_SECOND, 'client_elf', service)):
            with self.subTest(receipt=receipt, field=field), patch.dict(evidence[receipt], {field: substituted}):
                with self.assertRaisesRegex(ValueError, 'different service|second-flight image'):
                    qualified.selected_handshake_keys('original', service, client, evidence, transport)
        with patch.dict(evidence[qualified.RESPONDER_OWNER]['upstream_statements'], DALEK_HONEST_SHARED='0' * 64):
            with self.assertRaisesRegex(ValueError, 'does not match'):
                qualified.selected_handshake_keys('original', service, client, evidence, transport)
        with patch.dict(evidence[qualified.RESPONDER_OWNER]['trace'], callees=['0xb446c0/0xb08048']):
            with self.assertRaisesRegex(ValueError, 'decrypt entry'):
                qualified.selected_handshake_keys('original', service, client, evidence, transport)

    def test_framed_owner_requires_its_own_image_snapshots_and_offer(self):
        paths = (qualified.CLIENT_SECOND, qualified.FRAMED_OWNER, qualified.INTEGRATION, qualified.AGREEMENT,
                 qualified.CONSTRUCTOR, qualified.STANDARD_WRITER, qualified.ACCEPTED_REQUEST, qualified.OFFER_WIRE,
                 qualified.FINISHED)
        evidence = {p: json.loads((gate.ROOT / p).read_bytes()) for p in paths}
        original = qualified.selected_profile('original')
        framed = qualified.selected_profile('framed')
        service, client = framed['service_sha256'], framed['client_sha256']
        transport = framed['service_transport_open']
        owner = evidence[qualified.FRAMED_OWNER]
        for target, field, bad, reason in (
                (owner, 'service_elf', original['service_sha256'], 'different service'),
                (owner, 'open_report_sha256', original['service_transport_open']['public_entry_to_public_return']
                    ['proof_report_sha256'], 'framed owner snapshots'),
                (owner, 'offer_wire_report_sha256', evidence[qualified.OFFER_WIRE]['profiles']['original']
                    ['complete_cli_sha256'], 'framed owner snapshots'),
                (owner['native_bindings'], 'native_snapshots_sha256', '0' * 64, 'framed owner snapshots'),
                (owner['native_bindings'], 'native_snapshot_count', 59, 'framed owner snapshots')):
            with self.subTest(field=field), patch.dict(target, {field: bad}), self.assertRaisesRegex(ValueError, reason):
                qualified.selected_handshake_keys('framed', service, client, evidence, transport)

    def test_signed_packaging_and_independent_selection(self):
        fixture = test_gate.GateTests()
        fixture.setUp()
        self.addCleanup(fixture.doCleanups)
        root = fixture.root
        selected = qualified.selected_profile('original')
        directory = root / 'package'
        service, relay = (fixture.binaries['nitro-' + n] for n in ('service', 'relay'))
        elf = bytearray(120)
        elf[:6] = b'\x7fELF\x02\x01'
        struct.pack_into('<H', elf, 18, 183)
        struct.pack_into('<Q', elf, 32, 64)
        struct.pack_into('<HH', elf, 54, 56, 1)
        struct.pack_into('<I', elf, 64, 1)
        service.write_bytes(elf)
        model, client = root / 'weights', root / 'client'
        model.write_bytes(b'test weights')
        client.write_bytes(b'#!/bin/sh\ncat >/dev/null\nprintf "2 + 2 = 4."\n')
        selected.update(service_sha256=gate.digest(service), client_sha256=gate.digest(client), model=gate.record(model))
        selected['client_signature_verification']['client_elf_sha256'] = gate.digest(client)
        selected['ordinary_worker_teardown']['service_sha256'] = gate.digest(service)
        selected['same_client_session'].update(service_elf_sha256=gate.digest(service), client_elf_sha256=gate.digest(client))
        conditional = selected['conditional_application_evidence']
        conditional.update(service_elf_sha256=gate.digest(service), client_elf_sha256=gate.digest(client),
                           checkpoint_sha256=gate.digest(model))
        current, build = fixture.current, fixture.data
        current.update(target='aarch64-unknown-linux-musl', tokenizer_sha256=selected['tokenizer_sha256'])
        for name in (*selected['tokenizer_files'], 'tee/nitro/deploy/Dockerfile', 'models/LICENSE-QWEN'):
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(gate.ROOT / name, path)
            current['source']['files'][name] = gate.record(path)
        build.update(inputs=current, model=selected['model'], build_command=gate.build_command(current['target']),
                     binaries={name: gate.record(path) for name, path in fixture.binaries.items()})
        build['build_result']['command'] = build['build_command']
        private, public = fixture.key('temporary-builder')
        build_receipt = root / 'build.json'
        gate.write_receipt(build_receipt, build, private, public)
        checks = [(check['name'], check['command']) for check in build['checks']]
        with patch.object(package, 'ROOT', root), patch.object(package, 'MODEL_BYTES', model.stat().st_size), \
                patch.object(package, 'MODEL_HASH', gate.digest(model)), \
                patch.object(gate, 'capture_inputs', return_value=current), patch.object(gate, 'required_checks', return_value=checks):
            package.prepare(service, model, directory / 'image', build_receipt, public, relay)
            payloads = {name: (directory / 'image' / name).read_bytes() for name in eif_payloads.ARTIFACTS}
            boot_rows = [('init', 0o100755, b'init', 1), ('nsm.ko', 0o100755, b'module', 1)]
            parts, measurements = payload_sections(newc(boot_rows), newc(customer_entries(payloads)))
            pcrs = {'HashAlgorithm': 'Sha384', **measurements}
            (directory / 'measurements.json').write_text(json.dumps({'Measurements': pcrs}))
            package.policy(directory / 'image/deployment.json', directory / 'measurements.json', directory / 'client-policy.json')
            (directory / 'service.eif').write_bytes(fixture_eif(parts))
            args = SimpleNamespace(directory=directory, receipt=build_receipt, signing_key=private,
                                   verification_key=public, trusted_client=client)
            with patch.object(gate, 'tool_record', return_value={'fixture': True}), \
                    patch.object(gate, 'run', return_value=json.dumps(fixture.description(pcrs))):
                gate.finalize(args)
        release = gate.validate_release(directory, public, client)
        with self.assertRaisesRegex(ValueError, 'full original service ELF'):
            qualified.validate(directory, public, client, 'original')

        def check():
            return qualified.validate(directory, public, client, 'original')

        # Only the expected selection is replaced. Signature verification, copied
        # artifacts, nested build observations and the native policy parser checks run.
        with patch.object(qualified, 'selected_profile', return_value=selected):
            positive = check()
            other_private, other_public = fixture.key('other-release')
            public_der = subprocess.check_output(['openssl', 'pkey', '-pubin', '-in', str(public),
                                                  '-pubout', '-outform', 'DER'])
            expected = hashlib.sha256(public_der).hexdigest()
            supplied = root / 'supplied-release.pub'
            supplied.write_bytes(b'\n' + public.read_bytes())
            real_validate_release = gate.validate_release

            def verify_snapshot(package, key, trusted):
                self.assertNotEqual(key, supplied)
                supplied.write_bytes(other_public.read_bytes())
                return real_validate_release(package, key, trusted)

            with patch.object(gate, 'validate_release', side_effect=verify_snapshot):
                pinned = qualified.validate(directory, supplied, client, 'original',
                                            expected_release_signer_spki_sha256=expected)
            self.assertEqual(pinned, positive | {'offline_qualification_sha256': gate.fingerprint(positive),
                                                 'release_signer_spki_der_sha256': expected})

            receipt = directory / 'release-receipt.json'
            gate.write_receipt(receipt, release, other_private, other_public)
            self.assertEqual(qualified.validate(directory, other_public, client, 'original'), positive)
            with patch.object(qualified, 'observe_session', side_effect=AssertionError('launched a client')):
                with self.assertRaisesRegex(ValueError, 'release signer differs'):
                    qualified.validate(directory, other_public, client, 'original', 'unused:1',
                                       expected_release_signer_spki_sha256=expected)
                with self.assertRaisesRegex(ValueError, 'signature does not match'):
                    qualified.validate(directory, public, client, 'original', 'unused:1',
                                       expected_release_signer_spki_sha256=expected)
            gate.write_receipt(receipt, release, private, public)
            session = positive['same_client_session']
            self.assertEqual(session['client_elf_sha256'], positive['trusted_client']['sha256'])
            self.assertEqual(session['packaged_policy_bytes_match'], positive['packaged_policy_bytes_match'])
            self.assertEqual(session['signed_release_build_source_inventory']['status'], 'incomplete')
            self.assertEqual(positive['client_signature_verification'], selected['client_signature_verification'])
            with patch.dict(selected['client_signature_verification'], client_elf_sha256=gate.digest(service)):
                with self.assertRaisesRegex(ValueError, 'different signed trusted client'):
                    check()
            self.assertEqual(positive['public_reference_case'], selected['public_case'])
            teardown = positive['ordinary_worker_teardown']
            self.assertEqual(teardown['service_sha256'], positive['service']['sha256'])
            stack = teardown['retired_decoder_stack']
            self.assertEqual((stack['retired_bytes_at_chat_return'], stack['minimum_overwritten_bytes'],
                              stack['minimum_zero_bytes']), (8168, 256, 88))
            self.assertFalse(stack['all_session_copies_erased'])
            with patch.dict(selected['ordinary_worker_teardown'], service_sha256=gate.digest(client)):
                with self.assertRaisesRegex(ValueError, 'teardown proof selects a different signed service'):
                    check()
            with patch.dict(selected['same_client_session'], client_elf_sha256=gate.digest(service)):
                with self.assertRaisesRegex(ValueError, 'session proof selects'):
                    check()
            comparison = positive['conditional_application_evidence']['signed_callback_source_inventory']
            self.assertEqual(comparison['status'], 'incomplete')
            self.assertEqual(set(comparison['absent']), set(qualified.CALLBACK_SOURCES))
            with patch.dict(conditional, {'client_elf_sha256': gate.digest(service)}):
                with self.assertRaisesRegex(ValueError, 'conditional references differ'):
                    check()
            measured = qualified.validate(directory, public, client, 'original', verify_eif_bytes=True)
            self.assertEqual(measured['eif_byte_measurements']['measurements'], positive['pcrs'])
            self.assertNotIn('bootstrap_components', measured['eif_byte_measurements'])
            self.assertNotIn('measured_bootstrap_supervision', measured)
            with self.assertRaisesRegex(ValueError, 'bootstrap section length differs'):
                qualified.validate(directory, public, client, 'original', verify_eif_bootstrap=True)
            self.assertEqual(measured['eif_measurement_stream']['proof_sha256'],
                             qualified.RECEIPTS[qualified.EIF_MEASUREMENT_STREAM])
            self.assertFalse(measured['live_attestation_checked'])
            contents = qualified.validate(directory, public, client, 'original', verify_eif_payloads=True)
            self.assertNotIn('measured_bootstrap_supervision', positive)
            self.assertNotIn('measured_bootstrap_supervision', contents)
            for report in (positive, measured, contents):
                self.assertNotIn('measured_worker_exit', report)
            boot = {'kernel': eif_payloads.record(parts[0][1]), 'cmdline': eif_payloads.record(parts[1][1]),
                    'init': eif_payloads.record(b'init'), 'nsm.ko': eif_payloads.record(b'module')}
            with patch.dict(selected['eif_bootstrap_profile'], components=boot), \
                    patch.dict(teardown['conditional_completed_cpu_epoch_invalidation'], kernel_sha256=boot['kernel']['sha256'],
                               service_sha256=positive['service']['sha256']), \
                    patch.dict(teardown['conditional_stopped_enclave_epoch_custody'], init_sha256=boot['init']['sha256'],
                               service_sha256=positive['service']['sha256']), \
                    patch.dict(teardown['bootstrap_pid1_supervision'], init_sha256=boot['init']['sha256']), \
                    patch.dict(teardown['conditional_guest_worker_exit'], kernel_sha256=boot['kernel']['sha256'],
                               service_sha256=positive['service']['sha256']), \
                    patch.dict(teardown['conditional_interleaved_epoch_custody'], kernel_sha256=boot['kernel']['sha256'],
                               service_sha256=positive['service']['sha256']), \
                    patch.dict(teardown['conditional_retired_epoch_handoff'], kernel_sha256=boot['kernel']['sha256'],
                               service_sha256=positive['service']['sha256']), \
                    patch.dict(teardown['conditional_guest_worker_page_release'], kernel_sha256=boot['kernel']['sha256'],
                               service_sha256=positive['service']['sha256']), \
                    patch.dict(teardown['conditional_guest_worker_anonymous_pte'], kernel_sha256=boot['kernel']['sha256'],
                               service_sha256=positive['service']['sha256']), \
                    patch.dict(teardown['conditional_guest_worker_context_switch'], kernel_sha256=boot['kernel']['sha256'],
                               service_sha256=positive['service']['sha256']), \
                    patch.dict(teardown['conditional_guest_worker_present_pte'], kernel_sha256=boot['kernel']['sha256'],
                               service_sha256=positive['service']['sha256']):
                matched = qualified.validate(directory, public, client, 'original', verify_eif_bootstrap=True)
                self.assertEqual(selected_maps(selected, matched), selected_maps(selected, selected))
            worker_exit = matched['measured_worker_exit']
            custody = worker_exit['conditional_interleaved_epoch_custody']
            self.assertFalse(custody['physical_erasure'])
            self.assertTrue(custody['foreign_live_epoch_blocks_shared_pfn'])
            handoff = worker_exit['conditional_epoch_handoff']
            self.assertFalse(handoff['deployment_safe_reassignment'])
            self.assertEqual(handoff['number_of_va_pages'],[2,3])
            released = worker_exit['conditional_page_release_and_reallocation']
            self.assertTrue(released['next_anonymous_clear_receives_same_pfn'])
            self.assertFalse(released['observed_reallocation'])
            anonymous = worker_exit['conditional_private_anonymous_fault']
            self.assertTrue(anonymous['published_pte_non_global'])
            self.assertTrue(anonymous['published_frame_matches_cleared_frame'])
            self.assertEqual(anonymous['dc_zva_coverage_bytes'],4096)
            self.assertFalse(anonymous['worker_fault_observed'])
            self.assertEqual((worker_exit['kernel'], worker_exit['signed_service']), (boot['kernel'], positive['service']))
            self.assertEqual((worker_exit['syscall_number'], worker_exit['worker_status_argument']), (94, 0))
            self.assertFalse(worker_exit['worker_exit_observed'])
            binding = matched['measured_bootstrap_supervision']
            self.assertEqual(matched['signed_release_sha256'], positive['signed_release_sha256'])
            self.assertEqual(matched['eif_byte_measurements']['bootstrap_components'], boot)
            self.assertEqual((binding['init'], binding['signed_service']), (boot['init'], positive['service']))
            self.assertEqual(binding['linux_reboot_command'], 0x01234567)
            self.assertIsNone(binding['kernel_restart_outcome'])
            self.assertEqual(contents['eif_byte_measurements']['customer_ramdisk_files']['rootfs/service'],
                             positive['service'])
            self.assertFalse(positive['live_attestation_checked'])
            self.assertNotIn('live_session', positive)
            live = qualified.validate(directory, public, client, 'original', 'fixture.invalid:1')
            self.assertTrue(live['live_attestation_checked'])
            self.assertFalse(live['whole_application_proved'])
            self.assertEqual(live['live_session']['completed_response'], '2 + 2 = 4.')
            self.assertEqual(positive['pcrs'], gate.checked_measurements(pcrs))
            for scoped in ('service_transport_open', 'service_first_request_key_origin', 'client_second_flight', 'first_flight_stream',
                           'attestation_document_to_client', 'client_second_flight_tag', 'application_receipt_verdict',
                           'native_transport_handoff', 'paired_native_sessions'):
                self.assertEqual(positive[scoped], selected[scoped])
                self.assertEqual(live[scoped], positive[scoped])
            self.assertEqual(positive['service_nsm_request'], selected['service_nsm_request'])
            self.assertEqual(live['service_nsm_request'], positive['service_nsm_request'])
            self.assertFalse(live['conditional_application_evidence']['enrolled_callback']['guard_deployment_verified'])
            self.assertFalse(live['conditional_application_evidence']['addressed_callback']['deployment_schedule_verified'])
            self.assertFalse(live['conditional_application_evidence']['public_group_budget']['deployment_law_verified'])
            self.assertFalse(live['conditional_application_evidence']['joint_application_budget']['deployment_bound_verified'])
            self.assertEqual(positive['service_accepted_socket'], selected['service_accepted_socket'])
            self.assertEqual(live['service_accepted_socket'], positive['service_accepted_socket'])
            with self.assertRaisesRegex(ValueError, 'signature'):
                qualified.validate(directory, fixture.key('wrong-key')[1], client, 'original')
            for key, value, message in (
                    ('service_sha256', '00' * 32, 'full original service ELF'),
                    ('client_sha256', '00' * 32, 'selected client ELF'),
                    ('model', {'bytes': 1, 'sha256': '00' * 32}, 'Qwen weights'),
                    ('tokenizer_sha256', '00' * 32, 'tokenizer'),
                    ('tokenizer_files', {'models/tokenizer/bytes.bin': '00' * 32}, 'tokenizer table')):
                with self.subTest(key=key), patch.dict(selected, {key: value}), self.assertRaisesRegex(ValueError, message):
                    check()
            # A valid signature on configuration a Rust client would reject is insufficient.
            def issue(manifest_bytes, policy, change=None, policy_padding=0):
                (directory / 'image/deployment.json').write_bytes(manifest_bytes)
                (directory / 'client-policy.json').write_text(json.dumps(policy) + ' ' * policy_padding)
                data = copy.deepcopy(release)
                data['artifacts'] = {n: gate.record(directory / n) for n in gate.RELEASE_FILES}
                if change:
                    change(data)
                gate.write_receipt(directory / 'release-receipt.json', data, private, public)

            manifest = json.loads((directory / 'image/deployment.json').read_bytes())
            policy = json.loads((directory / 'client-policy.json').read_bytes())
            expected_sources = conditional['enrolled_callback']['ordinary_source_sha256']

            def sign_sources(data, replacement=None):
                inventory = data['build']['inputs']['source']
                for path, sha in expected_sources.items():
                    inventory['files'][path] = {'bytes': (gate.ROOT / path).stat().st_size, 'sha256': sha}
                if replacement:
                    inventory['files']['tee/producer/src/lib.rs']['sha256'] = replacement
                inventory['sha256'] = gate.fingerprint(inventory['files'])

            issue(gate.canonical(manifest), policy, sign_sources)
            result = check()['conditional_application_evidence']['signed_callback_source_inventory']
            self.assertEqual(result['status'], 'matched')
            self.assertEqual(set(result['matched']), set(expected_sources))
            old_producer = 'ca' * 32
            issue(gate.canonical(manifest), policy, lambda d: sign_sources(d, old_producer))
            historical = check()['conditional_application_evidence']
            self.assertEqual(historical['signed_callback_source_inventory']['status'], 'different')
            self.assertEqual(historical['signed_callback_source_inventory']['different_signed_sha256'],
                             {'tee/producer/src/lib.rs': old_producer})
            self.assertEqual(historical['enrolled_callback']['staged_guard_entry'],
                             'enrolled_callback_port::guarded_record')
            for extra in ({'version': True}, {'max_context': 4096}):
                changed = manifest | extra
                issue(gate.canonical(changed), policy | {'manifest': changed})
                gate.validate_release(directory, public, client)
                with self.assertRaisesRegex(ValueError, 'native configuration'):
                    check()
            duplicate = b'{"version":1,' + gate.canonical(manifest).lstrip()[1:]
            issue(duplicate, policy)
            with self.assertRaisesRegex(ValueError, 'duplicate field'):
                check()
            issue(gate.canonical(manifest).decode().encode('utf-16'), policy)
            gate.validate_release(directory, public, client)
            with self.assertRaises(UnicodeDecodeError):
                check()
            for manifest_padding, policy_padding in ((16384, 0), (0, 16384)):
                issue(gate.canonical(manifest) + b' ' * manifest_padding, policy, policy_padding=policy_padding)
                with self.assertRaisesRegex(ValueError, '16 KiB'):
                    check()
            issue(gate.canonical(manifest), policy | {'other_pcr': 'aa' * 48})
            with self.assertRaisesRegex(ValueError, 'native configuration'):
                check()
            issue(gate.canonical(manifest), policy | {'pcr1': 'aa' * 48})
            with self.assertRaisesRegex(ValueError, 'PCR policy'):
                check()

            def wrong_target(data):
                target = 'x86_64-unknown-linux-musl'
                data['build']['inputs']['target'] = target
                data['build']['build_command'] = gate.build_command(target)

            issue(gate.canonical(manifest), policy, wrong_target)
            gate.validate_release(directory, public, client)
            with self.assertRaisesRegex(ValueError, 'ARM64 Linux musl'):
                check()
            issue(gate.canonical(manifest), policy, lambda d: d.pop('trusted_client'))
            gate.validate_release(directory, public)
            with self.assertRaisesRegex(ValueError, 'no signed trusted client'):
                check()
            issue(gate.canonical(manifest), policy)
            (directory / 'service.eif').write_bytes(b'substituted EIF')
            with self.assertRaisesRegex(ValueError, 'artifact changed'):
                check()

            # Re-sign a package in which both PCRs and EIF digest genuinely match
            # the changed ramdisk. The sidecar model remains the expected one.
            changed = dict(payloads, **{'model.bf16': bytes(len(payloads['model.bf16']))})
            altered, alternate_pcrs = payload_sections(parts[3][1], newc(customer_entries(changed)))
            (directory / 'service.eif').write_bytes(fixture_eif(altered))
            approval = {'HashAlgorithm': 'Sha384', **alternate_pcrs}
            (directory / 'measurements.json').write_text(json.dumps({'Measurements': approval}))

            def reinspect(data):
                inspection = data['eif_inspection']
                inspection['eif'] = data['artifacts']['service.eif']
                inspection['description']['Measurements'] = approval

            issue(payloads['deployment.json'], policy | {k.lower(): v for k, v in alternate_pcrs.items()}, reinspect)
            qualified.validate(directory, public, client, 'original', verify_eif_bytes=True)
            with self.assertRaisesRegex(ValueError, 'embedded digest differs: rootfs/model.bf16'):
                qualified.validate(directory, public, client, 'original', verify_eif_payloads=True)


if __name__ == '__main__':
    # The release gate invokes this file directly. Discovery loads the sibling suite separately.
    from test_conditional_application import ConditionalApplicationTests
    from test_qualify_offer import PublicOfferTests
    unittest.main()
