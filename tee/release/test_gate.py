"""Adversarial fixtures for the release gate; keys exist only in temporary dirs."""
import copy
import json
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import gate

MODEL_TEST_PASS = ('running 1 test\ntest real_model_through_encrypted_service ... ok\n'
                   'test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; '
                   '3 filtered out; finished in 1.00s\n')


class GateTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix='release-gate-test-')
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.logs = self.root / 'logs'
        self.logs.mkdir()
        self.binaries = {name: self.root / name for name in ('nitro-service', 'nitro-relay')}
        for name, path in self.binaries.items():
            path.write_bytes(name.encode())
        self.current = {'source': {'dirty': False, 'sha256': 'source'},
                        'dependencies': {'graphs': {'service': ['service']}},
                        'tokenizer_sha256': '11' * 32,
                        'target': 'x86_64-unknown-linux-musl'}
        self.current['source']['files'] = {'tee/boundary/src/lib.rs': {'sha256': '12' * 32}}
        self.current['noise_tools'] = {f'.tools/formal/cryptoverif2.13/{filename}': {'sha256': '34' * 32}
                                       for filename in ('cryptoverif','default.cvl')}
        checks = [self.fixture_check(name, command) for name, command in gate.required_checks(self.root, True)]
        build_log = self.logs / 'release-build.log'
        build_log.write_text('\n'.join(json.dumps({'reason': 'compiler-artifact',
            'package_id': 'fixture-nitro', 'target': {'name': name, 'kind': ['bin']},
            'features': ['service'], 'profile': {'opt_level': '3', 'test': False}})
            for name in self.binaries))
        command = gate.build_command(self.current['target'])
        self.data = {'schema': gate.SCHEMA, 'kind': 'build', 'inputs': copy.deepcopy(self.current),
                     'allow_dirty': False, 'checks': checks, 'build_command': command,
                     'build_result': {'command': command, 'exit_code': 0,
                                      'log': build_log.name, 'log_record': gate.record(build_log)},
                     'compiled_units': gate.compiled_units(build_log),
                     'binaries': {n: gate.record(p) for n, p in self.binaries.items()}}

    def fixture_check(self, name, command):
        path = self.logs / (name + '.log')
        path.write_text(MODEL_TEST_PASS if name == 'encrypted-model-test' else 'fixture successful check\n')
        check = {'name': name, 'command': command, 'exit_code': 0, 'log': path.name, 'log_record': gate.record(path)}
        if name in gate.APPLICATION_PROOFS:
            source = f'proof/{name}/check.py'
            self.current['source']['files'][source] = {'sha256': '56' * 32}
            _, boundary, inputs = gate.APPLICATION_PROOFS[name]
            receipt = {'schema': 1, boundary: {'verified': 2, 'errors': 0},
                       inputs: {source: '56' * 32, 'tee/boundary/src/lib.rs': '12' * 32},
                       'cryptoverif_binary_sha256': '34' * 32, 'default_cvl_sha256': '34' * 32}
            archived = self.logs / (name + '.json')
            archived.write_bytes(gate.canonical(receipt))
            check['proof_record'] = gate.record(archived)
        return check

    def test_component_checks_bind_exact_commands_and_archived_receipts(self):
        names = ('noise-packets', 'attested-receipt', 'adaptive-receipt', 'signed-report',
                 'binding-monitor', 'online-oracle', 'entropy-sampling', 'public-key-sampling')
        for name in names:
            check = next(c for c in self.data['checks'] if c['name'] == name)
            self.assertEqual(check['command'], [gate.sys.executable, f'proof/{name}/check.py'])
            for change in ('omit', 'command', 'digest'):
                data = copy.deepcopy(self.data)
                item = next(c for c in data['checks'] if c['name'] == name)
                if change == 'omit':
                    data['checks'].remove(item)
                elif change == 'command':
                    item['command'] = [gate.sys.executable, '-c', 'pass']
                else:
                    item['proof_record']['sha256'] = '00' * 32
                with self.subTest(name=name, change=change), self.assertRaises(ValueError):
                    self.validate(data=data)

    def test_component_checker_must_create_new_matching_evidence(self):
        name = 'online-oracle'
        proof = self.logs / (name + '-proof') / 'receipt.json'
        proof.parent.mkdir(parents=True)
        archive = self.logs / (name + '.json')
        proof.write_bytes(archive.read_bytes())
        with self.assertRaisesRegex(ValueError, 'regular proof receipt'):
            gate.execute_check(name, [gate.sys.executable, '-c', 'pass'], self.logs, self.root, inputs=self.current)
        source = self.root / 'example-component.json'
        source.write_bytes(archive.read_bytes())
        fresh = [gate.sys.executable, '-c',
                 'import os, shutil, sys; from pathlib import Path; '
                 'shutil.copyfile(sys.argv[1], Path(os.environ["ZDR_PROOF_OUTPUT"]) / "receipt.json")',
                 str(source)]
        observed = gate.execute_check(name, fresh, self.logs, self.root, inputs=self.current)
        self.assertEqual(archive.read_bytes(), source.read_bytes())
        self.assertEqual(observed['proof_record'], gate.record(source))
        (self.logs / (name + '.log')).write_text('fixture successful check\n')
        evidence = json.loads(archive.read_bytes())
        for label, transform in (
            ('source', lambda d: d['inputs'].update({'tee/boundary/src/lib.rs': '00' * 32})),
            ('tool', lambda d: d.update(default_cvl_sha256='00' * 32)),
            ('proof', lambda d: d['verus'].update(errors=1)),
        ):
            bad = copy.deepcopy(evidence)
            transform(bad)
            archive.write_bytes(gate.canonical(bad))
            data = copy.deepcopy(self.data)
            next(c for c in data['checks'] if c['name'] == name)['proof_record'] = gate.record(archive)
            with self.subTest(label=label), self.assertRaises(ValueError):
                self.validate(data=data)

    def validate(self, data=None, current=None):
        gate.validate_build_data(data or self.data, current or self.current,
                                 self.binaries, self.logs, self.root)

    def key(self, name):
        private, public = self.root / (name + '.pem'), self.root / (name + '.pub.pem')
        subprocess.run(['openssl', 'ecparam', '-name', 'prime256v1', '-genkey', '-noout',
                        '-out', str(private)], check=True, capture_output=True)
        subprocess.run(['openssl', 'pkey', '-in', str(private), '-pubout', '-out', str(public)],
                        check=True, capture_output=True)
        return private, public

    def test_unchanged_complete_build_evidence_accepts(self):
        self.validate()

    def test_stale_source_dependency_and_feature_graph_rejected(self):
        for section in ('source', 'dependencies'):
            changed = copy.deepcopy(self.current)
            changed[section]['changed'] = True
            with self.subTest(section=section), self.assertRaises(ValueError):
                self.validate(current=changed)
        changed = copy.deepcopy(self.current)
        changed['dependencies']['graphs']['service'] = ['client', 'service']
        with self.assertRaises(ValueError):
            self.validate(current=changed)

    def test_build_flag_or_compiled_feature_drift_rejected(self):
        data = copy.deepcopy(self.data)
        data['build_command'].remove('--no-default-features')
        with self.assertRaises(ValueError):
            self.validate(data=data)
        log = self.logs / 'release-build.log'
        log.write_text(log.read_text().replace('["service"]', '["client", "service"]'))
        with self.assertRaises(ValueError):
            gate.compiled_units(log)

    def test_dirty_candidate_cannot_authorize_production(self):
        data = copy.deepcopy(self.data)
        data['allow_dirty'] = True
        with self.assertRaises(ValueError):
            self.validate(data=data)
        current = copy.deepcopy(self.current)
        current['source']['dirty'] = True
        data['inputs'] = current
        with self.assertRaises(ValueError):
            self.validate(data=data, current=current)

    def test_missing_failed_or_changed_check_rejected(self):
        for change in ('missing', 'failed', 'command'):
            data = copy.deepcopy(self.data)
            if change == 'missing': data['checks'].pop()
            if change == 'failed': data['checks'][0]['exit_code'] = 1
            if change == 'command': data['checks'][0]['command'] = ['true']
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.validate(data=data)
        (self.logs / self.data['checks'][0]['log']).write_text('changed\n')
        with self.assertRaises(ValueError):
            self.validate()

    def test_assurance_evidence_cannot_be_omitted(self):
        for name in ('attestation-parser-proof-regressions', 'stream-proof-regressions',
                     'attestation-document-proof-regressions', 'loader-entropy-proof-regressions',
                     'assurance-inventory', 'crypto-receipt-reduction', 'noise-computational-proof',
                     'crypto-buffer-bridge-proof-regressions', 'crypto-proof-reuse-checker-tests',
                     'curve-proof-reuse-checker-tests', 'native-wipe-checker-tests',
                     'application-release-tests'):
            self.assertIn(name, [c['name'] for c in self.data['checks']])
            data = copy.deepcopy(self.data)
            data['checks'] = [c for c in data['checks'] if c['name'] != name]
            with self.subTest(check=name), self.assertRaises(ValueError):
                self.validate(data=data)

    def test_native_wipe_requires_fresh_machine_check_on_arm64(self):
        for system, machine in (('Darwin', 'arm64'), ('Linux', 'aarch64'), ('Linux', 'arm64')):
            with self.subTest(system=system, machine=machine), \
                    patch.object(gate.platform, 'system', return_value=system), \
                    patch.object(gate.platform, 'machine', return_value=machine):
                expected = gate.required_checks(self.root, True)
                self.assertEqual(dict(expected)['native-wipe-machine-proof'],
                                 [gate.sys.executable, 'proof/native-wipe/check.py'])
                data = copy.deepcopy(self.data)
                data['checks'] = [self.fixture_check(name, command) for name, command in expected]
                self.validate(data=data)
                for change in ('missing', 'failed', 'existing-artifact'):
                    altered = copy.deepcopy(data)
                    check = next(c for c in altered['checks'] if c['name'] == 'native-wipe-machine-proof')
                    if change == 'missing': altered['checks'].remove(check)
                    if change == 'failed': check['exit_code'] = 1
                    if change == 'existing-artifact': check['command'] += ['--artifact', 'old-service']
                    with self.subTest(change=change), self.assertRaises(ValueError):
                        self.validate(data=altered)

    def test_native_wipe_checker_tests_run_without_arm64_machine_claim(self):
        for system in ('Darwin', 'Linux'):
            with self.subTest(system=system), \
                    patch.object(gate.platform, 'system', return_value=system), \
                    patch.object(gate.platform, 'machine', return_value='x86_64'):
                checks = dict(gate.required_checks(self.root))
                self.assertEqual(checks['native-wipe-checker-tests'],
                                 [gate.sys.executable, '-m', 'unittest', 'discover',
                                  '-s', 'proof/native-wipe', '-p', 'test_*.py'])
                self.assertNotIn('native-wipe-machine-proof', checks)

    def test_host_pilot_is_not_a_linux_compiler_certificate(self):
        with patch.object(gate.platform, 'system', return_value='Linux'), \
                patch.object(gate.platform, 'machine', return_value='aarch64'):
            names = dict(gate.required_checks(self.root))
            self.assertNotIn('compiler-instruction-pilot', names)
            self.assertIn('compiler-linux-arm64-pilot', names)
            self.assertIn('nsm-tests', names)
        with patch.object(gate.platform, 'system', return_value='Darwin'), \
                patch.object(gate.platform, 'machine', return_value='arm64'):
            self.assertIn('compiler-instruction-pilot', dict(gate.required_checks(self.root)))
            self.assertIn('compiler-linux-arm64-pilot', dict(gate.required_checks(self.root)))
        with patch.object(gate.platform, 'system', return_value='Linux'), \
                patch.object(gate.platform, 'machine', return_value='x86_64'):
            names = dict(gate.required_checks(self.root))
            self.assertNotIn('compiler-instruction-pilot', names)
            self.assertNotIn('compiler-linux-arm64-pilot', names)

    def test_changed_binary_or_build_log_rejected(self):
        self.binaries['nitro-service'].write_bytes(b'substituted')
        with self.assertRaises(ValueError):
            self.validate()
        self.binaries['nitro-service'].write_bytes(b'nitro-service')
        (self.logs / 'release-build.log').write_text('substituted')
        with self.assertRaises(ValueError):
            self.validate()

    def test_model_check_requires_exact_named_executed_test(self):
        rejected = [
            'running 0 tests\ntest result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; '
            '4 filtered out; finished in 0.00s\n',
            MODEL_TEST_PASS.replace('... ok', '... ignored').replace('1 passed', '0 passed'),
            MODEL_TEST_PASS.replace(gate.MODEL_TEST, 'some_other_test'),
            MODEL_TEST_PASS + MODEL_TEST_PASS,
        ]
        for output in [MODEL_TEST_PASS, *rejected]:
            command = [gate.sys.executable, '-c', 'print(' + repr(output) + ')']
            if output == MODEL_TEST_PASS:
                gate.execute_check('encrypted-model-test', command, self.logs, self.root)
            else:
                with self.subTest(output=output), self.assertRaises(ValueError):
                    gate.execute_check('encrypted-model-test', command, self.logs, self.root)
        # Even a receipt recording the zero-test log's current hash must fail.
        log = self.logs / 'encrypted-model-test.log'
        log.write_text(rejected[0])
        for check in self.data['checks']:
            if check['name'] == 'encrypted-model-test':
                check['log_record'] = gate.record(log)
        with self.assertRaises(ValueError):
            self.validate()

    def test_signature_binds_receipt_and_explicit_trust_key(self):
        private, public = self.key('operator')
        _, wrong = self.key('wrong')
        path = self.root / 'receipt.json'
        gate.write_receipt(path, self.data, private, public)
        gate.verify_signature(path, public)
        for key in (None, wrong):
            with self.assertRaises(ValueError):
                gate.verify_signature(path, key)
        changed = copy.deepcopy(self.data)
        changed['allow_dirty'] = True
        path.write_bytes(gate.canonical(changed))
        with self.assertRaises(ValueError):
            gate.verify_signature(path, public)

    def test_unsigned_and_duplicate_json_receipts_rejected(self):
        path = self.root / 'receipt.json'
        gate.write_receipt(path, self.data)
        _, public = self.key('operator')
        with self.assertRaises(ValueError):
            gate.verify_signature(path, public)
        path.write_text('{"schema":"confined-release-v1","kind":"build","kind":"check"}\n')
        with self.assertRaises(ValueError):
            gate.read_receipt(path)

    def test_source_inventory_includes_ignored_rust_tables_and_configs(self):
        repo = self.root / 'repo'
        repo.mkdir()
        subprocess.run(['git', 'init', '-q', str(repo)], check=True)
        (repo / '.gitignore').write_text('*.generated.rs\ntarget/\n')
        (repo / 'src').mkdir()
        (repo / 'src/hidden.generated.rs').write_text('const INPUT: u8 = 1;')
        (repo / 'src/target').mkdir()
        (repo / 'src/target/input.rs').write_text('const NESTED: u8 = 1;')
        (repo / 'models').mkdir()
        (repo / 'models/public.bin').write_bytes(b'table')
        (repo / '.cargo').mkdir()
        (repo / '.cargo/config.toml').write_text('[build]\n')
        subprocess.run(['git', '-C', str(repo), 'add', '.'], check=True)
        subprocess.run(['git', '-C', str(repo), '-c', 'user.email=fixture@example.test',
                        '-c', 'user.name=Fixture', 'commit', '-qm', 'fixture'], check=True)
        before = gate.source_inventory(repo)
        self.assertTrue(before['dirty'], 'ignored untracked inputs must not masquerade as clean Git sources')
        for name in ('src/hidden.generated.rs', 'src/target/input.rs',
                     'models/public.bin', '.cargo/config.toml'):
            self.assertIn(name, before['files'])
        for directory in ('tee/boundary/target', 'tee/producer/target',
                          'proof/crypto-reuse/adapter/target'):
            output = repo / directory
            output.mkdir(parents=True)
            (output / 'proof.log').write_text('verification results: fixture\n')
        self.assertEqual(before['sha256'], gate.source_inventory(repo)['sha256'],
                         'known proof output directories must not invalidate their own receipt')
        (repo / 'src/hidden.generated.rs').write_text('const INPUT: u8 = 2;')
        self.assertNotEqual(before['sha256'], gate.source_inventory(repo)['sha256'])

    def test_source_symlinks_fail_instead_of_hiding_outside_inputs(self):
        repo = self.root / 'sources'
        repo.mkdir()
        (repo / 'outside.rs').symlink_to(self.binaries['nitro-service'])
        with self.assertRaises(ValueError):
            gate.tree_files(repo)

    def test_root_only_dependencies_and_features_are_inventoried(self):
        repo, dependency = self.root / 'repo', self.root / 'root-test-dependency'
        repo.mkdir()
        dependency.mkdir()
        (dependency / 'Cargo.toml').write_text('[package]\nname="root-only"\n')
        (dependency / 'lib.rs').write_text('pub const VALUE: u8 = 1;')
        def metadata(name, directory, features):
            return {'packages': [{'id': name, 'name': name, 'version': '1.0.0',
                                   'source': None, 'manifest_path': str(directory / 'Cargo.toml')}],
                    'resolve': {'nodes': [{'id': name, 'features': features, 'dependencies': []}]}}
        tee = metadata('tee-fixture', repo, [])
        root = metadata('root-only', dependency, ['float'])
        with patch.object(gate, 'run', side_effect=[json.dumps(tee), json.dumps(root)]):
            inventory = gate.dependency_inventory(repo)
        self.assertEqual([p['name'] for p in inventory['trees']], ['root-only'])
        self.assertIn('lib.rs', inventory['trees'][0]['files'])
        self.assertEqual(inventory['graphs']['root_checks'][0]['features'], ['float'])

    def test_environment_feature_overrides_are_rejected(self):
        for key, value in {'RUSTFLAGS': '--cfg feature="dangerous"',
                           'LIBRARY_PATH': '/outside/unrecorded-libraries',
                           'CPATH': '/outside/unrecorded-headers',
                           'RUSTC_BOOTSTRAP': '1'}.items():
            with self.subTest(key=key), patch.dict(os.environ, {key: value}):
                with self.assertRaises(ValueError):
                    gate.checked_environment(self.root)

    def test_native_wipe_tool_location_is_bound_and_empty_override_rejected(self):
        with patch.dict(os.environ, {'CARGO_HOME': str(self.root / 'cargo-home')}, clear=True):
            before = gate.checked_environment(self.root)
            self.assertEqual(before['ZDR_NATIVE_WIPE_TOOLS'],
                             str((self.root / '.tools/crypto-reuse/curves').resolve()))
            for location in ('relative-tools', str(self.root / 'isolated-tools')):
                with patch.dict(os.environ, {'ZDR_NATIVE_WIPE_TOOLS': location}):
                    after = gate.checked_environment(self.root)
                self.assertEqual(after['ZDR_NATIVE_WIPE_TOOLS'], str((self.root / location).resolve()))
                current = copy.deepcopy(self.current)
                current['environment'] = before
                data = copy.deepcopy(self.data)
                data['inputs'] = copy.deepcopy(current)
                self.validate(data=data, current=current)
                current['environment'] = after
                with self.assertRaises(ValueError):
                    self.validate(data=data, current=current)
            for empty in ('', '  '):
                with patch.dict(os.environ, {'ZDR_NATIVE_WIPE_TOOLS': empty}), self.assertRaises(ValueError):
                    gate.checked_environment(self.root)

    def test_native_wipe_gmp_path_binding_keeps_general_library_override_forbidden(self):
        with patch.dict(os.environ, {'CARGO_HOME': str(self.root / 'cargo-home')}, clear=True):
            before = gate.checked_environment(self.root)
            self.assertIsNone(before['ZDR_NATIVE_WIPE_GMP_ARCHIVE'])
            for location in ('native/libgmp.a', str(self.root / 'isolated/libgmp.a')):
                with patch.dict(os.environ, {'ZDR_NATIVE_WIPE_GMP_ARCHIVE': location}):
                    after = gate.checked_environment(self.root)
                    with patch.dict(os.environ, {'LIBRARY_PATH': str(self.root / 'unrecorded')}), \
                            self.assertRaises(ValueError):
                        gate.checked_environment(self.root)
                self.assertEqual(after['ZDR_NATIVE_WIPE_GMP_ARCHIVE'], str((self.root / location).resolve()))
                current = copy.deepcopy(self.current)
                current['environment'] = before
                data = copy.deepcopy(self.data)
                data['inputs'] = copy.deepcopy(current)
                self.validate(data=data, current=current)
                current['environment'] = after
                with self.assertRaises(ValueError):
                    self.validate(data=data, current=current)
            for empty in ('', '  '):
                with patch.dict(os.environ, {'ZDR_NATIVE_WIPE_GMP_ARCHIVE': empty}), self.assertRaises(ValueError):
                    gate.checked_environment(self.root)

    def release_fixture(self):
        directory = self.root / 'release'
        (directory / 'image').mkdir(parents=True)
        for name in gate.RELEASE_FILES:
            (directory / name).write_bytes(name.encode())
        model = gate.record(directory / 'image/model.bf16')
        build = copy.deepcopy(self.data)
        build['model'] = model
        build['binaries'] = {'nitro-service': gate.record(directory / 'image/service'),
                             'nitro-relay': gate.record(directory / 'nitro-relay')}
        build['inputs']['source']['files'] = {
            'tee/nitro/deploy/Dockerfile': gate.record(directory / 'image/Dockerfile'),
            'models/LICENSE-QWEN': gate.record(directory / 'image/MODEL-LICENSE'),
        }
        manifest = {'version': 1, 'executable_sha256': build['binaries']['nitro-service']['sha256'],
                    'model_sha256': model['sha256'], 'model_bytes': model['bytes'],
                    'tokenizer_sha256': '11' * 32}
        pcrs = {f'PCR{i}': f'{i+1:02x}' * 48 for i in range(3)}
        pcrs['HashAlgorithm'] = 'Sha384'
        policy = {'manifest': manifest, **{f'pcr{i}': pcrs[f'PCR{i}'] for i in range(3)}}
        (directory / 'image/deployment.json').write_text(json.dumps(manifest))
        (directory / 'client-policy.json').write_text(json.dumps(policy))
        (directory / 'measurements.json').write_text(json.dumps({'Measurements': pcrs}))
        return directory, build, manifest, policy, pcrs

    def description(self, pcrs):
        return {'EifVersion': 4, 'IsSigned': False, 'CheckCRC': True, 'Measurements': pcrs}

    def test_eif_inspection_rejects_mismatch_invalid_crc_and_changed_bytes(self):
        directory, _, _, _, pcrs = self.release_fixture()
        description = self.description(pcrs)
        with patch.object(gate, 'run', return_value=json.dumps(description)) as command:
            inspection = gate.inspect_eif(directory)
        command.assert_called_once_with(gate.EIF_INSPECT_COMMAND, directory)
        gate.validate_eif_inspection(directory, inspection)
        for invalid in (dict(description, CheckCRC=False),
                        {k: v for k, v in description.items() if k != 'CheckCRC'},
                        dict(description, IsSigned=True),
                        dict(description, IsSigned=True, SignatureCheck=False)):
            with self.subTest(description=invalid), patch.object(gate, 'run', return_value=json.dumps(invalid)):
                with self.assertRaises(ValueError):
                    gate.inspect_eif(directory)
        mismatched = copy.deepcopy(inspection)
        mismatched['description']['Measurements']['PCR0'] = 'aa' * 48
        with self.assertRaises(ValueError):
            gate.validate_eif_inspection(directory, mismatched)
        with patch.object(gate, 'run', side_effect=subprocess.CalledProcessError(1, gate.EIF_INSPECT_COMMAND)):
            with self.assertRaises(subprocess.CalledProcessError):
                gate.inspect_eif(directory)
        def replace_during_inspection(*args):
            (directory / 'service.eif').write_bytes(b'replaced during inspection')
            return json.dumps(description)
        with patch.object(gate, 'run', side_effect=replace_during_inspection):
            with self.assertRaises(ValueError):
                gate.inspect_eif(directory)
        with self.assertRaises(ValueError):
            gate.validate_eif_inspection(directory, inspection)

    def test_measurement_hash_spelling_accepts_aws_cli_and_rejects_other_algorithms(self):
        pcrs = {f'PCR{i}': '12' * 48 for i in range(3)}
        for algorithm in ('Sha384', 'Sha384 { ... }'):
            self.assertEqual(gate.checked_measurements(dict(pcrs, HashAlgorithm=algorithm)), pcrs)
        for algorithm in ('Sha256', 'Sha384-unverified', '', None):
            with self.subTest(algorithm=algorithm), self.assertRaises(ValueError):
                gate.checked_measurements(dict(pcrs, HashAlgorithm=algorithm))

    def test_finalize_requires_inspected_eif_and_offline_acceptance_preserves_it(self):
        directory, build, _, _, pcrs = self.release_fixture()
        private, public = self.key('release')
        receipt = self.root / 'build.json'
        receipt.write_bytes(gate.canonical(build))
        args = SimpleNamespace(directory=directory, receipt=receipt, verification_key=public,
                               signing_key=private, trusted_client=None)
        mismatched = self.description(dict(pcrs, PCR1='aa' * 48))
        with patch.object(gate, 'validate_build', return_value=build), \
                patch.object(gate, 'tool_record', return_value={'fixture': True}), \
                patch.object(gate, 'run', return_value=json.dumps(mismatched)):
            with self.assertRaises(ValueError):
                gate.finalize(args)
        self.assertFalse((directory / 'release-receipt.json').exists())
        with patch.object(gate, 'validate_build', return_value=build), \
                patch.object(gate, 'tool_record', return_value={'fixture': True}), \
                patch.object(gate, 'run', return_value=json.dumps(self.description(pcrs))):
            gate.finalize(args)
        with patch.object(gate, 'run', side_effect=AssertionError('offline acceptance must not run Nitro CLI')):
            accepted = gate.validate_release(directory, public)
        self.assertEqual(accepted['eif_inspection']['eif'], gate.record(directory / 'service.eif'))

    def test_pair_client_and_enclave_in_one_signed_release(self):
        directory, build, _, _, pcrs = self.release_fixture()
        private, public = self.key('release')
        client = self.root / 'nitro-client'
        client.write_bytes(b'approved client')
        receipt = self.root / 'build-receipt.json'
        receipt.write_bytes(gate.canonical(build))
        args = SimpleNamespace(directory=directory, receipt=receipt, verification_key=public,
                               signing_key=private, trusted_client=client)
        def replace_client(*unused):
            client.write_bytes(b'changed client!')
            return json.dumps(self.description(pcrs))
        with patch.object(gate, 'validate_build', return_value=build), \
                patch.object(gate, 'tool_record', return_value={'fixture': True}):
            with patch.object(gate, 'run', side_effect=replace_client), \
                    self.assertRaisesRegex(ValueError, 'changed during final validation'):
                gate.finalize(args)
            self.assertFalse((directory / 'release-receipt.json').exists())
            client.write_bytes(b'approved client')
            with patch.object(gate, 'run', return_value=json.dumps(self.description(pcrs))):
                gate.finalize(args)
        accepted = gate.validate_release(directory, public, client)
        self.assertEqual(accepted['trusted_client'], gate.record(client))
        with self.assertRaisesRegex(ValueError, 'requires the trusted client'):
            gate.validate_release(directory, public)
        client.write_bytes(b'changed client!')
        with self.assertRaisesRegex(ValueError, 'differs from the signed release'):
            gate.validate_release(directory, public, client)
        signed = directory / 'release-receipt.json'
        accepted['trusted_client'] = gate.record(client)
        signed.write_bytes(gate.canonical(accepted))
        with self.assertRaisesRegex(ValueError, 'signature'):
            gate.validate_release(directory, public, client)
        del accepted['trusted_client']
        gate.write_receipt(signed, accepted, private, public)
        with self.assertRaisesRegex(ValueError, 'no signed trusted client'):
            gate.validate_release(directory, public, client)
        gate.validate_release(directory, public)

    def test_final_receipt_rejects_tampered_artifacts_and_policy_substitution(self):
        private, public = self.key('release')
        directory, build, manifest, policy, pcrs = self.release_fixture()
        receipt = directory / 'release-receipt.json'
        data = {'schema': gate.SCHEMA, 'kind': 'release', 'build': build,
                'artifacts': {name: gate.record(directory / name) for name in gate.RELEASE_FILES},
                'eif_inspection': {'command': gate.EIF_INSPECT_COMMAND, 'exit_code': 0,
                                   'eif': gate.record(directory / 'service.eif'),
                                   'description': self.description(pcrs)}}
        gate.write_receipt(receipt, data, private, public)
        gate.validate_release(directory, public)
        without_inspection = copy.deepcopy(data)
        del without_inspection['eif_inspection']
        gate.write_receipt(receipt, without_inspection, private, public)
        with self.assertRaises(ValueError):
            gate.validate_release(directory, public)
        gate.write_receipt(receipt, data, private, public)
        for artifact in ('image/Dockerfile', 'image/MODEL-LICENSE'):
            p = directory / artifact
            original = p.read_bytes()
            p.write_bytes(b'altered recipe/license')
            with self.subTest(artifact=artifact), self.assertRaises(ValueError):
                gate.validate_artifact_relationships(directory, build)
            p.write_bytes(original)
        manifest['tokenizer_sha256'] = 'aa' * 32
        (directory / 'image/deployment.json').write_text(json.dumps(manifest))
        with self.assertRaises(ValueError):
            gate.validate_artifact_relationships(directory, build)
        manifest['tokenizer_sha256'] = '11' * 32
        (directory / 'image/deployment.json').write_text(json.dumps(manifest))
        (directory / 'service.eif').write_bytes(b'replacement EIF')
        with self.assertRaises(ValueError):
            gate.validate_release(directory, public)
        policy['pcr0'] = 'aa' * 48
        (directory / 'client-policy.json').write_text(json.dumps(policy))
        with self.assertRaises(ValueError):
            gate.validate_artifact_relationships(directory, build)


if __name__ == '__main__':
    unittest.main()
