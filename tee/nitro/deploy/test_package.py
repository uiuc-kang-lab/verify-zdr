import importlib.util
import json
import os
import subprocess
from pathlib import Path
import struct
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location('package', Path(__file__).with_name('package.py'))
package = importlib.util.module_from_spec(spec)
spec.loader.exec_module(package)

class PackagingTests(unittest.TestCase):
    def test_copied_artifacts_must_match_previously_checked_hashes(self):
        # Isolate the packaging transaction; signature/source validation has its
        # own adversarial tests in tee/release/test_gate.py. No large model/key.
        for changed in (None, 'service', 'nitro-relay', 'model.bf16'):
            with self.subTest(changed=changed), tempfile.TemporaryDirectory() as directory:
                d = Path(directory)
                service, relay, model = d / 'input-service', d / 'input-relay', d / 'input-model'
                elf = bytearray(120)
                elf[:6] = b'\x7fELF\x02\x01'
                struct.pack_into('<H', elf, 18, 183)
                struct.pack_into('<Q', elf, 32, 64)
                struct.pack_into('<HH', elf, 54, 56, 1)
                struct.pack_into('<I', elf, 64, 1)
                service.write_bytes(elf)
                relay.write_bytes(b'checked-relay')
                model.write_bytes(b'checked-model')
                checked = {'inputs': {'target': 'aarch64-unknown-linux-musl',
                                      'tokenizer_sha256': package.tokenizer_digest()},
                           'binaries': {'nitro-service': package.gate.record(service),
                                        'nitro-relay': package.gate.record(relay)},
                           'model': package.gate.record(model)}
                copyfile = package.shutil.copyfile
                def copying(source, destination):
                    result = copyfile(source, destination)
                    if Path(destination).name == changed:
                        with Path(destination).open('ab') as artifact:
                            artifact.write(b'tampered during copying')
                    return result
                output = d / 'image'
                with patch.object(package.gate, 'validate_build', return_value=checked), \
                     patch.object(package, 'MODEL_BYTES', model.stat().st_size), \
                     patch.object(package, 'MODEL_HASH', package.digest(model)), \
                     patch.object(package.shutil, 'copyfile', side_effect=copying):
                    if changed:
                        with self.assertRaises(ValueError):
                            package.prepare(service, model, output, d / 'receipt', d / 'key', relay)
                    else:
                        package.prepare(service, model, output, d / 'receipt', d / 'key', relay)
                        manifest = json.loads((output / 'deployment.json').read_bytes())
                        self.assertEqual(manifest['version'], 1)
                        self.assertEqual(manifest['executable_sha256'], checked['binaries']['nitro-service']['sha256'])

    def test_packaging_requires_signed_build_and_explicit_trust(self):
        with tempfile.TemporaryDirectory() as directory:
            d = Path(directory)
            with self.assertRaises(ValueError):
                package.prepare(d / 'service', d / 'model', d / 'output')

    def test_elf_requires_static_supported_linux_binary(self):
        with tempfile.TemporaryDirectory() as directory:
            p = Path(directory) / 'service'
            b = bytearray(120)
            b[:6] = b'\x7fELF\x02\x01'
            struct.pack_into('<H', b, 18, 183)
            struct.pack_into('<Q', b, 32, 64)
            struct.pack_into('<HH', b, 54, 56, 1)
            struct.pack_into('<I', b, 64, 1)
            p.write_bytes(b)
            self.assertEqual(package.check_static_elf(p), 'aarch64')
            struct.pack_into('<I', b, 64, 3)
            p.write_bytes(b)
            with self.assertRaises(ValueError): package.check_static_elf(p)
            p.write_bytes(b'not an ELF')
            with self.assertRaises(ValueError): package.check_static_elf(p)

    def test_policy_refuses_debug_or_wrong_digest(self):
        with tempfile.TemporaryDirectory() as directory:
            d = Path(directory)
            manifest, measurements, output = (d / n for n in ('manifest', 'measurements', 'policy'))
            manifest.write_text('{}')
            pcrs = {f'PCR{i}': f'{i+1:02x}' * 48 for i in range(3)}
            pcrs['HashAlgorithm'] = 'Sha384'
            measurements.write_text(json.dumps({'Measurements': pcrs}))
            package.policy(manifest, measurements, output)
            self.assertEqual(json.loads(output.read_text())['pcr2'], '03' * 48)
            pcrs['PCR1'] = '00' * 48
            measurements.write_text(json.dumps({'Measurements': pcrs}))
            with self.assertRaises(ValueError): package.policy(manifest, measurements, output)
            pcrs['PCR1'] = '02' * 48
            pcrs['HashAlgorithm'] = 'Sha256'
            measurements.write_text(json.dumps({'Measurements': pcrs}))
            with self.assertRaises(ValueError): package.policy(manifest, measurements, output)

class LauncherTests(unittest.TestCase):
    def test_only_own_enclave_terminated_on_success_and_relay_failure(self):
        for status in (0, 7):
            with self.subTest(status=status), tempfile.TemporaryDirectory() as directory:
                d = Path(directory)
                log = d / 'calls'
                commands = {
                    'nitro-cli': """#!/bin/sh
printf '%s\\n' "$*" >> "$TEST_LOG"
if [ "$1" = run-enclave ]; then echo '{"EnclaveID":"i-abc-enc123","EnclaveCID":16}'; fi
""",
                    'timeout': '#!/bin/sh\nshift 2\nexec "$@"\n',
                    'nitro-relay': '#!/bin/sh\nexit ' + str(status) + '\n',
                }
                for name, text in commands.items():
                    path = d / name
                    path.write_text(text)
                    path.chmod(0o755)
                env = dict(os.environ, PATH=str(d) + os.pathsep + os.environ['PATH'], TEST_LOG=str(log))
                result = subprocess.run(['bash', str(Path(__file__).with_name('run-once.sh')), str(d)], env=env, capture_output=True)
                self.assertEqual(result.returncode, status, result.stderr)
                calls = log.read_text().splitlines()
                self.assertEqual(len(calls), 2)
                self.assertNotIn('--debug-mode', calls[0])
                self.assertNotIn('--attach-console', calls[0])
                self.assertEqual(calls[1], 'terminate-enclave --enclave-id i-abc-enc123')

if __name__ == '__main__': unittest.main()
