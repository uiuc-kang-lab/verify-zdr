"""Check checkpoint descriptor custody and rejection before authentication."""
import errno
import fcntl
import hashlib
import json
import os
import socket
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch

from immutable_checkpoint import CONTENT_SEALS, immutable_checkpoint, require_immutable


class Tests(unittest.TestCase):
    def setUp(self):
        self.body = bytes(range(251)) * 9000
        self.digest = hashlib.sha256(self.body).hexdigest()
        self.source = os.memfd_create('checkpoint-control', os.MFD_ALLOW_SEALING | os.MFD_CLOEXEC)
        self.addCleanup(os.close, self.source)
        self.path = Path(f'/proc/self/fd/{self.source}')
        with self.path.open('wb') as data:
            data.write(self.body)

    def test_sealed_descriptor_handoff(self):
        fcntl.fcntl(self.source, fcntl.F_ADD_SEALS, CONTENT_SEALS)
        with tempfile.TemporaryDirectory() as tmp:
            name = Path(tmp) / 'weights'
            name.symlink_to(self.path)
            with immutable_checkpoint(name, len(self.body), self.digest) as fd:
                self.assertFalse(os.get_inheritable(fd))
                self.assertEqual(os.fstat(fd).st_ino, os.fstat(self.source).st_ino)
                self.assertEqual(os.lseek(fd, 0, os.SEEK_CUR), 0)
                name.unlink()
                name.write_bytes(b'replacement')
                for change in (lambda: os.pwrite(self.source, b'x', 0),
                               lambda: os.ftruncate(self.source, len(self.body) - 1),
                               lambda: os.ftruncate(self.source, len(self.body) + 1)):
                    with self.assertRaises(PermissionError):
                        change()
                program = 'import hashlib,sys; print(hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest())'
                result = subprocess.check_output([sys.executable, '-c', program, f'/proc/self/fd/{fd}'],
                                                 pass_fds=(fd,), text=True)
                self.assertEqual(result.strip(), self.digest)
            with self.assertRaises(OSError):
                os.fstat(fd)

    def test_launch_handoff(self):
        from checkpoint_socket import received_checkpoint
        from development_profiles import DISPATCH_COVER, PROFILES
        with patch.object(sys, "path", list(sys.path)):
            import session

        profile, = (p for p in PROFILES if p.client == DISPATCH_COVER)
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            client = base / 'client'
            pins = {client: profile.client, base/'service.eif': profile.image, base/'client-policy.json': profile.policy}

            def observe_launch(command, **kwargs):
                host = Path(command[2])
                text = host.read_text()
                self.assertIn("'--reference-checkpoint-socket','/checkpoint-port/checkpoint.sock'", text)
                self.assertIn(str(host.parent/'checkpoint-port') + ':/checkpoint-port:ro', text)
                with received_checkpoint(host.parent/'checkpoint-port/checkpoint.sock') as path:
                    received_fd = int(path.name)
                    self.assertFalse(os.get_inheritable(received_fd))
                    with immutable_checkpoint(path, len(self.body), self.digest) as checked:
                        self.assertEqual(os.fstat(checked).st_ino, os.fstat(self.source).st_ino)

            with patch.object(session.native, 'sha', side_effect=lambda path: pins[path]), \
                    patch.object(session.subprocess, 'run', side_effect=observe_launch) as command:
                options = dict(checkpoint_seconds=210, gate_publication=True, addressed_reference=base/'reference',
                               reference_checkpoint=self.path)
                with self.assertRaises(ValueError):
                    session.launch(base, client, base/'result', **options)
                command.assert_not_called()
                fcntl.fcntl(self.source, fcntl.F_ADD_SEALS, CONTENT_SEALS)
                session.launch(base, client, base/'result', **options)
                command.assert_called_once()

    def test_unclaimed_handoff_cancels(self):
        from checkpoint_socket import offer_checkpoint

        fcntl.fcntl(self.source, fcntl.F_ADD_SEALS, CONTENT_SEALS)
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp) / 'offered'
            with self.assertRaisesRegex(ValueError, 'without receiving'):
                with offer_checkpoint(self.path, directory):
                    pass
            self.assertFalse(directory.exists())
            with self.assertRaisesRegex(RuntimeError, 'launch failed'):
                with offer_checkpoint(self.path, directory):
                    raise RuntimeError('launch failed')
            self.assertFalse(directory.exists())

    def test_handoff_rejects_bad_descriptor_count(self):
        from checkpoint_socket import received_checkpoint

        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'bad.sock'
            with socket.socket(socket.AF_UNIX, socket.SOCK_SEQPACKET) as server:
                server.bind(str(path))
                server.listen(1)

                def send_bad():
                    with server.accept()[0] as peer:
                        peer.sendmsg([b'M'], [(socket.SOL_SOCKET, socket.SCM_RIGHTS,
                                              struct.pack('=ii', self.source, self.source))])

                before = len(os.listdir('/proc/self/fd'))
                worker = threading.Thread(target=send_bad)
                worker.start()
                try:
                    with self.assertRaises(ValueError), received_checkpoint(path):
                        self.fail('accepted two descriptors')
                finally:
                    worker.join()
                self.assertEqual(len(os.listdir('/proc/self/fd')), before)

    def test_source_requirements(self):
        # A fixed length alone still permits writes through other descriptors.
        fcntl.fcntl(self.source, fcntl.F_ADD_SEALS, fcntl.F_SEAL_GROW | fcntl.F_SEAL_SHRINK)
        with patch('immutable_checkpoint.os.pread', side_effect=AssertionError('read before seals')):
            with self.assertRaises(ValueError), immutable_checkpoint(self.path, len(self.body), self.digest):
                self.fail('yielded mutable checkpoint')
        fcntl.fcntl(self.source, fcntl.F_ADD_SEALS, fcntl.F_SEAL_WRITE)
        for size, digest in ((len(self.body) - 1, self.digest), (len(self.body), '0' * 64)):
            with self.assertRaises(ValueError), immutable_checkpoint(self.path, size, digest):
                self.fail('yielded unenrolled bytes')
        with tempfile.TemporaryDirectory() as tmp:
            ordinary = Path(tmp) / 'plain'
            ordinary.write_bytes(self.body)
            with self.assertRaises(ValueError), immutable_checkpoint(ordinary, len(self.body), self.digest):
                self.fail('yielded mutable regular file')

    def test_candidate_validated_path_replay_uses_same_ordinary_model_as_launch(self):
        from contextlib import ExitStack
        import addressed_reference as reference
        from canonical_candidate_profile import CLIENT
        from development_profiles import DISPATCH_COVER
        from replay_session import packets, read_frames

        fixture = Path(__file__).parent/"dispatcher-cover-absolute-wait-fixture"
        def load(name):
            return json.loads((fixture/name).read_bytes())
        record, policy = load("addressed-reference.json"), load("policy.json")
        summary, result = load("summary.json"), load("replay.json")
        record["reference_images"] = {"executable":"sealed-memfd","checkpoint":"validated-path"}
        with ExitStack() as stack:
            root = Path(stack.enter_context(tempfile.TemporaryDirectory()))
            packaged = root/"target/padded-successor-image/model.bf16"
            packaged.parent.mkdir(parents=True)
            packaged.write_bytes(self.body)
            stack.enter_context(patch.object(reference, "__file__", str(root/"proof/v3/addressed_reference.py")))
            stack.enter_context(patch.object(reference, "WEIGHTS", self.digest))
            record["weights"] = policy["manifest"]["model_sha256"] = self.digest
            (root/"policy.json").write_text(json.dumps(policy))
            stack.enter_context(patch.object(sys, "path", [str(fixture.parents[2]/"tee/release"), *sys.path]))
            from observer_tcp_returns import replay
            trace = replay(load("socket-returns.json"), packets(read_frames((fixture/"public-frames.bin").read_bytes())))
            # Stub only reference computation. Keep real snapshot hashing, path
            # resolution, archived event checks, and their per-role selection.
            binary = root/"binary"
            binary.write_bytes(b"test reference")
            pin = reference.digest(binary)
            stack.enter_context(patch.object(reference, "REFERENCE_BUILDS", {pin}))
            record["binary"] = pin
            (root/"addressed-reference.json").write_text(json.dumps(record))
            prepare = stack.enter_context(patch.object(reference, "prepare_record",return_value=bytes.fromhex(record["record_hex"])))
            stack.enter_context(patch.object(reference, "decode_record",return_value=bytes.fromhex(record["answer_hex"])))
            prompt = "Привет!".encode()
            args = (root,result,dict(summary,client_sha256=CLIENT),prompt,binary,trace)
            answer = reference.check(*args,candidate_cover=True)
            self.assertEqual(answer["decoded_private_answer"],record["answer"])
            self.assertEqual(prepare.call_args.args[1:3],(packaged,prompt))
            with self.assertRaisesRegex(ValueError,"immutable direct checkpoint capture"):
                reference.check(*args,reference_checkpoint=packaged,candidate_cover=True)
            with self.assertRaises(FileNotFoundError):
                reference.check(root,result,dict(summary,client_sha256=DISPATCH_COVER),prompt,binary,trace)
            packaged.write_bytes(b"different model")
            with self.assertRaisesRegex(ValueError,"different private replay model"):
                reference.check(*args,candidate_cover=True)
            self.assertEqual(prepare.call_count,1)

    def test_strict_replay_profile(self):
        from development_profiles import DISPATCH_COVER, DISPATCH_REAL
        from replay_session import check_immutable_direct_checkpoint

        checkpoint = {"publication_delay_ns": 2_000_000}
        images = {"executable": "sealed-memfd", "checkpoint": "immutable-fd"}
        direct = {"reference_images": images, "immutable_checkpoint_recomputed": True}
        check_immutable_direct_checkpoint(DISPATCH_COVER, checkpoint, direct)
        for client, event, profile in (
                (DISPATCH_REAL, checkpoint, direct), (DISPATCH_COVER, {}, direct),
                (DISPATCH_COVER, checkpoint, {}), (DISPATCH_COVER, checkpoint, dict(direct, standby_worker={})),
                (DISPATCH_COVER, checkpoint, {"reference_images": images}),
                (DISPATCH_COVER, checkpoint, {"reference_images": dict(images, checkpoint="validated-path")})):
            with self.assertRaises(ValueError):
                check_immutable_direct_checkpoint(client, event, profile)

    def test_paired_replay_uses_selected_source_only_on_cover(self):
        from compare_cover_transport import compare
        from development_profiles import FIXTURE_CASES

        root = Path(__file__).parent
        arms = [root / f'dispatcher-{role}-absolute-wait-fixture' for role in ('genuine', 'cover')]
        images = {"executable": "sealed-memfd", "checkpoint": "immutable-fd"}
        calls = []

        def checked_arm(verifier, arm, **options):
            result = json.loads((arm/'replay.json').read_bytes())
            calls.append((arm, options.get('reference_checkpoint'), options.get('require_immutable_direct_checkpoint')))
            if arm == arms[1]:
                result['addressed_reference']['reference_images'] = images
            return result

        with patch('compare_cover_transport.replay', side_effect=checked_arm), patch.object(
                sys, 'path', [str(root.parents[1] / 'tee/release'), *sys.path]):
            result = compare(None, *arms, private_prompt=FIXTURE_CASES['cyrillic'][0].encode(),
                             reference_checkpoint=self.path)
        self.assertEqual(calls, [(arms[0], None, None), (arms[1], self.path, True)])
        self.assertEqual(result['cover_reference_images'], images)

    def test_verity_ioctl_contract(self):
        def measurement(fd, cmd, buffer, mutate):
            self.assertEqual(cmd, 0xc0046686)
            self.assertEqual(buffer[:4], struct.pack('=HH', 0, 64))
            struct.pack_into('=HH', buffer, 0, algorithm, size)
            return 0

        with patch('immutable_checkpoint.fcntl.fcntl', side_effect=OSError(errno.EINVAL, 'no seals')):
            with patch('immutable_checkpoint.filesystem_type', return_value=0x65735546), \
                    patch('immutable_checkpoint.fcntl.ioctl', side_effect=AssertionError('untrusted ioctl')):
                with self.assertRaises(ValueError):
                    require_immutable(self.source)
            with patch('immutable_checkpoint.filesystem_type', return_value=0xef53), \
                    patch('immutable_checkpoint.fcntl.ioctl', side_effect=measurement):
                for algorithm, size in ((1, 32), (2, 64)):
                    require_immutable(self.source)
                for algorithm, size in ((0, 32), (1, 64), (2, 32)):
                    with self.assertRaises(ValueError):
                        require_immutable(self.source)


if __name__ == '__main__':
    unittest.main()
