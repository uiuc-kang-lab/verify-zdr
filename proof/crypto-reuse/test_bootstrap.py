"""Local archive/Git fixtures; no network or real toolchain mutation."""
import io
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import bootstrap


NAME = 'lean-fixture'


def archive(entries=None):
    entries = entries if entries is not None else [
        (NAME, 'directory', ''),
        (NAME + '/bin', 'directory', ''),
        (NAME + '/bin/lean', 'file', b'fixture executable\n'),
        (NAME + '/bin/lean-copy', 'hardlink', NAME + '/bin/lean'),
        (NAME + '/bin/lean-link', 'symlink', 'lean'),
    ]
    out = io.BytesIO()
    with tarfile.open(fileobj=out, mode='w') as tf:
        for name, kind, contents in entries:
            info = tarfile.TarInfo(name)
            if kind == 'directory':
                info.type = tarfile.DIRTYPE
                info.mode = 0o755
            elif kind == 'hardlink':
                info.type, info.linkname = tarfile.LNKTYPE, contents
            elif kind == 'symlink':
                info.type, info.linkname = tarfile.SYMTYPE, contents
            else:
                info.size, info.mode = len(contents), 0o755
            tf.addfile(info, io.BytesIO(contents) if kind == 'file' else None)
    return out.getvalue()


class ArchiveTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix='crypto-reuse-bootstrap-test-')
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve()
        self.contents = archive()

    def process(self, cached=False, contents=None):
        bootstrap.process_tar_stream(io.BytesIO(self.contents if contents is None else contents),
                                     self.root, NAME, cached)

    def test_fresh_and_cached_regular_hard_and_symbolic_links(self):
        self.process()
        self.process(cached=True)
        self.assertEqual((self.root / NAME / 'bin/lean').read_bytes(), b'fixture executable\n')
        self.assertTrue((self.root / NAME / 'bin/lean-link').is_symlink())

    def test_dataless_cached_file_is_rejected_before_opening(self):
        with patch.object(bootstrap.platform, 'system', return_value='Darwin'), \
                patch.object(Path, 'stat', return_value=SimpleNamespace(st_flags=0x40000000)), \
                patch.object(Path, 'open') as opened:
            with self.assertRaisesRegex(SystemExit, 'Dataless file'):
                bootstrap.digest(self.root / 'placeholder.olean')
            opened.assert_not_called()

    def test_cached_changed_regular_file_rejected(self):
        self.process()
        (self.root / NAME / 'bin/lean').write_bytes(b'changed')
        with self.assertRaisesRegex(SystemExit, 'differs from release archive'):
            self.process(cached=True)

    def test_cached_hardlink_contents_are_checked(self):
        self.process()
        path = self.root / NAME / 'bin/lean-copy'
        path.unlink()
        path.write_bytes(b'only the hardlink changed')
        with self.assertRaisesRegex(SystemExit, 'hard link differs'):
            self.process(cached=True)

    def test_cached_missing_and_substituted_symlinks_rejected(self):
        self.process()
        link = self.root / NAME / 'bin/lean-link'
        link.unlink()
        with self.assertRaisesRegex(SystemExit, 'link differs'):
            self.process(cached=True)
        link.symlink_to('lean-copy')
        with self.assertRaisesRegex(SystemExit, 'link differs'):
            self.process(cached=True)

    def test_cached_extra_files_and_symlinked_ancestors_rejected(self):
        self.process()
        extra = self.root / NAME / 'injected.olean'
        extra.write_bytes(b'unexpected')
        with self.assertRaisesRegex(SystemExit, 'Unexpected files'):
            self.process(cached=True)
        extra.unlink()
        binary_dir = self.root / NAME / 'bin'
        outside = self.root / 'outside'
        binary_dir.rename(outside)
        binary_dir.symlink_to(outside, target_is_directory=True)
        with self.assertRaisesRegex(SystemExit, 'directory differs|Escaping cached'):
            self.process(cached=True)

    def test_cached_root_cannot_be_symlink(self):
        self.process()
        installed = self.root / NAME
        outside = self.root / 'outside'
        installed.rename(outside)
        installed.symlink_to(outside, target_is_directory=True)
        with self.assertRaisesRegex(SystemExit, 'Unsafe cached installation root'):
            self.process(cached=True)

    def test_traversal_links_and_duplicate_members_rejected(self):
        cases = [
            [(NAME + '/../escaped', 'file', b'bad')],
            [(NAME + '/escape', 'symlink', '../../escaped')],
            [(NAME + '/escape', 'hardlink', '../escaped')],
            [(NAME + '/escape', 'symlink', '/tmp/escaped')],
            [(NAME, 'directory', ''), (NAME, 'directory', '')],
        ]
        for entries in cases:
            with self.subTest(entries=entries), self.assertRaises(SystemExit):
                self.process(contents=archive(entries))
        self.assertFalse((self.root / 'escaped').exists())

    def test_trailing_padding_larger_than_pipe_is_drained(self):
        tar = self.root / 'fixture.tar'
        tar.write_bytes(self.contents)
        command = [sys.executable, '-c',
                   "import sys; sys.stdout.buffer.write(open(sys.argv[1], 'rb').read()); "
                   "sys.stdout.buffer.write(b'\\0' * (4 * 1024 * 1024))", str(tar)]
        proc = subprocess.Popen(command, stdout=subprocess.PIPE)
        try:
            bootstrap.process_tar_stream(proc.stdout, self.root, NAME, False)
            self.assertEqual(proc.wait(timeout=5), 0)
        finally:
            proc.stdout.close()
            if proc.poll() is None:
                proc.kill()
                proc.wait()

    def test_failed_decompression_leaves_no_partial_installation(self):
        tar = self.root / 'fixture.tar'
        tar.write_bytes(self.contents)
        proc = subprocess.Popen([sys.executable, '-c',
            "import sys; sys.stdout.buffer.write(open(sys.argv[1], 'rb').read()); sys.exit(1)", str(tar)],
            stdout=subprocess.PIPE)
        with patch.object(bootstrap.subprocess, 'Popen', return_value=proc):
            with self.assertRaisesRegex(SystemExit, 'zstd failed'):
                bootstrap.unpack_lean_archive(tar, self.root, NAME, 'fixture-zstd')
        self.assertFalse((self.root / NAME).exists())
        self.assertEqual(list(self.root.glob(NAME + '-staging-*')), [])


class CheckoutTests(unittest.TestCase):
    def test_unsupported_python_rejected_before_installation(self):
        with patch.object(bootstrap.sys, 'version_info', (3, 9)), \
                patch.object(bootstrap, 'install_lean') as install:
            with self.assertRaisesRegex(SystemExit, 'requires Python 3.12'):
                bootstrap.main()
            install.assert_not_called()

    def test_failed_fetch_leaves_no_partial_checkout(self):
        with tempfile.TemporaryDirectory(prefix='crypto-reuse-failed-fetch-') as tmp:
            root = Path(tmp).resolve()
            original = bootstrap.run
            def fail_fetch(command, **kwargs):
                if 'fetch' in command:
                    raise subprocess.CalledProcessError(1, command)
                return original(command, **kwargs)
            with patch.object(bootstrap, 'run', side_effect=fail_fetch):
                with self.assertRaises(subprocess.CalledProcessError):
                    bootstrap.checkout({'url': 'unused', 'commit': 'a' * 40}, root / 'repo', dict(os.environ))
            self.assertFalse((root / 'repo').exists())
            self.assertEqual(list(root.glob('repo-staging-*')), [])

    def test_exact_local_pin_and_non_destructive_rejection(self):
        with tempfile.TemporaryDirectory(prefix='crypto-reuse-bootstrap-git-') as tmp:
            root = Path(tmp).resolve()
            source = root / 'source'
            source.mkdir()
            def git(*args):
                return subprocess.check_output(['git', '-C', str(source), *args], text=True,
                                               stderr=subprocess.STDOUT).strip()
            git('init', '-q')
            tracked = source / 'Proof.lean'
            tracked.write_text('theorem fixture : True := True.intro\n')
            git('add', 'Proof.lean')
            git('-c', 'user.name=Fixture', '-c', 'user.email=fixture@example.invalid',
                '-c', 'commit.gpgsign=false', 'commit', '-qm', 'fixture')
            pin = {'url': source.as_uri(), 'commit': git('rev-parse', 'HEAD')}
            destination = root / 'destination'
            bootstrap.checkout(pin, destination, dict(os.environ))
            bootstrap.checkout(pin, destination, dict(os.environ))
            with self.assertRaisesRegex(SystemExit, 'expected .* found'):
                bootstrap.checkout(dict(pin, commit='f' * 40), destination, dict(os.environ))
            extra = destination / 'Untracked.lean'
            extra.write_text('axiom bad : False\n')
            with self.assertRaisesRegex(SystemExit, 'checkout changed'):
                bootstrap.checkout(pin, destination, dict(os.environ))
            extra.unlink()
            changed = destination / 'Proof.lean'
            changed.write_text('changed source\n')
            with self.assertRaisesRegex(SystemExit, 'checkout changed'):
                bootstrap.checkout(pin, destination, dict(os.environ))
            self.assertEqual(changed.read_text(), 'changed source\n')

    def test_branch_name_is_not_an_immutable_commit(self):
        with patch.object(bootstrap.subprocess, 'run') as run:
            with self.assertRaisesRegex(SystemExit, 'immutable commit pin'):
                bootstrap.checkout({'url': 'unused', 'commit': 'main'}, Path('/unused'), {})
            run.assert_not_called()


if __name__ == '__main__':
    unittest.main()
