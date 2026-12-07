"""Exercise the strictly verified prompt gate with the real collector writer."""

import argparse
import os
from pathlib import Path
import select
import subprocess
import sys
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "padded-native-v2-live-events"))
try:
    import collector
finally:
    sys.path.pop(0)

ADDRESS = 9


def build(rlib, dependencies, binary):
    command = ["rustc", "--edition=2021", "-C", "opt-level=2", "--extern", f"prompt_wire_gate={rlib}"]
    for directory in dependencies:
        command.extend(("-L", f"dependency={directory}"))
    subprocess.run([*command, HERE / "test_live.rs", "-o", binary], check=True, timeout=60)


class LivePromptGate(unittest.TestCase):
    def setUp(self):
        self.fds = []

    def tearDown(self):
        for fd in self.fds:
            os.close(fd)

    def pipe(self):
        reader, writer = os.pipe()
        self.fds.extend((reader, writer))
        os.set_blocking(reader, False)
        return reader, writer

    def close_fd(self, fd):
        self.fds.remove(fd)
        os.close(fd)

    @staticmethod
    def retire(process):
        process.kill()
        process.communicate(timeout=5)

    def start(self, reader, *, address=ADDRESS, expected="ready", alias_stdin=False):
        process = subprocess.Popen([self.binary, str(address), str(reader)],
                                   stdin=reader if alias_stdin else subprocess.PIPE, stdout=subprocess.PIPE,
                                   pass_fds=(reader,), bufsize=0)
        self.addCleanup(self.retire, process)
        self.assertEqual(self.reply(process), expected)
        return process

    def reply(self, process):
        self.assertTrue(select.select([process.stdout], [], [], 5)[0], "bounded gate poll did not return")
        return process.stdout.readline().decode("ascii").strip()

    def command(self, process, command):
        process.stdin.write((command + "\n").encode("ascii"))
        return self.reply(process)

    def choose(self, process, address=ADDRESS):
        return self.command(process, f"select {address}")

    def wire(self, notice):
        prompt_reader, prompt = self.pipe()
        _, completion = self.pipe()
        collector.publish(notice, prompt, completion)
        return os.read(prompt_reader, 512)

    def test_actual_accepted_notice_delays_and_issues_at_most_once(self):
        reader, prompt = self.pipe()
        _, completion = self.pipe()
        process = self.start(reader)
        self.assertEqual(self.choose(process), "wait")
        collector.publish(collector.PromptNotice(ADDRESS, True), prompt, completion)
        self.assertEqual(self.choose(process, ADDRESS + 1), "wait")
        self.assertEqual(self.choose(process), "accepted")
        self.close_fd(prompt)
        self.assertEqual(self.choose(process), "wait")
        self.assertEqual(self.choose(process), "wait")

    def test_actual_refusal_is_consumed_once(self):
        address = (1 << 64) - 1
        reader, prompt = self.pipe()
        _, completion = self.pipe()
        process = self.start(reader, address=address)
        collector.publish(collector.PromptNotice(address, False), prompt, completion)
        self.assertEqual(self.choose(process, address), "refused")
        self.assertEqual(self.choose(process, address), "wait")

    def test_fragmented_pipe_allows_controls_between_reads(self):
        reader, prompt = self.pipe()
        process = self.start(reader)
        wire = self.wire(collector.PromptNotice(ADDRESS, True))
        for byte in wire[:-1]:
            os.write(prompt, bytes([byte]))
            self.assertEqual(self.choose(process), "wait")
        self.assertEqual(self.choose(process), "wait")
        os.write(prompt, wire[-1:])
        self.assertEqual(self.choose(process), "accepted")

    def test_stop_discards_partial_and_already_buffered_notice(self):
        for read_first in (False, True):
            with self.subTest(read_first=read_first):
                reader, prompt = self.pipe()
                process = self.start(reader)
                self.close_fd(reader)
                wire = self.wire(collector.PromptNotice(ADDRESS, True))
                os.write(prompt, wire[:5])
                if read_first:
                    self.assertEqual(self.choose(process), "wait")
                os.write(prompt, wire[5:])
                self.assertEqual(self.command(process, "stop"), "stopped")
                self.assertEqual(self.choose(process), "wait")
                with self.assertRaises(BrokenPipeError):
                    os.write(prompt, wire)

    def test_empty_eof_is_silent_and_partial_eof_retires(self):
        for partial in (False, True):
            with self.subTest(partial=partial):
                reader, prompt = self.pipe()
                process = self.start(reader)
                if partial:
                    os.write(prompt, self.wire(collector.PromptNotice(ADDRESS, True))[:5])
                    self.assertEqual(self.choose(process), "wait")
                self.close_fd(prompt)
                self.assertEqual(self.choose(process), "error InvalidData" if partial else "wait")
                self.assertEqual(self.choose(process), "wait")

    def test_crossed_completion_foreign_notice_and_coalesced_duplicates_retire(self):
        for kind in ("completion", "foreign", "duplicate"):
            with self.subTest(kind=kind):
                reader, writer = self.pipe()
                _, spare = self.pipe()
                process = self.start(reader)
                if kind == "completion":
                    collector.publish(collector.LocalCompletion(ADDRESS), spare, writer)
                elif kind == "foreign":
                    collector.publish(collector.PromptNotice(ADDRESS + 1, True), writer, spare)
                else:
                    collector.publish(collector.PromptNotice(ADDRESS, True), writer, spare)
                    collector.publish(collector.PromptNotice(ADDRESS, True), writer, spare)
                self.assertEqual(self.choose(process), "error InvalidData")
                collector.publish(collector.PromptNotice(ADDRESS, True), writer, spare)
                self.assertEqual(self.choose(process), "wait")

    def test_duplicate_after_an_exact_notice_cannot_issue_again(self):
        reader, writer = self.pipe()
        _, spare = self.pipe()
        process = self.start(reader)
        notice = collector.PromptNotice(ADDRESS, True)
        collector.publish(notice, writer, spare)
        self.assertEqual(self.choose(process), "accepted")
        collector.publish(notice, writer, spare)
        self.assertEqual(self.choose(process), "error InvalidData")
        self.assertEqual(self.choose(process), "wait")

    def test_reject_writer_blocking_reader_named_fifo_and_standard_alias(self):
        reader, writer = self.pipe()
        os.set_blocking(writer, False)
        self.start(writer, expected="error InvalidInput")
        self.start(reader, expected="error InvalidInput", alias_stdin=True)
        os.set_blocking(reader, True)
        self.start(reader, expected="error InvalidInput")
        with tempfile.TemporaryDirectory() as directory:
            fifo = Path(directory) / "named-prompt"
            os.mkfifo(fifo)
            fd = os.open(fifo, os.O_RDONLY | os.O_NONBLOCK)
            try:
                self.start(fd, expected="error InvalidInput")
            finally:
                os.close(fd)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rlib", required=True, type=Path)
    parser.add_argument("--dependency-dir", action="append", type=Path, default=[])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="prompt-wire-live-") as directory:
        LivePromptGate.binary = Path(directory) / "test_live"
        build(args.rlib, args.dependency_dir, LivePromptGate.binary)
        unittest.main(argv=[sys.argv[0]])
