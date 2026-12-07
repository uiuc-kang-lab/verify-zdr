"""Exercise the gated reference child handoffs with a small native record producer."""
from contextlib import ExitStack
import fcntl
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import threading
import time
import unittest
from unittest.mock import patch

import addressed_reference as reference
from checkpoint_observer import PUBLICATION_DELAY_NS, ReceiptPublication
from development_profiles import DISPATCH_COVER
import mailbox_placement as mailbox


# Check both child ABIs against a bounded model and record. argv[0] remains
# the configured path used by the existing command-line witness.
NATIVE = r"""
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    if (getenv("V3_PARENT_ONLY")) return 9;
    unsigned char record[16] = "V3A1abc";
    if (argc == 2 && !strcmp(argv[1], "open")) {
        unsigned char input[16];
        if (fread(input, 1, 16, stdin) != 16 || memcmp(input, record, 16)) return 3;
        return fwrite("abc", 1, 3, stdout) == 3 ? 0 : 4;
    }
    if (argc == 3 && !strcmp(argv[1], "prepare")) {
        FILE *model = fopen(argv[2], "rb");
        if (!model || fgetc(model) != 'W' || fgetc(model) != EOF) return 5;
        int prompt = fgetc(stdin);
        if (fgetc(stdin) != EOF) return 6;
        if (prompt == 'S') return fwrite(record, 1, 15, stdout) == 15 ? 0 : 7;
        if (prompt == 'F') { fwrite(record, 1, 16, stdout); return 1; }
        if (prompt == 'M') record[0] = 0;
        if (prompt != 'P' && prompt != 'M') return 6;
        if (fwrite(record, 1, 5, stdout) != 5 || fflush(stdout)) return 7;
        return fwrite(record + 5, 1, 11, stdout) == 11 ? 0 : 7;
    }
    return 8;
}
"""


class GatedReferenceImagesTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.build = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.build.cleanup)
        cls.image = Path(cls.build.name) / "producer"
        subprocess.run(["cc", "-x", "c", "-", "-o", cls.image], input=NATIVE, text=True, check=True)

    def test_gated_decoder_and_producer_keep_the_same_image(self):
        for strict in (False, True):
            with self.subTest(strict=strict), tempfile.TemporaryDirectory() as directory, ExitStack() as stack:
                root = Path(directory)
                binary = root / "reference"
                shutil.copy(self.image, binary)
                weights = root / "weights"
                if strict:
                    fd = os.memfd_create("small-model", os.MFD_CLOEXEC | os.MFD_ALLOW_SEALING)
                    stack.callback(os.close, fd)
                    os.write(fd, b"W")
                    fcntl.fcntl(fd, fcntl.F_ADD_SEALS, mailbox.image_seals())
                    weights.symlink_to(f"/proc/self/fd/{fd}")
                else:
                    weights.write_bytes(b"W")
                stack.enter_context(patch.object(reference, "REFERENCE_BUILDS", {reference.digest(binary)}))
                stack.enter_context(patch.object(reference, "WEIGHTS", reference.digest(weights)))
                stack.enter_context(patch.object(mailbox, "CHECKPOINT_BYTES", 1))
                observer = reference.DispatchReceiptReference(root / "ready", 1, binary,
                                                             start_ns=0, private_prompt=b"P")
                observer.public_received = ReceiptPublication(PUBLICATION_DELAY_NS)
                observer.weights = weights
                observer.immutable_direct_checkpoint = strict
                stack.enter_context(patch.dict(os.environ, V3_PARENT_ONLY="1"))
                open_real = reference.open_process
                prepare_real = reference.prepare_record
                code_ids = []

                def open_after_replacement(path, output, code_fd):
                    code_ids.append(os.fstat(code_fd).st_ino)
                    self.assertEqual(fcntl.fcntl(code_fd, fcntl.F_GET_SEALS),mailbox.image_seals())
                    binary.unlink()
                    shutil.copy("/bin/false", binary)
                    return open_real(path, output, code_fd)

                def prepare_after_replacement(path, model, prompt, code_fd, weights_fd):
                    code_ids.append(os.fstat(code_fd).st_ino)
                    if strict:
                        self.assertIsNotNone(weights_fd)
                        weights.unlink()
                        weights.write_bytes(b"X")
                    return prepare_real(path, model, prompt, code_fd, weights_fd)

                stack.enter_context(patch.object(reference, "open_process", open_after_replacement))
                stack.enter_context(patch.object(reference, "prepare_record", prepare_after_replacement))
                try:
                    with observer.request_wake:
                        observer.request_forwarded()
                        observer.request_wake.result()
                    observer.producer.join(5)
                    self.assertFalse(observer.producer.is_alive())
                    self.assertIsNotNone(observer.record)
                    self.assertEqual(code_ids, [code_ids[0]] * 2)
                    child_proc = Path("/proc") / str(observer.decoder_child.pid)
                    self.assertEqual(os.stat(child_proc / "exe").st_ino, code_ids[0])
                    self.assertEqual((child_proc / "cmdline").read_bytes(),os.fsencode(binary) + b"\0open\0")
                    self.assertEqual((child_proc / "environ").read_bytes(), b"")
                    self.assertTrue(observer.prepare_code.closed)
                    self.assertEqual(observer.reference_images, {
                        "executable":"sealed-memfd", "checkpoint":"immutable-fd" if strict else "validated-path"})
                    observer.ready_record = observer.record
                    observer.public_received.publish(b"\1", time.monotonic_ns())
                    observer.tx.send(observer.ready_record)
                    observer.events["private_send_return_ns"] = time.monotonic_ns()
                    observer.announced.set()
                    observer.consumer.join(5)
                    self.assertFalse(observer.consumer.is_alive())
                    self.assertEqual(observer.private_answer, b"abc")
                finally:
                    observer.announced.set()
                    observer.__exit__(None,None,None)

    def test_prepare_registers_only_complete_successful_child_stdout(self):
        with tempfile.TemporaryDirectory() as directory:
            model = Path(directory) / "weights"
            model.write_bytes(b"W")
            size = self.image.stat().st_size
            with reference.sealed_reference(self.image, size, reference.digest(self.image)) as image:
                self.assertEqual(reference.prepare_record(self.image, model, b"P", image), b"V3A1abc"+bytes(9))
                for prompt in (b"S", b"M"):
                    with self.subTest(prompt=prompt), self.assertRaises(ValueError):
                        reference.prepare_record(self.image, model, prompt, image)
                with self.assertRaises(subprocess.CalledProcessError):
                    reference.prepare_record(self.image, model, b"F", image)

    def test_rejected_direct_checkpoint_never_prepares_a_record(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            # Supply the ordinary writable file with the correct flat digest.
            weights = root / "weights"
            weights.write_bytes(b"W")
            observer = reference.DispatchReceiptReference(root / "ready", 1, self.image, start_ns=0)
            observer.immutable_direct_checkpoint = True
            observer.public_received = ReceiptPublication(PUBLICATION_DELAY_NS)
            observer.weights = weights
            try:
                with patch.object(reference, "REFERENCE_BUILDS", {reference.digest(self.image)}), \
                     patch.object(reference, "WEIGHTS", reference.digest(weights)), \
                     patch.object(mailbox,"CHECKPOINT_BYTES",1), \
                     patch.object(threading, "excepthook") as failed, \
                     patch.object(reference,"prepare_record") as producer:
                    observer.start_after_request()
                    observer.producer.join(5)
                    self.assertFalse(observer.producer.is_alive())
                    self.assertIsNone(observer.record)
                    self.assertTrue(observer.prepare_code.closed)
                    producer.assert_not_called()
                    failed.assert_called_once()
                    self.assertIs(failed.call_args.args[0].exc_type, ValueError)
            finally:
                observer.announced.set()
                if observer.consumer.ident is not None:
                    observer.consumer.join(2)
                observer.__exit__(None,None,None)

    def test_reserved_path_only_executes_the_checked_decoder(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            observer = reference.DispatchReceiptReference(root / "ready", 1, self.image, start_ns=0)
            observer.public_received = ReceiptPublication(PUBLICATION_DELAY_NS)
            observer.grant_fd = os.open(os.devnull, os.O_WRONLY)
            try:
                with patch.object(reference, "REFERENCE_BUILDS", {reference.digest(self.image)}), \
                     patch.object(observer.producer, "start") as producer, \
                     patch.object(reference, "pinned_checkpoint") as weights:
                    observer.start_after_request()
                    producer.assert_not_called()
                    weights.assert_not_called()
                    self.assertIsNone(observer.prepare_code)
                    self.assertEqual(observer.reference_images, {
                        "executable":"sealed-memfd","checkpoint":"standby-record"})
            finally:
                observer.announced.set()
                if observer.consumer.ident is not None:
                    observer.consumer.join(2)
                observer.__exit__(None,None,None)

    def test_strict_replay_recomputes_default_and_supplied_inputs(self):
        with tempfile.TemporaryDirectory() as directory, ExitStack() as stack:
            root = Path(directory)
            weights = root / ".tools/qwen3/weights.bf16"
            weights.parent.mkdir(parents=True)
            fd = os.memfd_create("replay-model", os.MFD_CLOEXEC | os.MFD_ALLOW_SEALING)
            stack.callback(os.close, fd)
            os.write(fd, b"W")
            fcntl.fcntl(fd, fcntl.F_ADD_SEALS, mailbox.image_seals())
            weights.symlink_to(f"/proc/self/fd/{fd}")
            code_pin, model_pin = reference.digest(self.image), reference.digest(weights)
            stack.enter_context(patch.object(reference, "__file__", str(root / "proof/v3/reference.py")))
            stack.enter_context(patch.object(reference, "REFERENCE_BUILDS", {code_pin}))
            stack.enter_context(patch.object(reference, "WEIGHTS", model_pin))
            stack.enter_context(patch.object(mailbox, "CHECKPOINT_BYTES", 1))
            stack.enter_context(patch.dict(reference.FIXTURE_CASES, boundary64=("P","abc")))
            stack.enter_context(patch("checkpoint_observer.request_brackets", return_value=(3,8,9)))
            (root / "policy.json").write_text(json.dumps({"manifest":{"model_sha256":model_pin}}))
            state = dict(start_ns=1, deadline_ns=20, observed_ns=30, bit=1,
                         publication_delay_ns=PUBLICATION_DELAY_NS)
            result = dict(checkpoint=state, prearmed={"cover_transport":{"local_receipt_bit":1}},
                          receipt_sha256_of_response="receipt",cover_client_stdout="")
            report = dict(client_sha256=DISPATCH_COVER, prompt="hello", client_exit=0)
            joined = state["observed_ns"] + PUBLICATION_DELAY_NS
            times = dict(request_forwarded_ns=4,startup_wake_ns=5,decoder_started_ns=6,prepared_ns=12,
                         forwarded_ns=25,client_success_seen_ns=joined,private_send_return_ns=joined+1,
                         private_read_return_ns=joined+2,decoded_ns=joined+3)
            record = dict(binary=code_pin, weights=model_pin, receipt="receipt", events=times,
                          record_hex=(b"V3A1abc"+bytes(9)).hex(),answer="abc",
                          reference_images={"executable":"sealed-memfd","checkpoint":"immutable-fd"})
            path = root / "addressed-reference.json"
            for prompt in (None, b"P"):
                if prompt is not None:
                    record.update(private_input=True,answer_hex=b"abc".hex(),private_text_present=True)
                path.write_text(json.dumps(record))
                replay = reference.check(root,result,report,prompt,self.image)
                self.assertIs(replay["immutable_checkpoint_recomputed"], True)
            record["answer"] = "wrong"
            path.write_text(json.dumps(record))
            with self.assertRaisesRegex(ValueError,"different addressed record"):
                reference.check(root,result,report,b"P",self.image)


if __name__ == "__main__":
    unittest.main()
