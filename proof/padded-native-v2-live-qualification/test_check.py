import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import check
from record import Journal

sys.path[:0] = [str(check.PROOF / name) for name in
                ("padded-native-v2-event-ingress", "padded-native-v2-live-events")]
from collector import LocalCompletion, PromptNotice, publish
from ingress import open_session


class CollectorQualification(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        native = check.PROOF / "padded-x86-nitro"
        cls.archive = native / "native-client-session"
        cls.session = json.loads((native / "native-client-session-evidence.json").read_bytes())["runs"][0]
        cls.windows = check.socket_windows(cls.archive, cls.session)
        cls.address = 7

    def journal(self):
        start, end = self.windows["prompt_ns"]
        return {
            "schema": check.SCHEMA,
            "platform": "linux-x86_64",
            "launch_id": self.session["launch_id"],
            "challenge": self.session["approval"]["offer_receipt"]["challenge"],
            "socket_returns_sha256": self.session["archive_sha256"]["socket-returns.json"],
            "profile_sha256": check.profile_digests(),
            "clock": "original-observer-monotonic-elapsed-ns",
            "address": self.address,
            "observations": [
                {"event": "prompt", "address": self.address, "accepted": True, "received_ns": end + 1},
                {"event": "local_completion", "address": self.address,
                 "received_ns": self.windows["response_send_entry_ns"] + 50},
            ],
        }

    def test_real_archived_cuts_and_late_ingress(self):
        journal = self.journal()
        observed = check.check_observations(journal, self.session, self.windows, self.address)
        self.assertEqual(observed["prompt_ns"], self.windows["prompt_ns"])
        self.assertEqual(observed["local_completion_ns"], [
            self.windows["response_send_entry_ns"], journal["observations"][1]["received_ns"],
        ])
        journal["observations"][0]["received_ns"] = self.windows["prompt_ns"][0]
        observed = check.check_observations(journal, self.session, self.windows, self.address)
        self.assertEqual(observed["prompt_ns"], [self.windows["prompt_ns"][0]] * 2)

    def test_subject_and_causal_controls(self):
        for field, value in (("platform", "linux-aarch64"), ("launch_id", "other"),
                             ("challenge", "other"), ("socket_returns_sha256", "0" * 64),
                             ("address", True), ("clock", "other"), ("profile_sha256", {})):
            with self.subTest(field=field):
                with self.assertRaises(ValueError):
                    check.check_observations({**self.journal(), field: value}, self.session, self.windows, self.address)
        for row, field, value in ((0, "accepted", False), (0, "received_ns", 0), (1, "address", 8),
                                  (1, "event", "service_confirmation"), (1, "received_ns", 0),
                                  (1, "received_ns", True)):
            with self.subTest(row=row, field=field):
                journal = self.journal()
                journal["observations"][row][field] = value
                with self.assertRaises(ValueError):
                    check.check_observations(journal, self.session, self.windows, self.address)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            json.loads('{"address": 7, "address": 8}', object_pairs_hook=check.no_duplicates)

    def test_journal_records_the_actual_collector_pipe_shapes(self):
        values = iter((self.windows["prompt_ns"][1], self.windows["response_send_entry_ns"] + 1))

        class Clock:
            def elapsed_ns(self):
                return next(values)

        ingress, prompt, completion = open_session(self.address)
        try:
            record = Journal(ingress, Clock(), self.address)
            publish(PromptNotice(self.address, True), prompt, completion)
            publish(LocalCompletion(self.address), prompt, completion)
            self.assertIsNone(record.poll_completion())
            self.assertEqual(record.poll_prompt(), PromptNotice(self.address, True))
            self.assertEqual(record.poll_completion(), LocalCompletion(self.address))
            evidence = record.completed_fixture(self.session)
            self.assertEqual(check.check_observations(evidence, self.session, self.windows, self.address), {
                "prompt_ns": self.windows["prompt_ns"],
                "local_completion_ns": [self.windows["response_send_entry_ns"],
                                        self.windows["response_send_entry_ns"] + 1],
            })
        finally:
            ingress.stop()
            os.close(prompt)
            os.close(completion)

    def test_signature_commits_both_ingress_and_archive(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            key = root / "observer.key"
            pub = root / "observer.pub"
            journal_path = root / "journal.json"
            journal_path.write_text(json.dumps(self.journal()))
            signed = root / "statement.json"
            signature = root / "statement.json.sig"
            subprocess.run(["openssl", "genpkey", "-algorithm", "EC", "-pkeyopt",
                            "ec_paramgen_curve:P-256", "-out", key], check=True, capture_output=True)
            subprocess.run(["openssl", "pkey", "-in", key, "-pubout", "-out", pub],
                           check=True, capture_output=True)

            def fixture(work):
                shutil.copytree(self.archive, work / "session")
                shutil.copyfile(pub, work / "observer.pub")
                return {"purpose": check.BASE["PURPOSE"], "session": self.session}

            inputs = dict(event_journal=journal_path, address=self.address)
            with patch.dict(check.BASE, {"prepare": fixture}):
                signed.write_bytes(check.qualify(**inputs))
                subprocess.run(["openssl", "dgst", "-sha256", "-sign", key, "-out", signature, signed],
                               check=True, capture_output=True)
                verified = json.loads(check.qualify(observer_signature=signature, **inputs))
                self.assertEqual(verified["operation"], "verified_protected_collector_review")
                revised = self.journal()
                revised["observations"][1]["received_ns"] += 1
                journal_path.write_text(json.dumps(revised))
                with self.assertRaisesRegex(ValueError, "signature does not match"):
                    check.qualify(observer_signature=signature, **inputs)


if __name__ == "__main__":
    unittest.main()
