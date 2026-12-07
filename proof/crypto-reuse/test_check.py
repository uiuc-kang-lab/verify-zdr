"""Adversarial evidence fixtures, not fabricated proof replay receipts."""
import copy
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

import check


class ReplayEvidenceTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="crypto-reuse-check-test-")
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.output = self.root / "output"
        self.output.mkdir()
        self.upstream, self.comparator = self.root / "upstream", self.root / "comparator"
        self.lock = check.load_lock(check.HERE / "upstream.lock.json")
        suite = "Sha2"
        self.inputs = {"scope": check.SCOPE, "profile": copy.deepcopy(check.PROFILE),
                       "mode": check.MODE, "reproduced_build": False, "per_theorem": False, "suites": [suite],
                       "repositories": {"upstream": {"commit": "a" * 40, "source_sha256": {"x": "b" * 64}}},
                       "tools": {"lake": {"path": "/fixture/bin/lake"},
                                 "comparator": {"path": "/fixture/bin/comparator"}},
                       "configs": {suite: {"theorem_names": self.lock["suites"][suite]["theorem_names"],
                                           "permitted_axioms": check.AXIOMS,
                                           "challenge_module": "Sha2.Statements",
                                           "solution_module": "Sha2.Proofs", "enable_nanoda": False}}}
        self.refresh()

    def refresh(self):
        self.plan = check.plan(self.inputs, self.upstream, self.comparator, self.output)
        check.write_configs(self.plan, self.inputs)
        checks = []
        for step in self.plan:
            suite, stage = step["suite"], step["stage"]
            if stage == "proof-library":
                text = "Build completed successfully (879 jobs).\n"
            elif stage == "comparator":
                names = ", ".join(step["theorems"])
                text = (f"Building {suite}.Statements\nExporting #[{names}] from {suite}.Statements\n"
                        f"Building {suite}.Proofs\nExporting #[{names}] from {suite}.Proofs\n"
                        "Running Lean default kernel on solution.\n"
                        "Lean default kernel accepts the solution\nYour solution is okay!\n")
            else:
                text = f"Extracted files for {suite} match the generator\n"
            log = self.output / check.log_name(step)
            log.write_text(text)
            checks.append(dict(step, exit_code=0, log=log.name, log_sha256=check.sha256(log), seconds=0.01))
        self.data = {"schema": check.SCHEMA, "kind": "unsigned-local-check", "status": "pass",
                     "scope": check.SCOPE, "mode": check.MODE, "deployed_service_authorized": False,
                     "limitations": check.LIMITATIONS, "inputs": copy.deepcopy(self.inputs),
                     "checks": checks, "seconds": 0.02}

    def validate(self, data=None):
        check.validate_receipt(self.data if data is None else data, self.inputs, self.output, self.plan)

    def rewrite_log(self, index, transform):
        record = self.data["checks"][index]
        path = self.output / record["log"]
        path.write_text(transform(path.read_text()))
        record["log_sha256"] = check.sha256(path)

    def test_complete_fixture_is_accepted(self):
        self.validate()

    def test_cached_library_still_requires_fresh_comparator_acceptance(self):
        self.rewrite_log(0, lambda _: "All targets up-to-date (879 jobs).\n")
        self.validate()
        self.data["checks"].pop()
        with self.assertRaises(ValueError):
            self.validate()

    def test_missing_failed_duplicate_and_reordered_steps_are_rejected(self):
        for mutation in (lambda c: c.pop(), lambda c: c.pop(0),
                         lambda c: c.append(copy.deepcopy(c[0])), lambda c: c.reverse(),
                         lambda c: c[0].update(exit_code=1), lambda c: c[1].update(exit_code=-1),
                         lambda c: c[0].update(exit_code=False)):
            data = copy.deepcopy(self.data)
            mutation(data["checks"])
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                self.validate(data)

    def test_statements_build_cannot_replace_proof_library(self):
        data = copy.deepcopy(self.data)
        data["checks"][0]["command"][-1] = "Sha2.Statements"
        with self.assertRaises(ValueError):
            self.validate(data)

    def test_noop_command_and_wrong_directory_rejected(self):
        for key, value in (("command", ["true"]), ("cwd", "/wrong/project"), ("suite", "Sha3")):
            data = copy.deepcopy(self.data)
            data["checks"][1][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.validate(data)

    def test_changed_log_bytes_and_missing_log_rejected(self):
        path = self.output / self.data["checks"][0]["log"]
        path.write_text(path.read_text() + "changed\n")
        with self.assertRaises(ValueError):
            self.validate()
        path.unlink()
        with self.assertRaises(ValueError):
            self.validate()

    def test_log_cannot_escape_output_directory_or_be_symlink(self):
        data = copy.deepcopy(self.data)
        data["checks"][0]["log"] = "../outside.log"
        with self.assertRaises(ValueError):
            self.validate(data)
        path = self.output / self.data["checks"][0]["log"]
        outside = self.root / "outside.log"
        path.rename(outside)
        path.symlink_to(outside)
        with self.assertRaises(ValueError):
            self.validate()

    def test_omitted_kernel_acceptance_or_success_summary_rejected(self):
        original = copy.deepcopy(self.data)
        for marker in ("Running Lean default kernel on solution.", "Lean default kernel accepts the solution",
                       "Your solution is okay!", "Building Sha2.Proofs", "Building Sha2.Statements"):
            self.refresh()
            self.rewrite_log(1, lambda text: text.replace(marker + "\n", ""))
            with self.subTest(marker=marker), self.assertRaises(ValueError):
                self.validate()
        self.data = original

    def test_summary_only_and_empty_build_log_rejected(self):
        self.rewrite_log(1, lambda _: "Your solution is okay!\n")
        with self.assertRaises(ValueError):
            self.validate()
        self.refresh()
        self.rewrite_log(0, lambda _: "")
        with self.assertRaises(ValueError):
            self.validate()

    def test_missing_theorem_and_prefix_substitution_rejected(self):
        theorem = self.inputs["configs"]["Sha2"]["theorem_names"][0]
        for replacement in ("", theorem + "_unrelated"):
            self.refresh()
            self.rewrite_log(1, lambda text: text.replace(theorem, replacement))
            with self.subTest(replacement=replacement), self.assertRaises(ValueError):
                self.validate()

    def test_failure_following_success_and_duplicate_success_rejected(self):
        for extra in ("Illegal axiom detected: 'sorryAx'", "Lean default kernel rejects the solution",
                      "Quotient post-check rejects the solution", "Your solution is okay!"):
            self.refresh()
            self.rewrite_log(1, lambda text: text + extra + "\n")
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                self.validate()

    def test_source_dependency_tool_and_profile_drift_rejected(self):
        mutations = [lambda x: x["repositories"]["upstream"].update(commit="c" * 40),
                     lambda x: x["repositories"]["upstream"]["source_sha256"].update(x="d" * 64),
                     lambda x: x["tools"]["lake"].update(sha256="e" * 64),
                     lambda x: x["profile"].update(target="aarch64-unknown-linux-musl"),
                     lambda x: x["configs"]["Sha2"].update(permitted_axioms=check.AXIOMS + ["sorryAx"])]
        for mutation in mutations:
            data = copy.deepcopy(self.data)
            mutation(data["inputs"])
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                self.validate(data)

    def test_receipt_cannot_claim_deployed_service_or_isolated_ci(self):
        for key, value in (("scope", "deployed-service"), ("mode", "isolated-ci"),
                           ("deployed_service_authorized", True), ("limitations", []),
                           ("status", "incomplete"), ("production_authorized", True)):
            data = copy.deepcopy(self.data)
            data[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.validate(data)

    def test_receipt_cannot_omit_cached_artifact_provenance_assumption(self):
        premise = [item for item in check.LIMITATIONS if "Lake cache/trace state" in item]
        self.assertEqual(len(premise), 1)
        data = copy.deepcopy(self.data)
        data["limitations"].remove(premise[0])
        with self.assertRaisesRegex(ValueError, "Receipt omitted scope limitations"):
            self.validate(data)

    def test_reproduced_build_requires_completed_byte_comparison(self):
        self.inputs["reproduced_build"] = True
        self.refresh()
        self.validate()
        self.rewrite_log(2, lambda _: "cargo build successful\n")
        with self.assertRaises(ValueError):
            self.validate()
        self.refresh()
        self.data["checks"].pop()
        with self.assertRaises(ValueError):
            self.validate()

    def test_partitioned_replay_requires_every_original_theorem_exactly_once(self):
        self.inputs["per_theorem"] = True
        self.refresh()
        names = [name for step in self.plan if step["stage"] == "comparator" for name in step["theorems"]]
        self.assertEqual(names, self.inputs["configs"]["Sha2"]["theorem_names"])
        self.validate()
        data = copy.deepcopy(self.data)
        data["checks"].pop()
        with self.assertRaises(ValueError):
            self.validate(data)
        data = copy.deepcopy(self.data)
        data["checks"][2] = copy.deepcopy(data["checks"][1])
        with self.assertRaises(ValueError):
            self.validate(data)

    def test_changed_generated_config_cannot_broaden_axioms_or_drop_targets(self):
        path = Path(self.plan[1]["config"])
        for field, value in (("permitted_axioms", check.AXIOMS + ["sorryAx"]),
                             ("theorem_names", []), ("solution_module", "Sha2.Statements")):
            self.refresh()
            config = check.read_json(path)
            config[field] = value
            path.write_text(json.dumps(config))
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.validate()

    def test_lock_rejects_axiom_expansion_wrong_architecture_and_unpinned_commit(self):
        changes = [lambda x: x["permitted_axioms"].append("sorryAx"),
                   lambda x: x["profile"].update(architecture="aarch64"),
                   lambda x: x["repositories"]["upstream"].update(commit="main"),
                   lambda x: x.update(scope="deployed-service")]
        path = self.root / "lock.json"
        for change in changes:
            lock = copy.deepcopy(self.lock)
            change(lock)
            path.write_text(json.dumps(lock))
            with self.subTest(change=change), self.assertRaises(ValueError):
                check.load_lock(path)

    def test_duplicate_json_keys_rejected(self):
        path = self.root / "duplicate.json"
        path.write_text('{"status":"pass","status":"incomplete"}')
        with self.assertRaises(ValueError):
            check.read_json(path)

    def test_failed_preflight_removes_stale_success_receipt(self):
        receipt = self.output / "check-receipt.json"
        receipt.write_text("stale success\n")
        with patch.object(check, "snapshot", side_effect=ValueError("fixture: missing proof tool")):
            result = check.main(["--upstream", str(self.upstream), "--output", str(self.output),
                                 "--suite", "Sha2"])
        self.assertEqual(result, 1)
        self.assertFalse(receipt.exists())
        self.assertEqual(check.read_json(self.output / "partial-report.json")["status"], "incomplete")

    def test_failed_step_is_recorded_without_success_receipt(self):
        inputs = copy.deepcopy(self.inputs)
        inputs["tools"]["fake_landrun"] = {"path": "/fixture/fake-landrun.sh"}
        inputs["tools"]["lean4export"] = {"path": "/fixture/lean4export"}
        step = self.data["checks"][0]
        failed = dict(step, exit_code=2)
        with patch.object(check, "snapshot", return_value=inputs), \
                patch.object(check, "run_step", return_value=failed):
            result = check.main(["--upstream", str(self.upstream), "--output", str(self.output),
                                 "--suite", "Sha2"])
        self.assertEqual(result, 1)
        self.assertFalse((self.output / "check-receipt.json").exists())
        partial = check.read_json(self.output / "partial-report.json")
        self.assertEqual(partial["completed_checks"][0]["exit_code"], 2)

    def test_inputs_changing_after_successful_steps_prevent_receipt(self):
        before = copy.deepcopy(self.inputs)
        before["tools"]["fake_landrun"] = {"path": "/fixture/fake-landrun.sh"}
        before["tools"]["lean4export"] = {"path": "/fixture/lean4export"}
        after = copy.deepcopy(before)
        after["repositories"]["upstream"]["source_sha256"]["x"] = "changed"
        with patch.object(check, "snapshot", side_effect=[before, after]), \
                patch.object(check, "run_step", side_effect=self.data["checks"]):
            result = check.main(["--upstream", str(self.upstream), "--output", str(self.output),
                                 "--suite", "Sha2"])
        self.assertEqual(result, 1)
        self.assertFalse((self.output / "check-receipt.json").exists())
        self.assertIn("Inputs changed", check.read_json(self.output / "partial-report.json")["error"])


class RepositorySnapshotTests(unittest.TestCase):
    def test_index_flags_cannot_hide_changed_committed_bytes(self):
        for flag in ("--assume-unchanged", "--skip-worktree"):
            with self.subTest(flag=flag), tempfile.TemporaryDirectory(prefix="crypto-reuse-index-test-") as tmp:
                root = Path(tmp)
                def git(*args):
                    return subprocess.check_output(["git", "-C", str(root), *args], text=True,
                                                   stderr=subprocess.STDOUT).strip()
                git("init", "-q")
                source = root / "Proof.lean"
                source.write_text("theorem fixture : True := True.intro\n")
                git("add", "Proof.lean")
                git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                    "-c", "commit.gpgsign=false", "commit", "-qm", "fixture")
                commit = git("rev-parse", "HEAD")
                git("update-index", flag, "Proof.lean")
                source.write_text("theorem fixture : False := by sorry\n")
                self.assertEqual(git("diff", "--name-only", "HEAD"), "")
                with self.assertRaisesRegex(ValueError, "committed Git blob"):
                    check.git_snapshot(root, commit)

    def test_nested_directory_cannot_claim_enclosing_repository_pin(self):
        with tempfile.TemporaryDirectory(prefix="crypto-reuse-nested-test-") as tmp:
            root = Path(tmp)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            nested = root / "nested"
            nested.mkdir()
            # The root identity must be rejected even before consulting HEAD.
            with self.assertRaisesRegex(ValueError, "root of the pinned checkout"):
                check.git_snapshot(nested, "a" * 40)

    def test_uninitialized_gitlinks_are_explicit_and_block_extraction_claim(self):
        with tempfile.TemporaryDirectory(prefix="crypto-reuse-submodule-test-") as tmp:
            root = Path(tmp)
            def git(*args):
                return subprocess.check_output(["git", "-C", str(root), *args], text=True,
                                               stderr=subprocess.STDOUT).strip()
            git("init", "-q")
            git("update-index", "--add", "--cacheinfo", "160000", "a" * 40, "vendor/xed")
            git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                "-c", "commit.gpgsign=false", "commit", "-qm", "fixture")
            (root / "vendor/xed").mkdir(parents=True)
            commit = git("rev-parse", "HEAD")
            state = check.git_snapshot(root, commit)
            self.assertEqual(state["submodules"]["vendor/xed"], {"commit": "a" * 40, "initialized": False})
            with self.assertRaises(ValueError):
                check.git_snapshot(root, commit, require_submodules=True)

    def test_exact_commit_tracks_hashes_and_rejects_changed_or_extra_source(self):
        with tempfile.TemporaryDirectory(prefix="crypto-reuse-source-test-") as tmp:
            root = Path(tmp)
            def git(*args):
                return subprocess.check_output(["git", "-C", str(root), *args], text=True,
                                               stderr=subprocess.STDOUT).strip()
            git("init", "-q")
            (root / "Proof.lean").write_text("theorem fixture : True := True.intro\n")
            (root / ".gitignore").write_text(".lake/\n")
            git("add", "Proof.lean", ".gitignore")
            git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                "-c", "commit.gpgsign=false", "commit", "-qm", "fixture")
            commit = git("rev-parse", "HEAD")
            result = check.git_snapshot(root, commit)
            self.assertEqual(result["source_sha256"]["Proof.lean"], check.sha256(root / "Proof.lean"))
            with self.assertRaises(ValueError):
                check.git_snapshot(root, "f" * 40)
            (root / "Untracked.lean").write_text("axiom nope : False\n")
            with self.assertRaises(ValueError):
                check.git_snapshot(root, commit)
            (root / "Untracked.lean").unlink()
            (root / "Proof.lean").write_text("theorem fixture : True := by sorry\n")
            with self.assertRaises(ValueError):
                check.git_snapshot(root, commit)


class ProcessCleanupTests(unittest.TestCase):
    @unittest.skipUnless(os.name == "posix", "POSIX replay process groups")
    def test_timeout_kills_child_that_ignores_term_after_parent_exits(self):
        with tempfile.TemporaryDirectory(prefix="crypto-reuse-timeout-test-") as tmp:
            root = Path(tmp)
            marker = root / "surviving-child"
            child = ("import signal,time; from pathlib import Path; "
                     "signal.signal(signal.SIGTERM, signal.SIG_IGN); "
                     "print('child ready',flush=True); time.sleep(2); "
                     f"Path({str(marker)!r}).write_text('leaked')")
            parent = ("import subprocess,sys; "
                      f"subprocess.Popen([sys.executable,'-c',{child!r}]).wait()")
            step = {"suite": "Fixture", "stage": "proof-library", "cwd": str(root),
                    "command": [sys.executable, "-c", parent]}
            record = check.run_step(step, root, dict(os.environ), 1, {})
            self.assertEqual(record["exit_code"], -1)
            log = (root / record["log"]).read_text()
            self.assertIn("child ready", log)
            self.assertIn("exceeded timeout", log)
            time.sleep(1.5)
            self.assertFalse(marker.exists(), "Timed-out proof child survived its parent")

    def test_cleanup_kills_group_even_if_parent_already_exited(self):
        from unittest.mock import Mock
        process = Mock(pid=12345)
        process.wait.return_value = 0
        with patch.object(check.os, "killpg") as kill:
            check.stop_process_group(process)
        self.assertEqual(kill.call_args_list,
                         [unittest.mock.call(12345, signal.SIGTERM),
                          unittest.mock.call(12345, signal.SIGKILL)])


if __name__ == "__main__":
    unittest.main()
