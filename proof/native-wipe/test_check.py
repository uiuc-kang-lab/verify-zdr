#!/usr/bin/env python3
"""Fail-closed checker tests; no compiler, service build or prover is executed."""
import copy
from contextlib import ExitStack, redirect_stdout
import importlib.util
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location("native_wipe_checker_tests", Path(__file__).with_name("check.py"))
check = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(check)


def closed_log(theorems=check.THEOREMS):
    # These are parser fixtures, never evidence that the actual cleanup
    # statements have been proved. The real checker executes the pinned proof.
    return "kernel diagnostic\n" + "".join(
        f"ZDR_THEOREM {name}\n|- fixture_statement\nZDR_END_THEOREM {name}\n"
        for name in theorems) + check.COMPLETION + "\n"


class LogTests(unittest.TestCase):
    def test_complete_closed_output_is_recognized(self):
        self.assertEqual(tuple(check.validate_log(closed_log())), check.THEOREMS)

    def test_truncated_missing_duplicate_and_open_theorems_are_rejected(self):
        valid = closed_log()
        attacks = [valid[:-10]]
        for name in check.THEOREMS:
            start = f"ZDR_THEOREM {name}\n"
            end = f"ZDR_END_THEOREM {name}\n"
            block = start + "|- fixture_statement\n" + end
            attacks += [valid.replace(block, ""), valid.replace(block, block + block),
                        valid.replace(block, start + "assumption |- fixture_statement\n" + end),
                        valid.replace(block, start + end), valid.replace(end, "")]
        for i, attack in enumerate(attacks):
            with self.subTest(attack=i), self.assertRaises(RuntimeError):
                check.validate_log(attack)

    def test_reordered_theorems_and_false_completion_are_rejected(self):
        valid = closed_log()
        first, second = check.THEOREMS[:2]
        reversed_names = valid.replace(first, "TEMPORARY").replace(second, first).replace("TEMPORARY", second)
        for attack in (reversed_names, valid.replace(check.COMPLETION, ""),
                       check.COMPLETION + "\n" + valid, valid + "unexpected trailing output\n"):
            with self.subTest(attack=attack[-80:]), self.assertRaises(RuntimeError):
                check.validate_log(attack)

    def test_errors_cannot_be_hidden_by_a_complete_footer(self):
        for error in ("Error: rejected", "Exception: Failure", "Fatal error: native replay failed"):
            for position in (0, len(closed_log())):
                attack = closed_log()[:position] + error + "\n" + closed_log()[position:]
                with self.subTest(error=error, position=position), self.assertRaises(RuntimeError):
                    check.validate_log(attack)


class BindingTests(unittest.TestCase):
    def test_source_and_proof_input_changes_are_rejected(self):
        before = {"tee/src/memory.rs": "source", "proof/native-wipe/clear_bytes.ml": "proof"}
        for name in before:
            after = dict(before, **{name: "replaced"})
            with self.subTest(input=name), self.assertRaises(RuntimeError):
                check.check_unchanged(before, after, {})
        with self.assertRaises(RuntimeError):
            check.check_unchanged(before, {**before, "new-input": "injected"}, {})

    def test_proof_executable_tool_and_extracted_code_changes_are_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            paths = [Path(directory) / name for name in ("proof.native", "ocamlopt", "helper.bin", "hmac.bin")]
            for path in paths:
                path.write_bytes(b"authenticated")
            files = {str(path): check.sha(path) for path in paths}
            check.check_unchanged({}, {}, files)
            for path in paths:
                path.write_bytes(b"substituted")
                with self.subTest(input=path.name), self.assertRaises(RuntimeError):
                    check.check_unchanged({}, {}, files)
                path.write_bytes(b"authenticated")

    def test_module_compiler_dispatch_shell_and_loader_injection_is_removed(self):
        keys = ("HOLLIGHT_LOAD_PATH", "HOL_ML_PATH", "OCAMLPATH", "OCAMLPARAM",
                "OCAMLFIND_COMMANDS", "OCAMLFIND_CONF", "OCAMLFIND_TOOLCHAIN",
                "OCAMLLIB", "OCAML_TOPLEVEL_PATH", "OCAMLRUNPARAM", "OCAML_FUTURE_OVERRIDE",
                "CAMLLIB", "CAML_LD_LIBRARY_PATH", "MAKEFILES", "MAKEFLAGS", "MFLAGS",
                "BASH_ENV", "ENV", "LIBRARY_PATH", "LD_PRELOAD", "LD_LIBRARY_PATH", "LD_AUDIT",
                "DYLD_INSERT_LIBRARIES", "DYLD_LIBRARY_PATH", "DYLD_FALLBACK_LIBRARY_PATH",
                "DYLD_FUTURE_OVERRIDE")
        ambient = {key: "/untrusted/injection" for key in keys}
        ambient.update(PATH="/selected/tools", HOME="/selected/home", HOLDIR="/untrusted/hol",
                       HOLLIGHT_DIR="/untrusted/hol", HOLLIGHT_USE_MODULE="0")
        with patch.dict(os.environ, ambient, clear=True):
            env = check.environment(Path("/authenticated/hol"))
        for key in keys:
            self.assertNotIn(key, env)
        self.assertEqual(env["PATH"], "/selected/tools")
        self.assertEqual(env["HOME"], "/selected/home")
        self.assertEqual(env["HOLDIR"], "/authenticated/hol")
        self.assertEqual(env["HOLLIGHT_DIR"], "/authenticated/hol")
        self.assertEqual(env["HOLLIGHT_USE_MODULE"], "1")


class GmpTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="native-wipe-gmp-test-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.archive = self.root / "libgmp.a"
        self.archive.write_bytes(b"!<arch>\nfixture static archive bytes")

    def test_explicit_archive_is_bound_without_mutating_process_environment(self):
        with patch.dict(os.environ, {"LIBRARY_PATH": "/unrecorded/ambient"}):
            env = check.environment(self.root / "hol")
            self.assertNotIn("LIBRARY_PATH", env)
            self.assertIsNone(check.validate_gmp(None))
            self.assertNotIn("LIBRARY_PATH", env)
            result = check.validate_gmp(self.archive)
            self.assertNotIn("LIBRARY_PATH", env)
            self.assertEqual(os.environ["LIBRARY_PATH"], "/unrecorded/ambient")
        self.assertEqual(Path(result["path"]), self.archive.resolve())
        self.assertEqual(result["sha256"], check.sha(self.archive))

    def test_missing_wrong_name_directory_symlink_and_nonarchive_are_rejected(self):
        wrong_name = self.root / "substitute.a"
        wrong_name.write_bytes(self.archive.read_bytes())
        directory = self.root / "directory/libgmp.a"
        directory.mkdir(parents=True)
        link = self.root / "link/libgmp.a"
        link.parent.mkdir()
        link.symlink_to(self.archive)
        for invalid in (self.root / "missing/libgmp.a", wrong_name, directory, link):
            with self.subTest(path=invalid), self.assertRaises(RuntimeError):
                check.validate_gmp(invalid)
        for invalid_bytes in (b"", b"not an archive", b"!<thin>\nexternal object references"):
            self.archive.write_bytes(invalid_bytes)
            with self.subTest(data=invalid_bytes), self.assertRaises(RuntimeError):
                check.validate_gmp(self.archive)

    def test_dynamic_library_shadows_are_rejected(self):
        for name in ("libgmp.dylib", "libgmp.10.dylib", "libgmp.so", "libgmp.so.10", "libgmp.tbd"):
            shadow = self.root / name
            shadow.write_bytes(b"potential dynamic library")
            with self.subTest(shadow=name), self.assertRaises(RuntimeError):
                check.validate_gmp(self.archive)
            shadow.unlink()


class MainTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="native-wipe-checker-test-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.out = self.root / "out"
        self.out.mkdir()
        self.tools = self.root / "tools"
        self.tools.mkdir()
        self.receipt = self.out / "receipt.json"
        self.receipt.write_text(json.dumps({"passed": True, "stale": "must be replaced"}))

    def invoke(self, *arguments):
        command = ["check.py", "--output", str(self.out), "--tools", str(self.tools), *arguments]
        with patch.object(check.sys, "argv", command), redirect_stdout(io.StringIO()):
            try:
                result = check.main()
            except SystemExit as error:
                result = error.code
        return result, json.loads(self.receipt.read_text())

    def assert_failed_receipt(self, result, receipt):
        self.assertNotEqual(result, 0)
        self.assertIs(receipt["passed"], False)
        self.assertNotIn("stale", receipt)
        self.assertIs(receipt["whole_program"], False)
        self.assertTrue(receipt.get("failure"))

    def test_whole_program_refusal_replaces_prior_success_without_building(self):
        with patch.object(check.elf.machine, "build") as build:
            self.assert_failed_receipt(*self.invoke("--require-whole-program"))
        build.assert_not_called()

    def test_invalid_step_timeout_cannot_leave_prior_success(self):
        with patch.object(check.elf.machine, "build") as build:
            self.assert_failed_receipt(*self.invoke("--timeout-seconds", "0"))
        build.assert_not_called()

    def test_input_failure_and_interrupt_replace_prior_success(self):
        for error in (RuntimeError("source unavailable"), KeyboardInterrupt()):
            self.receipt.write_text(json.dumps({"passed": True, "stale": True}))
            with self.subTest(error=type(error).__name__), patch.object(check, "inputs", side_effect=error):
                self.assert_failed_receipt(*self.invoke())

    def fake_replay(self, hook=None, source_drift=False, gmp=False, mode=None, reported_theorems=None):
        """Mock only external work, leaving main's acceptance/binding logic live."""
        expected_theorems = check.THEOREMS
        if mode == "--caller-lemmas-only":
            expected_theorems = check.HELPER_THEOREMS + check.CALLER_LEMMAS
        elif mode == "--hmac-entry-contract":
            expected_theorems = check.HMAC_ENTRY_THEOREMS
        hol, s2n = self.tools / "hol", self.tools / "s2n"
        hol.mkdir(); s2n.mkdir()
        archive = self.root / "libgmp.a"
        if gmp:
            archive.write_bytes(b"!<arch>\nfixture static GMP")
            (self.root / "libm.a").write_bytes(b"unrecorded transitive library shadow")
        programs = ("ocaml", "ocamlc", "ocamlopt", "ocamlopt.byte", "ocamlmktop", "ocamlfind", "camlp5", "camlp5r",
                    "make", "clang", "rustc", "cargo")
        binaries = self.root / "bin"
        binaries.mkdir()
        for name in programs:
            (binaries / name).write_bytes(name.encode())
        # Preserve the old target so a path retarget cannot be detected merely
        # by hashing the originally resolved file again.
        (binaries / "ocaml").rename(binaries / "ocaml-original")
        (binaries / "ocaml").symlink_to("ocaml-original")
        sysroot = self.root / "sysroot"
        for relative in ("bin/rustc", "bin/cargo", "lib/rustlib/aarch64-apple-darwin/bin/rust-lld"):
            path = sysroot / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(relative.encode())
        inventory = {name: {"archive_sha256": "archive", "source_sha256": {"base.ml": "source"},
                            "allowed_generated_files": []} for name in ("hol_light", "s2n_bignum")}
        inventories = [copy.deepcopy(inventory), copy.deepcopy(inventory)]
        if source_drift:
            inventories[1]["hol_light"]["source_sha256"]["base.ml"] = "substituted"
        sources = [(dict(hol_light=hol, s2n_bignum=s2n), item) for item in inventories]

        def build(out, version, assurance):
            self.assertFalse(assurance)
            artifact = out / "service"
            artifact.write_bytes(b"fixture ELF; extractor mocked")
            log = out / "default-build.log"
            log.write_text("fixture service build\n")
            return artifact, {"log": log.name, "log_sha256": check.sha(log)}

        def run(command, cwd, env, log, timeout):
            expected_dispatch = " ".join(name + "=" + str((binaries / name).resolve())
                                         for name in ("ocamlc", "ocamlopt", "ocamlmktop"))
            self.assertEqual(env["OCAMLFIND_COMMANDS"], expected_dispatch)
            self.assertNotIn("BASH_ENV", env)
            if gmp:
                library_path = Path(env["LIBRARY_PATH"])
                self.assertTrue(library_path.resolve().is_relative_to(self.out.resolve()))
                self.assertEqual([p.name for p in library_path.iterdir()], ["libgmp.a"])
                self.assertEqual((library_path / "libgmp.a").read_bytes(), b"!<arch>\nfixture static GMP")
            else:
                self.assertNotIn("LIBRARY_PATH", env)
            log.write_text("fixture external step\n")
            if log.name == "hol-build.log":
                for name in ("hol_lib.cmxa", "hol_lib.a", "pa_j.cmo", "hol.sh"):
                    (hol / name).write_bytes(name.encode())
            elif log.name == "proof-inline.log":
                template = Path(command[-2]).read_text()
                self.assertIn('clear_bytes.ml', template)
                self.assertIn('hmac.ml', template)
                self.assertEqual('hmac_entry.ml' in template, "HMAC_SUBROUTINE_PADS_ZERO" in expected_theorems)
                self.assertTrue(template.endswith(check.proof_footer(expected_theorems)))
                self.assertEqual(Path(env["ZDR_HMAC_BIN"]).read_bytes(), b"\0" * 292)
                Path(command[-1]).write_text("fixture expanded proof\n")
            elif log.name in ("proof-build.log", "proof-link.log"):
                Path(command[command.index("-o") + 1]).write_bytes(log.name.encode())
            elif log.name == "proof.log":
                log.write_text(closed_log(expected_theorems if reported_theorems is None else reported_theorems))
                if hook:
                    hook(binaries, command[0])

        with ExitStack() as stack:
            stack.enter_context(patch.dict(os.environ, {
                "OCAMLFIND_COMMANDS": "ocamlopt=/untrusted/compiler", "BASH_ENV": "/untrusted/startup"}))
            stack.enter_context(patch.object(check, "inputs", return_value={"source": "original"}))
            stack.enter_context(patch.object(check, "source_inventory", side_effect=sources))
            stack.enter_context(patch.object(check.shutil, "which", side_effect=lambda name: str(binaries / name)))
            stack.enter_context(patch.object(check.subprocess, "check_output", side_effect=lambda cmd, **kw:
                "rustc 1.100.0 (fixture)\nhost: aarch64-apple-darwin\n" if "-vV" in cmd else str(sysroot)))
            stack.enter_context(patch.object(check.elf.machine, "build", side_effect=build))
            stack.enter_context(patch.object(check.elf, "extract", return_value={
                "words": {"helper": [0] * 6, "noise_adapter": [0] * 3},
                "symbols": {"helper": {"symbol": "clear_bytes"},
                            "noise_adapter": {"symbol": "noise_wipe"}}}))
            stack.enter_context(patch.object(check.elf, "extract_hmac", return_value={
                "caller": {"symbol": "hmac"}, "words": [0] * 73,
                "hash_dependency": {"metadata": {"symbol": "hash"},
                                    "words": [0] * 41, "proved": False},
                "conditional_on_hash_contract": True}))
            stack.enter_context(patch.object(check.elf.machine, "symbols", return_value=(
                [{"symbol": "clear_bytes"}, {"symbol": "noise_wipe"}, {"symbol": "hmac"},
                 {"symbol": "hash"}, {"symbol": "uncovered"}],
                [{"file_bytes": 512}])))
            stack.enter_context(patch.object(check.reuse, "run", side_effect=run))
            args = ["--gmp-archive", str(archive)] if gmp else []
            if mode:
                args.append(mode)
            return self.invoke(*args)

    def test_partial_replay_keeps_the_whole_caller_uncovered(self):
        result, receipt = self.fake_replay(mode="--caller-lemmas-only")
        self.assertEqual(result, 0, receipt)
        self.assertEqual(receipt["requested_proof"], "caller_lemmas")
        self.assertEqual(receipt["conditional_caller_code_bytes"], 0)
        self.assertEqual(receipt["coverage"]["conditional_function_symbols"], [])
        self.assertIn({"symbol": "hmac"}, receipt["coverage"]["uncovered_function_symbols"])
        self.assertNotIn("HMAC_SUBROUTINE_PADS_ZERO", receipt["theorems"])
        with self.assertRaises(RuntimeError):
            check.validate_log(closed_log(check.HELPER_THEOREMS + check.CALLER_LEMMAS))

    def test_entry_contract_acceptance_preserves_outstanding_hash_and_trace_obligations(self):
        result, receipt = self.fake_replay(mode="--hmac-entry-contract")
        self.assertEqual(result, 0, receipt)
        self.assertEqual(receipt["requested_proof"], "hmac_entry_contract")
        self.assertEqual(set(receipt["theorems"]),
                         set(check.HELPER_THEOREMS + check.CALLER_LEMMAS + ("HMAC_SUBROUTINE_PADS_ZERO",)))
        self.assertEqual(receipt["certified_code_bytes"], 36)
        self.assertEqual(receipt["conditional_caller_code_bytes"], 292)
        self.assertEqual(receipt["coverage"]["conditional_function_symbols"], [{"symbol": "hmac"}])
        self.assertIn({"symbol": "hash"}, receipt["coverage"]["uncovered_function_symbols"])
        self.assertFalse(receipt["coverage"]["cleanup_suffix_trace_proved"])
        self.assertFalse(receipt["coverage"]["native_hash_contract_discharged"])
        self.assertFalse(receipt["whole_program"])
        dependency, = receipt["unproved_dependencies"]
        self.assertEqual(dependency["used_by"], ["HMAC_SUBROUTINE_PADS_ZERO"])
        self.assertFalse(dependency["discharged"])
        with self.assertRaisesRegex(RuntimeError, "HMAC_CLEANUP_SUFFIX_SAFE"):
            check.validate_log(closed_log(check.HMAC_ENTRY_THEOREMS))

    def test_entry_contract_mode_rejects_posthash_only_replay(self):
        result, receipt = self.fake_replay(mode="--hmac-entry-contract",
                                           reported_theorems=check.HELPER_THEOREMS + check.CALLER_LEMMAS)
        self.assert_failed_receipt(result, receipt)
        self.assertIn("HMAC_SUBROUTINE_PADS_ZERO", receipt["failure"])
        self.assertNotIn("conditional_caller_code_bytes", receipt)

    def test_mocked_external_success_exercises_all_final_bindings(self):
        result, receipt = self.fake_replay()
        self.assertEqual(result, 0, receipt)
        self.assertTrue(receipt["passed"])
        self.assertEqual(set(receipt["theorems"]), set(check.THEOREMS))
        self.assertEqual(receipt["certified_code_bytes"], 36)
        self.assertEqual(receipt["conditional_caller_code_bytes"], 292)
        self.assertEqual(receipt["coverage"]["conditional_function_symbols"], [{"symbol": "hmac"}])
        self.assertIs(receipt["coverage"]["native_hash_contract_discharged"], False)
        self.assertEqual(receipt["coverage"]["uncovered_function_symbols"],
                         [{"symbol": "hash"}, {"symbol": "uncovered"}])

    def test_post_replay_upstream_source_drift_fails_closed(self):
        result, receipt = self.fake_replay(source_drift=True)
        self.assert_failed_receipt(result, receipt)
        self.assertIn("Pinned upstream sources changed", receipt["failure"])

    def test_post_replay_proof_executable_change_fails_closed(self):
        result, receipt = self.fake_replay(
            hook=lambda binaries, executable: Path(executable).write_bytes(b"substituted"))
        self.assert_failed_receipt(result, receipt)
        self.assertIn("Verified input or executable changed", receipt["failure"])

    def test_post_replay_caller_bytes_change_fails_closed(self):
        result, receipt = self.fake_replay(hook=lambda binaries, executable:
            Path(executable).with_name("hmac.bin").write_bytes(b"substituted caller"))
        self.assert_failed_receipt(result, receipt)
        self.assertIn("Verified input or executable changed", receipt["failure"])

    def test_tool_symlink_retarget_cannot_escape_final_binding(self):
        def retarget(binaries, executable):
            (binaries / "replacement").write_bytes(b"substituted tool")
            (binaries / "ocaml").unlink()
            (binaries / "ocaml").symlink_to("replacement")
        result, receipt = self.fake_replay(hook=retarget)
        self.assert_failed_receipt(result, receipt)
        self.assertIn("Tool invocation changed", receipt["failure"])

    def test_explicit_gmp_archive_replacement_after_proof_fails_closed(self):
        def replace_archive(binaries, executable):
            (self.root / "libgmp.a").write_bytes(b"!<arch>\nsubstituted GMP")
        result, receipt = self.fake_replay(gmp=True, hook=replace_archive)
        self.assert_failed_receipt(result, receipt)
        self.assertIn("changed", receipt["failure"])

    def test_explicit_gmp_uses_isolated_staging_without_sibling_libraries(self):
        result, receipt = self.fake_replay(gmp=True)
        self.assertEqual(result, 0, receipt)
        self.assertTrue(receipt["passed"])


if __name__ == "__main__":
    unittest.main()
