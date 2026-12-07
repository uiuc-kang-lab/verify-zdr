"""Exercise the custody runner with the enrolled observer and an owned local fixture PID."""
from contextlib import contextmanager
import json
from pathlib import Path
import runpy
import stat
import unittest
from unittest.mock import patch

import custody
import operate
import test_custody as fixture


class OperatorCustody(unittest.TestCase):
    def setUp(self):
        case = fixture.LaunchCustody("runTest")
        # Use that module's real signing keys and harmless relay-lifetime fixture.
        case.setUpClass()
        self.addCleanup(case.doClassCleanups)
        case.setUp()
        self.addCleanup(case.doCleanups)
        self.case = case
        self.output = case.work / "operator-output"
        self.request = case.work / "operation.json"
        self.forwarded = []
        before = case.work / "before.json"
        running = case.work / "running.json"
        before.write_bytes(b"[]\n")
        launch = json.loads(case.launch.read_bytes())
        profile = custody.QUALIFY["selected_profile"]()["selected_fixed_profile"]
        running.write_bytes(custody.GATE.canonical(
            [{**launch, "State": "RUNNING", "Flags": "NONE", "Measurements": profile["pcrs"]}]))
        sources = {role: case.selected[role] for role in ("client", "policy", "operator_key", "observer_key")}
        sources.update(installation_signature=case.installation, launch=case.launch, before=before, running=running)
        enrollment = {name: case.selected[name] for name in operate.ENROLLMENT}
        self.request.write_bytes(custody.GATE.canonical(
            {"enrollment": enrollment, "files": {role: str(path) for role, path in sources.items()},
             "sha256": {role: custody.BASE["sha"](sources[role].read_bytes()) for role in operate.INVENTORIES}}))

    @contextmanager
    def substituted_live_cut(self, error=None):
        original_run_path = runpy.run_path
        source = original_run_path(str(custody.READINESS))
        observer_source = source["prepare"].__globals__

        def prepared_source(path, *args, **kwargs):
            if Path(path) == custody.READINESS:
                return source
            return original_run_path(path, *args, **kwargs)

        def sample_listener(*, pid, pidfd, start_ticks, expected_sha256, port):
            with custody.DESCRIPTORS(pid, pidfd) as held:
                self.assertEqual(custody.start_ticks(held), start_ticks)
            return {"pid": pid, "start_ticks": start_ticks, "executable_sha256": expected_sha256,
                    "listener": {"port": port, "inode": 42, "fd": 3}, "monotonic_bracket_ns": [10, 20]}

        def capture(**arguments):
            self.forwarded.append(arguments["stop_on_complete_response"])
            self.assertEqual(arguments["launch"].read_bytes(), self.case.launch.read_bytes())
            with custody.DESCRIPTORS(arguments["relay_pid"], arguments["relay_pidfd"]):
                pass
            if error is not None:
                raise error

        with (patch.object(runpy, "run_path", side_effect=prepared_source),
              patch.dict(observer_source, {"sample_listener": sample_listener}),
              patch.dict(custody.QUALIFY, {"capture_authorized": capture})):
            yield

    def handoff(self, stages, *, missing_ready_once=False, wrong_ready=False, wrong_retirement=False):
        case = self.case

        def stage(name, output):
            stages.append(name)
            if name == "readiness_signature":
                self.assertEqual(self.forwarded, [])
                if missing_ready_once and stages.count(name) == 1:
                    return
                owner = case.operator if wrong_ready else case.observer
                fixture.sign(owner, (output / "readiness.json").read_bytes(), output / "readiness.sig")
            elif name == "capture_finished":
                self.assertEqual(self.forwarded, [True])
                case.finish()
            elif name == "retirement_inventory":
                self.assertIsNotNone(case.relay.poll())
                (output / "retirement-inventory.json").write_bytes(b"[]\n")
            elif name == "retirement_signature":
                owner = case.operator if wrong_retirement else case.observer
                fixture.sign(owner, (output / "retirement.json").read_bytes(), output / "retirement.sig")

        return stage

    def operate(self, handoff):
        operate.operate(self.request, self.case.directory, self.output, relay_pidfd=self.case.pidfd,
                        stop_on_complete_response=True, handoff=handoff)

    def test_signed_handoffs_keep_original_lease_through_retirement(self):
        stages = []
        with self.substituted_live_cut():
            self.operate(self.handoff(stages, missing_ready_once=True))
        self.assertEqual(stages, ["readiness_signature", "readiness_signature_missing", "readiness_signature",
                                  "capture_finished", "retirement_inventory", "retirement_signature"])
        self.assertFalse((self.case.directory / custody.ACTIVE).exists())
        claim = self.output / "launch-claim.json"
        receipt = self.output / "retirement-receipt.json"
        self.assertEqual(stat.S_IMODE(self.output.stat().st_mode), 0o700)
        self.assertEqual(stat.S_IMODE(claim.stat().st_mode), 0o600)
        self.assertEqual(json.loads(receipt.read_bytes())["retirement"]["claim_sha256"],
                         custody.BASE["sha"](claim.read_bytes()))

    def test_pre_capture_abort_keeps_active_and_never_forwards(self):
        def abort(stage, _):
            self.assertEqual(stage, "readiness_signature")
            raise EOFError("fixture abort")

        with self.substituted_live_cut(), self.assertRaisesRegex(EOFError, "fixture abort"):
            self.operate(abort)
        self.assertEqual(self.forwarded, [])
        self.assert_latched_without_retirement()

    def test_wrong_readiness_signature_fails_closed(self):
        stages = []
        with self.substituted_live_cut(), self.assertRaisesRegex(ValueError, "signature does not match"):
            self.operate(self.handoff(stages, wrong_ready=True))
        self.assertEqual(stages, ["readiness_signature"])
        self.assertEqual(self.forwarded, [])
        self.assert_latched_without_retirement()

    def test_expired_original_relay_is_not_a_missing_signature_retry(self):
        stages = []

        def exit_first(stage, _):
            stages.append(stage)
            self.case.finish()

        with self.substituted_live_cut(), self.assertRaisesRegex(ValueError, "original relay is no longer live"):
            self.operate(exit_first)
        self.assertEqual(stages, ["readiness_signature"])
        self.assertEqual(self.forwarded, [])
        self.assert_latched_without_retirement()

    def test_changed_original_inventory_is_not_a_missing_signature_retry(self):
        stages = []

        def change_inventory(stage, _):
            stages.append(stage)
            config = json.loads(self.request.read_bytes())
            Path(config["files"]["running"]).write_bytes(b"[]\n")

        with self.substituted_live_cut(), self.assertRaisesRegex(ValueError, "original running record differs"):
            self.operate(change_inventory)
        self.assertEqual(stages, ["readiness_signature"])
        self.assertEqual(self.forwarded, [])
        self.assert_latched_without_retirement()

    def test_wrong_retirement_signature_keeps_latch_after_capture(self):
        with self.substituted_live_cut(), self.assertRaisesRegex(ValueError, "signature does not match"):
            self.operate(self.handoff([], wrong_retirement=True))
        self.assertEqual(self.forwarded, [True])
        self.assert_latched_without_retirement()

    def test_admitted_capture_failure_can_retire_then_returns_original_failure(self):
        with (self.substituted_live_cut(InterruptedError("original capture interruption")),
              self.assertRaisesRegex(InterruptedError, "original capture interruption")):
            self.operate(self.handoff([]))
        self.assertFalse((self.case.directory / custody.ACTIVE).exists())
        self.assertTrue((self.output / "retirement-receipt.json").is_file())

    def test_retired_claim_keeps_exact_durable_receipt_if_export_fails(self):
        real_write = custody.QUALIFY["OLD"]["write_protected"]
        expected = []

        def fail_export(path, payload):
            if path.name == "retirement-receipt.json":
                expected.append(payload)
                raise OSError("fixture export failed")
            real_write(path, payload)

        with (self.substituted_live_cut(),
              patch.dict(custody.QUALIFY["OLD"], {"write_protected": fail_export}),
              self.assertRaisesRegex(OSError, "fixture export failed")):
            self.operate(self.handoff([]))
        retired = self.case.directory / f"retired-{custody.launch_key(fixture.LAUNCH)}.json"
        self.assertEqual(expected, [retired.read_bytes()])
        self.assertFalse((self.case.directory / custody.ACTIVE).exists())
        self.assertFalse((self.output / "retirement-receipt.json").exists())

    def assert_latched_without_retirement(self):
        active = self.case.directory / custody.ACTIVE
        self.assertEqual(active.read_bytes(), (self.output / "launch-claim.json").read_bytes())
        self.assertEqual(len(list(self.case.directory.glob("spent-*.json"))), 1)
        self.assertFalse((self.output / "retirement-receipt.json").exists())


if __name__ == "__main__":
    unittest.main()
