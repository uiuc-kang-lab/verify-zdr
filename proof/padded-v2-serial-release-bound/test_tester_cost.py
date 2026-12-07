"""Focused tests for the selected terminal singleton modeled tester costs."""

from copy import deepcopy
from pathlib import Path
from types import SimpleNamespace
import runpy
import unittest

HERE = Path(__file__).resolve().parent
METER = runpy.run_path(str(HERE / "tester_cost.py"))
PRICING = SimpleNamespace(**runpy.run_path(str(HERE.parent / "padded-v2-release-pricing/check.py")))


def pin(text):
    return PRICING.digest(text.encode())


class TesterCostTest(unittest.TestCase):
    def setUp(self):
        self.tape = pin("original tape")
        shared = {"workload_sha256": pin("selected workload"), "roster_sha256": pin("named worker"),
                  "roster_mass": 6, "workers": 1, "fuel": 4}
        self.selection = {
            "profile_sha256": METER["PROFILE_SHA256"],
            "proof_mode": "optional_ticket",
            "proof_sha256": METER["TERMINAL_PROOFS"]["optional_ticket"],
            "host_law_sha256": pin("original host law"),
            "host_policy_sha256": pin("selected policy replay"),
            "shared": shared,
        }
        self.policy = {
            "host_law_sha256": self.selection["host_law_sha256"],
            "policy_sha256": pin("original host policy"),
            "terminal_test_sha256": pin("original terminal test"),
            "choices": {self.tape: {}},
        }
        self.config = {
            "subject": {"workload_sha256": shared["workload_sha256"], "roster_sha256": shared["roster_sha256"],
                        "tester_domain_sha256": pin("exact tester domain")},
            "roster_mass": shared["roster_mass"],
            "workers": [None],
            "limits": {
                "time_unit": "modeled operation units", "complete_tester_time": 180,
                "fuel": shared["fuel"], "evidence_sha256": pin("separately authenticated cost statement"),
            },
            "primitives": {"first_ddh": {"through_time": 180}, "response_full_block": {"through_time": 180}},
        }
        self.statement = {
            "format": METER["FORMAT"],
            "context": self.scope(),
            "callbacks": {"choose": 2, "receive": 3, "test": 7},
            "roles": {
                role: {"tester_invocations": 3 if role == "response_full_block" else 1,
                       "overhead": {"setup": 3, "population_sampling": 5, "focused_challenge": 7,
                                    "local_crypto": 11, "other": 13}}
                for role in PRICING.LEAVES
            },
        }

    def scope(self):
        return METER["scope"](self.selection, self.policy, self.tape, self.config, PRICING)

    def replay(self):
        return METER["replay"](self.statement, self.scope(), self.config, PRICING)

    def test_pinned_strict_meter_and_sources(self):
        self.assertEqual(METER["checked_meter"](PRICING), METER["METER_SHA256"])

    def test_separately_prices_selection_replay_and_role_repeats(self):
        result = self.replay()
        self.assertEqual(result["status"], "conditional_modeled_tester_work")
        self.assertEqual(result["callbacks_per_invocation"], {"choose": 8, "receive": 8, "test": 1})
        self.assertEqual(result["outside_worker_setup"], 0)
        self.assertEqual(result["outside_worker_traffic_seals"], 0)
        self.assertEqual(result["max_complete_modeled_work"], 180)
        self.assertEqual(result["roles"]["first_ddh"]["complete_modeled_work"], 86)
        block = result["roles"]["response_full_block"]
        self.assertEqual((block["tester_invocations"], block["callback_cost"], block["complete_modeled_work"]),
                         (3, 141, 180))

    def test_rejects_unsupported_profile_proof_and_non_singleton_roster(self):
        original = deepcopy(self.selection)
        for field, changed in (
            ("proof_mode", "direct_return"), ("proof_sha256", pin("other proof")),
            ("profile_sha256", pin("other profile")),
        ):
            with self.subTest(field=field):
                self.selection = {**original, field: changed}
                with self.assertRaisesRegex(ValueError, "selected terminal serial V2 profile and proof"):
                    self.scope()
        self.selection = original
        self.selection["shared"]["workers"] = 2
        self.config["workers"].append(None)
        with self.assertRaisesRegex(ValueError, "exactly one original roster worker"):
            self.scope()

    def test_accepts_the_exact_early_terminal_proof(self):
        self.selection["proof_mode"] = "early_terminal"
        self.selection["proof_sha256"] = METER["TERMINAL_PROOFS"]["early_terminal"]
        self.statement["context"] = self.scope()
        self.assertEqual(self.replay()["max_complete_modeled_work"], 180)

    def test_rejects_crossed_experiment_inputs(self):
        context = deepcopy(self.statement["context"])
        for field, other in (
            ("host_tape_sha256", pin("other tape")), ("policy_sha256", pin("other policy")),
            ("terminal_test_sha256", pin("other test")), ("meter_sha256", pin("other meter")),
            ("tester_domain_sha256", pin("other tester domain")), ("fuel", 9), ("time_unit", "a different unit"),
        ):
            with self.subTest(field=field):
                self.statement["context"] = {**context, field: other}
                with self.assertRaisesRegex(ValueError, "different original scope"):
                    self.replay()
        self.statement["context"] = context
        self.config["subject"]["workload_sha256"] = pin("different priced subject")
        with self.assertRaisesRegex(ValueError, "changes the selected release workload"):
            self.replay()

    def test_rejects_missing_original_host_policy_or_tape(self):
        self.policy["choices"] = {}
        with self.assertRaisesRegex(ValueError, "original tape on the selected host law"):
            self.replay()
        self.selection.pop("host_policy_sha256")
        with self.assertRaisesRegex(ValueError, "original host policy and terminal test"):
            self.replay()

    def test_rejects_understated_role_and_common_limits(self):
        self.config["primitives"]["response_full_block"]["through_time"] = 179
        with self.assertRaisesRegex(ValueError, "response_full_block primitive through time omits"):
            self.replay()
        self.config["primitives"]["response_full_block"]["through_time"] = 180
        self.config["limits"]["complete_tester_time"] = 179
        self.statement["context"] = self.scope()
        with self.assertRaisesRegex(ValueError, "declared complete tester time omits"):
            self.replay()

    def test_rejects_missing_cost_category_and_omitted_primitive_role(self):
        original = deepcopy(self.statement["roles"])
        self.statement["roles"]["first_ddh"]["overhead"].pop("population_sampling")
        with self.assertRaisesRegex(ValueError, "first_ddh aggregate overhead"):
            self.replay()
        self.statement["roles"] = original
        self.statement["roles"].pop("first_public_salt_extract")
        with self.assertRaisesRegex(ValueError, "complete primitive tester roles"):
            self.replay()

    def test_rejects_unknown_priced_role(self):
        self.config["primitives"]["other"] = {"through_time": 180}
        with self.assertRaisesRegex(ValueError, "unexpected priced primitive role"):
            self.replay()

    def test_rejects_noninteger_negative_or_zero_repeat_cost_inputs(self):
        self.statement["callbacks"]["receive"] = False
        with self.assertRaisesRegex(ValueError, "receive callback price"):
            self.replay()
        self.statement["callbacks"]["receive"] = 3
        self.statement["roles"]["first_ddh"]["tester_invocations"] = 0
        with self.assertRaisesRegex(ValueError, "first_ddh tester invocation cap"):
            self.replay()
        self.statement["roles"]["first_ddh"]["tester_invocations"] = 1
        self.statement["roles"]["first_ddh"]["overhead"]["local_crypto"] = -1
        with self.assertRaisesRegex(ValueError, "first_ddh local_crypto cost"):
            self.replay()

    def test_zero_fuel_still_caps_terminal_test(self):
        self.config["limits"]["fuel"] = self.selection["shared"]["fuel"] = 0
        self.statement["context"] = self.scope()
        result = self.replay()
        self.assertEqual(result["callbacks_per_invocation"], {"choose": 0, "receive": 0, "test": 1})
        self.assertEqual(result["roles"]["response_full_block"]["complete_modeled_work"], 60)

    def test_external_statement_pin_can_be_limits_evidence_without_a_cycle(self):
        self.config["limits"]["evidence_sha256"] = PRICING.digest(PRICING.canonical(self.statement))
        self.assertEqual(self.replay()["max_complete_modeled_work"], 180)


if __name__ == "__main__":
    unittest.main()
