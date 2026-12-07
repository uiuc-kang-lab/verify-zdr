"""Check lower-mass graph translation against the exact graph and history audits."""
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import runpy
from types import SimpleNamespace
import unittest

import partial_kernel_graph as lower


HERE = Path(__file__).resolve().parent
PRICING = SimpleNamespace(**runpy.run_path(str(HERE.parent / "padded-v2-release-pricing/check.py")))
EXACT = lower.EXACT
HISTORIES = runpy.run_path(str(HERE / "kernel_graph_histories.py"))


def pin(label):
    return sha256(label.encode()).hexdigest()


TAPE = pin("original host tape")
VIEW = pin("original public view")
ACTION = pin("original permitted action")
LIVE = pin("matched live state")
STOP = pin("matched stop")
SELECTION = {"host_law_sha256": pin("original host law"), "shared": {"fuel": 1}}


def row(outcome, probability):
    return {"joint_outcome_sha256": outcome, "probability_lower": probability}


def pair(deployed, modeled=None):
    return {"deployed": deployed, "modeled": deployed if modeled is None else modeled}


def node(*, stopped, actions=None, view=VIEW):
    return {"public_history_sha256": view, "stopped": stopped, "deployed_stop_vote": True,
            "modeled_stop_vote": True, "actions": {} if actions is None else actions}


def graph(initial, roots, children):
    arm = {"initial": initial, "levels": [roots, children]}
    return {
        "format": lower.FORMAT,
        "reference_selection_sha256": PRICING.digest(PRICING.canonical(SELECTION)),
        "by_tape": {TAPE: {"real": arm, "ideal": deepcopy(arm)}},
    }


class LowerKernelGraphTest(unittest.TestCase):
    def check(self, document, *, translated=False):
        return lower.check(document, SELECTION, {TAPE: None}, 1, PRICING, {VIEW: frozenset((ACTION,))},
                           return_graph=translated)

    def test_unknown_residual_never_renormalizes_partial_mass(self):
        document = graph(pair([row(STOP, "1/2")], [row(STOP, "3/4")]), {STOP: node(stopped=True)}, {})
        original = deepcopy(document)
        report, roles, compiled = self.check(document, translated=True)
        self.assertEqual(report[TAPE]["real"], {
            "mismatch_upper": "1/2", "retained_lower": "1/2", "reachable_nodes_by_level": [1, 0],
        })
        self.assertEqual(document, original)
        sides = compiled["by_tape"][TAPE]["real"]["initial"]
        self.assertEqual([item["weight"] for item in sides["deployed"]], [2, 2])
        self.assertEqual([item["weight"] for item in sides["modeled"]], [3, 1])
        self.assertEqual(set(roles.values()), {STOP, VIEW})
        self.assertNotEqual(sides["deployed"][-1]["joint_outcome_sha256"], sides["modeled"][-1]["joint_outcome_sha256"])

    def test_nullable_and_empty_kernels_earn_no_retained_mass(self):
        for initial in (None, pair([]), pair([], [row(STOP, "1")])):
            with self.subTest(initial=initial):
                report, _ = self.check(graph(initial, {}, {}))
                self.assertEqual(report[TAPE]["real"], {
                    "mismatch_upper": "1", "retained_lower": "0", "reachable_nodes_by_level": [0, 0],
                })
        local = graph(pair([row(LIVE, "1")]), {LIVE: node(stopped=False, actions={ACTION: None})}, {})
        report, _ = self.check(local)
        self.assertEqual(report[TAPE]["real"]["mismatch_upper"], "1")

    def test_retained_lower_weights_multiply_at_matched_reached_nodes(self):
        partial = pair([row(STOP, "1/2")], [row(STOP, "3/4")])
        document = graph(pair([row(LIVE, "3/5")]), {LIVE: node(stopped=False, actions={ACTION: partial})},
                         {STOP: node(stopped=True)})
        report, _ = self.check(document)
        self.assertEqual(report[TAPE]["real"], {
            "mismatch_upper": "7/10", "retained_lower": "3/10", "reachable_nodes_by_level": [1, 1],
        })
        invalid = deepcopy(document)
        invalid["by_tape"][TAPE]["real"]["levels"][1].clear()
        with self.assertRaisesRegex(ValueError, "exact reachable matched outcomes"):
            self.check(invalid)

    def test_private_symbols_avoid_all_submitted_hashes_and_emit_no_fake_roles(self):
        zero = "0" * 64
        one = f"{1:064x}"
        two = f"{2:064x}"
        document = graph(pair([row(zero, "1/2"), row(one, "0")]),
                         {zero: node(stopped=True, view=two)}, {})
        report, roles, compiled = self.check(document, translated=True)
        self.assertEqual(report[TAPE]["real"]["retained_lower"], "1/2")
        sides = compiled["by_tape"][TAPE]["real"]["initial"]
        residuals = {sides[side][-1]["joint_outcome_sha256"] for side in sides}
        self.assertEqual(len(residuals), 2)
        self.assertFalse(residuals & {zero, one, two})
        self.assertEqual(set(roles.values()), {zero, one, two})
        self.assertEqual(self.check(document, translated=True), (report, roles, compiled))
        three = f"{3:064x}"
        _, _, reserved = lower.check(document, SELECTION, {TAPE: None}, 1, PRICING,
                                     {VIEW: frozenset((three,))}, return_graph=True)
        sides = reserved["by_tape"][TAPE]["real"]["initial"]
        self.assertFalse({sides[side][-1]["joint_outcome_sha256"] for side in sides} & {zero, one, two, three})

    def test_duplicate_oversummed_and_inexact_claims_reject(self):
        invalid = (
            ([row(STOP, "1/2"), row(STOP, "0")], "duplicate"),
            ([row(STOP, "2/3"), row(LIVE, "1/2")], "exceed one"),
            ([row(STOP, 0.5)], "exact rational"),
        )
        for rows, error in invalid:
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                self.check(graph(pair(rows), {}, {}))

    def test_compiled_graph_reuses_exact_history_validation(self):
        partial = pair([row(STOP, "1/2")])
        document = graph(pair([row(LIVE, "3/5")]), {LIVE: node(stopped=False, actions={ACTION: partial})},
                         {STOP: node(stopped=True)})
        report, _, compiled = self.check(document, translated=True)
        self.assertEqual(Fraction(report[TAPE]["real"]["retained_lower"]), Fraction(3, 10))
        graph_pin = PRICING.digest(PRICING.canonical(document))
        test_pin = pin("original finite terminal test")
        history = pin("reached full history")
        policy = {"terminal_test_sha256": test_pin, "initial_public_history_sha256": VIEW, "public_replies": {}}
        witness = {"format": HISTORIES["FORMAT"], "kernel_graph_sha256": graph_pin, "terminal_test_sha256": test_pin,
                   "by_tape": {TAPE: {arm: [{
                       LIVE: {"deployed_history_sha256": history, "modeled_history_sha256": history,
                              "arrival": {"kind": "initial"}}}, {
                       STOP: {"deployed_history_sha256": history, "modeled_history_sha256": history,
                              "arrival": {"kind": "silent_stop"}}},
                   ] for arm in ("real", "ideal")}}}
        roles = HISTORIES["check"](witness, compiled, graph_pin, policy, {TAPE: {history: True}}, PRICING, {})
        self.assertEqual(set(roles.values()), {history})

    def test_shared_exact_checker_still_binds_reference_and_actions(self):
        initial = pair([row(LIVE, "1/2")])
        missing_action = graph(initial, {LIVE: node(stopped=False)}, {})
        with self.assertRaisesRegex(ValueError, "exact registered non-Stop actions"):
            self.check(missing_action)
        crossed = {**missing_action, "reference_selection_sha256": "0" * 64}
        with self.assertRaisesRegex(ValueError, "different reference selection"):
            self.check(crossed)


if __name__ == "__main__":
    unittest.main()
