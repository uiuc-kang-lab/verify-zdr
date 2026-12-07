"""Check closed execution-kernel recurrence on original finite witnesses."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import runpy
import unittest

import kernel_graph as graph


PROOF = Path(__file__).resolve().parent.parent
PRICING = runpy.run_path(str(PROOF / "padded-v2-pricing-evidence/check.py"))["pricing_module"]()


def pin(label):
    return sha256(label.encode()).hexdigest()


TAPE = pin("original tape")


def rows(*outcomes):
    return [{"joint_outcome_sha256": key, "weight": count} for key, count in outcomes]


def pair(deployed, modeled=None):
    return {"deployed": rows(*deployed), "modeled": rows(*(deployed if modeled is None else modeled))}


def node(view, *, stopped=False, deployed_vote=True, modeled_vote=True, actions=None):
    return {"public_history_sha256": view, "stopped": stopped, "deployed_stop_vote": deployed_vote,
            "modeled_stop_vote": modeled_vote, "actions": {} if actions is None else actions}


def wrapped(arm, fuel, *, ideal=None):
    selection = {"host_law_sha256": pin("selected host law"), "shared": {"fuel": fuel},
                 "qualification_sha256": pin("separate review"),
                 "execution_law_transfer": {"graph": "preparation scope fixture"}}
    reference = {key: value for key, value in selection.items()
                 if key not in ("qualification_sha256", "execution_law_transfer")}
    document = {"format": graph.FORMAT, "reference_selection_sha256": PRICING.digest(PRICING.canonical(reference)),
                "by_tape": {TAPE: {"real": deepcopy(arm), "ideal": deepcopy(arm if ideal is None else ideal)}}}
    return document, selection


class KernelGraph(unittest.TestCase):
    def check(self, arm, fuel, allowed, *, ideal=None):
        doc, selection = wrapped(arm, fuel, ideal=ideal)
        return graph.check(doc, selection, {TAPE: None}, fuel, PRICING, allowed)

    def test_weighted_multi_level_survivor_uses_every_legal_action_and_original_mass(self):
        a, b, next_a, next_b, terminal, late = [pin(name) for name in ("A", "B", "X", "Y", "T", "Z")]
        a_view, x_view, t_view, leaf = [pin(name) for name in ("view A", "view X", "view T", "view leaf")]
        left, right, step = [pin(name) for name in ("choose left", "choose right", "second step")]
        a_actions = {left: pair([(next_a, 1), (next_b, 1)]), right: pair([(terminal, 1)])}
        late_pair = pair([(late, 1), (pin("unmatched late"), 2)], [(late, 1)])
        orbit = {
            "initial": pair([(a, 1), (a, 1), (b, 2), (pin("zero on left"), 0)], [(a, 1), (b, 3)]),
            "levels": [
                {a: node(a_view, actions=a_actions), b: node(leaf, stopped=True)},
                {next_a: node(x_view, actions={step: late_pair}), next_b: node(leaf, stopped=True),
                 terminal: node(t_view)},
                {late: node(leaf)},
            ],
        }
        allowed = {a_view: {left, right}, x_view: {step}, t_view: set()}
        report, roles = self.check(orbit, 2, allowed, ideal={"initial": None, "levels": [{}, {}, {}]})
        # A retains 2/3 under its worse action. Its initial weight is 1/4,
        # while the stopped B contributes 1/2 and the rest is unmatched.
        self.assertEqual(report[TAPE]["real"], {"mismatch_upper": "1/3", "retained_lower": "2/3",
                                               "reachable_nodes_by_level": [2, 3, 1]})
        self.assertEqual(report[TAPE]["ideal"], {"mismatch_upper": "1", "retained_lower": "0",
                                                "reachable_nodes_by_level": [0, 0, 0]})
        self.assertIn(f"execution_kernel.outcome.{pin('zero on left')}", roles)
        self.assertIn(f"execution_kernel.outcome.{pin('unmatched late')}", roles)
        self.assertIn(f"execution_kernel.public_history.{t_view}", roles)
        self.assertIn(f"execution_kernel.action.{right}", roles)

        missing = deepcopy(orbit)
        missing["levels"][1].pop(terminal)
        with self.assertRaisesRegex(ValueError, "exact reachable matched outcomes"):
            self.check(missing, 2, allowed)

    def test_stop_is_always_considered_even_with_a_fully_matching_action(self):
        key, child, view, last_view, action = [pin(name) for name in ("root", "child", "view", "last", "action")]
        orbit = {"initial": pair([(key, 1)]), "levels": [
            {key: node(view, modeled_vote=False, actions={action: pair([(child, 1)])})},
            {child: node(last_view, stopped=True)},
        ]}
        report, _ = self.check(orbit, 1, {view: frozenset([action])})
        self.assertEqual(report[TAPE]["real"]["retained_lower"], "0")
        self.assertEqual(report[TAPE]["real"]["reachable_nodes_by_level"], [1, 1])
        orbit["levels"][0][key]["modeled_stop_vote"] = True
        report, _ = self.check(orbit, 1, {view: {action}})
        self.assertEqual(report[TAPE]["real"]["mismatch_upper"], "0")
        orbit["levels"][1][child]["modeled_stop_vote"] = False
        report, _ = self.check(orbit, 1, {view: {action}})
        self.assertEqual(report[TAPE]["real"]["mismatch_upper"], "1")

    def test_null_action_localizes_the_charge_and_null_initial_charges_one(self):
        a, b, view, action = [pin(name) for name in ("a", "b", "view", "action")]
        orbit = {"initial": pair([(a, 3), (b, 3)], [(a, 1), (b, 1)]),
                 "levels": [{a: node(view, actions={action: None}), b: node(view, stopped=True)}, {}]}
        report, _ = self.check(orbit, 1, {view: {action}}, ideal={"initial": None, "levels": [{}, {}]})
        self.assertEqual(report[TAPE]["real"], {"mismatch_upper": "1/2", "retained_lower": "1/2",
                                               "reachable_nodes_by_level": [2, 0]})
        self.assertEqual(report[TAPE]["ideal"]["mismatch_upper"], "1")

    def test_exact_reachable_keys_and_positive_overlap_are_required(self):
        a, foreign, view = [pin(name) for name in ("a", "foreign outcome", "view")]
        orbit = {"initial": pair([(a, 1), (foreign, 0)], [(a, 1), (foreign, 1)]),
                 "levels": [{a: node(view, stopped=True)}]}
        report, _ = self.check(orbit, 0, {})
        self.assertEqual(report[TAPE]["real"]["mismatch_upper"], "1/2")
        orbit["levels"][0][foreign] = node(view, stopped=True)
        with self.assertRaisesRegex(ValueError, "exact reachable matched outcomes"):
            self.check(orbit, 0, {})
        orbit["levels"][0] = {}
        with self.assertRaisesRegex(ValueError, "exact reachable matched outcomes"):
            self.check(orbit, 0, {})
        with self.assertRaisesRegex(ValueError, "exact reachable matched outcomes"):
            self.check({"initial": None, "levels": [{a: node(view)}]}, 0, {})

    def test_live_registry_and_exact_action_coverage_fail_closed(self):
        key, view, action, foreign = [pin(name) for name in ("key", "view", "action", "foreign")]
        orbit = {"initial": pair([(key, 1)]), "levels": [{key: node(view)}, {}]}
        with self.assertRaisesRegex(ValueError, "lacks a signed public action registry"):
            self.check(orbit, 1, {})
        report, _ = self.check(orbit, 1, {view: frozenset()})
        self.assertEqual(report[TAPE]["real"]["mismatch_upper"], "0")
        with self.assertRaisesRegex(ValueError, "exact registered non-Stop actions"):
            self.check(orbit, 1, {view: {action}})
        orbit["levels"][0][key]["actions"] = {action: None, foreign: None}
        with self.assertRaisesRegex(ValueError, "exact registered non-Stop actions"):
            self.check(orbit, 1, {view: {action}})

    def test_stopped_and_fuel_exhausted_nodes_require_empty_actions_and_boolean_ballots(self):
        key, view, action = [pin(name) for name in ("key", "view", "action")]
        initial = pair([(key, 1)])
        terminal = {"initial": initial, "levels": [{key: node(view, actions={action: None})}]}
        with self.assertRaisesRegex(ValueError, "fuel-exhausted"):
            self.check(terminal, 0, {view: {action}})
        stopped = {"initial": initial, "levels": [{key: node(view, stopped=True, actions={action: None})}, {}]}
        with self.assertRaisesRegex(ValueError, "stopped"):
            self.check(stopped, 1, {view: {action}})
        bad = {"initial": initial, "levels": [{key: node(view, deployed_vote=1)}]}
        with self.assertRaisesRegex(ValueError, "must be Boolean"):
            self.check(bad, 0, {})

    def test_selected_reference_tape_and_horizon_are_bound(self):
        arm = {"initial": None, "levels": [{}, {}]}
        doc, selection = wrapped(arm, 1)
        args = ({TAPE: None}, 1, PRICING, {})
        graph.check(doc, selection, *args)
        with self.assertRaisesRegex(ValueError, "different reference selection"):
            graph.check(doc, {**selection, "host_law_sha256": pin("crossed selected law")}, *args)
        with self.assertRaisesRegex(ValueError, "exact original positive tape support"):
            graph.check(doc, selection, {TAPE: None, pin("new tape"): None}, 1, PRICING, {})
        with self.assertRaisesRegex(ValueError, "fuel plus one"):
            graph.check(doc, selection, {TAPE: None}, 0, PRICING, {})
        malformed = deepcopy(doc)
        malformed["by_tape"][TAPE].pop("ideal")
        with self.assertRaisesRegex(ValueError, "execution kernel graph arms"):
            graph.check(malformed, selection, *args)


if __name__ == "__main__":
    unittest.main()
