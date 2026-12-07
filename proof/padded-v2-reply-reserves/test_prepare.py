"""Compare prepared all-policy reserves with original compact branch replay."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import runpy
import unittest

from prepare_branch import prepare

PROOF = Path(__file__).resolve().parent.parent
BRANCH = runpy.run_path(str(PROOF / "padded-v2-serial-release-bound/branch_audit.py"))
PRICING = runpy.run_path(str(PROOF / "padded-v2-pricing-evidence/check.py"))["pricing_module"]()


def pin(label):
    return sha256(label.encode()).hexdigest()


class PreparedReserves(unittest.TestCase):
    def setUp(self):
        self.tape = pin("original host tape")
        self.nodes, self.plans = [], []
        self.allowed, self.public = {}, {}
        initial_history, initial_view = pin("original full history"), pin("original public view")
        self.root = self.node("root", 2, initial_history, initial_view)
        self.fast, fast_children = self.action(self.root, "fast selection", [2, 1])
        self.slow, slow_children = self.action(self.root, "slow selection", [3])
        self.high, self.low = fast_children
        self.middle, = slow_children
        self.high_step, _ = self.action(self.high, "high continuation", [3])
        self.low_step, _ = self.action(self.low, "low continuation", [1])
        self.middle_step, _ = self.action(self.middle, "middle continuation", [2])
        self.branch = {
            "format": BRANCH["FORMAT"], "orientation": "real", "host_tape_sha256": self.tape,
            "history_sha256": initial_history, "width": 4, "depth": 2,
            "roots": [{"attachment_sha256": pin("original root"), "node": self.root, "weight": 2}],
            "nodes": self.nodes,
        }
        self.policy = {"initial_public_history_sha256": initial_view, "public_replies": self.public,
                       "choices": {self.tape: {initial_view: self.fast}}}

    def node(self, label, depth, history, view):
        index = len(self.nodes)
        self.nodes.append({
            "depth": depth, "left_state_sha256": pin("left " + label), "right_state_sha256": pin("right " + label),
            "history_sha256": history, "public_history_sha256": view, "actions": {},
        })
        self.plans.append({})
        return index

    def action(self, parent, label, reply_weights):
        node = self.nodes[parent]
        action = pin("action " + label)
        children, left, right = [], [], []
        for index, weight in enumerate(reply_weights):
            reply_name = f"{label} reply {index}"
            complete, visible = pin("complete " + reply_name), pin("visible " + reply_name)
            self.public[complete] = visible
            history = BRANCH["history_after"](PRICING, node["history_sha256"], action, complete)
            view = BRANCH["public_history_after"](PRICING, node["public_history_sha256"], action, visible)
            child = self.node(reply_name, node["depth"] - 1, history, view)
            children.append(child)
            left.append({"successor_sha256": self.nodes[child]["left_state_sha256"], "reply_sha256": complete,
                         "weight": weight})
            right.append({"successor_sha256": self.nodes[child]["right_state_sha256"], "reply_sha256": complete,
                          "weight": weight})
        absent = 4 - sum(reply_weights)
        left.append({"successor_sha256": pin("left absent " + label), "reply_sha256": None, "weight": absent})
        right.append({"successor_sha256": pin("right absent " + label), "reply_sha256": None, "weight": absent})
        # Supply just the original ordered marginals and a replaceable joint table.
        node["actions"][action] = {"left": left, "right": right, "joint": []}
        self.allowed.setdefault(node["public_history_sha256"], []).append(action)
        self.plans[parent][action] = {"eligible_children": children, "blocked_replies": []}
        return action, children

    def replay(self, prepared, reserve):
        arm = {"width": self.branch["width"], "depth": self.branch["depth"],
               "roots": [{"weight": self.branch["roots"][0]["weight"], "reserve": reserve}]}

        def blocked(index, action, _tables, _roles):
            return set(self.plans[index][action]["blocked_replies"])

        replayed, _ = BRANCH["replay"](
            prepared, orientation="real", tape_pin=self.tape, arm=arm,
            attached_roots=[self.branch["roots"][0]["attachment_sha256"]], pricing=PRICING,
            optional_ticket=True, host_policy=self.policy,
            all_actions={view: set(actions) for view, actions in self.allowed.items()}, timing=blocked,
        )
        return replayed

    def prepare_and_replay(self):
        inputs = self.branch, self.plans, self.allowed, self.public
        before = deepcopy(inputs)
        report = prepare(*inputs)
        self.assertEqual(inputs, before)
        prepared = report["branch"]
        replayed = self.replay(prepared, report["root_reserves"][0])
        self.assertEqual(report["computed_retained_weight"], replayed["computed_retained_weight"])
        self.assertEqual(prepared["roots"], self.branch["roots"])
        for old, new in zip(self.nodes, prepared["nodes"], strict=True):
            for action, data in old["actions"].items():
                self.assertEqual(new["actions"][action]["left"], data["left"])
                self.assertEqual(new["actions"][action]["right"], data["right"])
        return report, replayed

    def test_minimum_across_actions_with_heterogeneous_child_reserves(self):
        report, _ = self.prepare_and_replay()
        self.assertEqual(report["node_reserves"], [6, 3, 1, 2, 1, 1, 1])
        self.assertEqual(report["action_bounds"][self.root], {self.fast: 7, self.slow: 6})
        self.assertEqual(report["root_reserves"], [6])
        self.assertEqual(report["computed_retained_weight"], 12)

    def test_blocked_reply_keeps_the_original_marginals_and_changes_the_minimum(self):
        blocked = self.nodes[self.root]["actions"][self.fast]["left"][0]["reply_sha256"]
        self.plans[self.root][self.fast]["blocked_replies"] = [blocked]
        report, _ = self.prepare_and_replay()
        self.assertEqual(report["action_bounds"][self.root], {self.fast: 1, self.slow: 6})
        self.assertEqual(report["root_reserves"], [1])
        self.assertEqual(report["computed_retained_weight"], 2)

    def test_requires_the_exact_signed_action_set_and_plan(self):
        view = self.nodes[self.root]["public_history_sha256"]
        with self.subTest(case="missing original allowed action"):
            self.allowed[view].append(pin("allowed action absent from original table"))
            with self.assertRaises(ValueError):
                prepare(self.branch, self.plans, self.allowed, self.public)
            self.allowed[view].pop()
        with self.subTest(case="omitted covered original action"):
            actions = self.nodes[self.root]["actions"]
            missing = actions.pop(self.slow)
            with self.assertRaises(ValueError):
                prepare(self.branch, self.plans, self.allowed, self.public)
            actions[self.slow] = missing
        with self.subTest(case="missing preparation for allowed action"):
            self.plans[self.root].pop(self.slow)
            with self.assertRaises(ValueError):
                prepare(self.branch, self.plans, self.allowed, self.public)

    def test_competing_original_coupling_cannot_claim_the_prepared_reserve(self):
        report, _ = self.prepare_and_replay()
        competing = deepcopy(report["branch"])
        slow = competing["nodes"][self.root]["actions"][self.slow]
        # Both source marginals are still (3, 1). The supported reply appears
        # twice instead of three times and its child reserve is two.
        slow["joint"] = [
            {"left": 0, "right": 0, "weight": 2, "continuation": self.middle},
            {"left": 0, "right": 1, "weight": 1, "continuation": None},
            {"left": 1, "right": 0, "weight": 1, "continuation": None},
        ]
        with self.assertRaisesRegex(ValueError, "reserve exceeds audited conditional continuation credit"):
            self.replay(competing, report["root_reserves"][0])
        self.assertEqual(self.replay(competing, 4)["computed_retained_weight"], 8)

    def test_rejects_a_child_from_another_action_and_a_crossed_public_view(self):
        original = self.plans[self.root][self.fast]["eligible_children"]
        self.plans[self.root][self.fast]["eligible_children"] = [self.middle]
        with self.assertRaises(ValueError):
            prepare(self.branch, self.plans, self.allowed, self.public)
        self.plans[self.root][self.fast]["eligible_children"] = original
        self.nodes[self.high]["public_history_sha256"] = self.nodes[self.low]["public_history_sha256"]
        with self.assertRaises(ValueError):
            prepare(self.branch, self.plans, self.allowed, self.public)

    def test_missing_authority_earns_zero_even_with_original_tables(self):
        self.allowed.pop(self.nodes[self.root]["public_history_sha256"])
        self.plans[self.root] = {}
        report, replayed = self.prepare_and_replay()
        self.assertEqual(report["action_bounds"][self.root], {})
        self.assertEqual(report["root_reserves"], [0])
        self.assertEqual(report["computed_retained_weight"], 0)
        self.assertEqual(replayed["nodes_without_complete_action_scope"], 1)

    def test_explicit_empty_authorized_action_set_earns_zero(self):
        view = self.nodes[self.root]["public_history_sha256"]
        self.allowed[view] = []
        self.nodes[self.root]["actions"] = {}
        self.plans[self.root] = {}
        self.policy["choices"][self.tape] = {view: None}
        report, replayed = self.prepare_and_replay()
        self.assertEqual(report["action_bounds"][self.root], {})
        self.assertEqual(report["root_reserves"], [0])
        self.assertEqual(report["computed_retained_weight"], 0)
        self.assertEqual(replayed["nodes_without_complete_action_scope"], 0)


if __name__ == "__main__":
    unittest.main()
