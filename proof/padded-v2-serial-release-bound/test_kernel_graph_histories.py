"""Check signed terminal ballots and every retained graph history edge."""
from copy import deepcopy
from pathlib import Path
import runpy
import unittest

import kernel_graph_histories as evidence

HERE = Path(__file__).resolve().parent
PRICING = runpy.run_path(str(HERE.parent / "padded-v2-pricing-evidence/check.py"))["pricing_module"]()
BRANCH = runpy.run_path(str(HERE / "branch_audit.py"))


def pin(name):
    return PRICING.digest(name.encode())


class GraphHistories(unittest.TestCase):
    def setUp(self):
        self.tape, self.action, self.test, self.graph_pin = map(pin, ("tape", "action", "test", "graph"))
        self.root, self.child, self.dropped = map(pin, ("root", "child", "unshared"))
        self.initial, self.visible = pin("initial view"), pin("public reply")
        self.replies = {side: pin(side + " complete reply") for side in ("deployed", "modeled")}
        self.policy = {"initial_public_history_sha256": self.initial, "terminal_test_sha256": self.test,
                       "public_replies": {reply: self.visible for reply in self.replies.values()}}
        start = {f"{side}_history_sha256": pin(side + " initial") for side in self.replies}
        end = {f"{side}_history_sha256": BRANCH["history_after"](
            PRICING, start[f"{side}_history_sha256"], self.action, reply) for side, reply in self.replies.items()}
        self.votes = {self.tape: {**{v: False for v in start.values()}, **{v: True for v in end.values()}}}
        start["arrival"] = {"kind": "initial"}
        end["arrival"] = {"kind": "returned", **{f"{s}_reply_sha256": v for s, v in self.replies.items()}}
        self.records = [{self.root: start}, {self.child: end}]
        self.witness = {"format": evidence.FORMAT, "kernel_graph_sha256": self.graph_pin,
                        "terminal_test_sha256": self.test, "by_tape": {self.tape: {"real": self.records}}}
        common = {"joint_outcome_sha256": self.child, "weight": 3}
        one_sided = {"joint_outcome_sha256": self.dropped, "weight": 1}
        pair = {"deployed": [common, one_sided], "modeled": [common]}
        visible = BRANCH["public_history_after"](PRICING, self.initial, self.action, self.visible)
        self.levels = [{self.root: {"deployed_stop_vote": False, "modeled_stop_vote": False, "stopped": False,
                                    "actions": {self.action: pair}, "public_history_sha256": self.initial}},
                       {self.child: {"deployed_stop_vote": True, "modeled_stop_vote": True, "stopped": False,
                                     "actions": {}, "public_history_sha256": visible}}]
        self.graph = {"by_tape": {self.tape: {"real": {"levels": self.levels}}}}

    def check(self):
        return evidence.check(self.witness, self.graph, self.graph_pin, self.policy, self.votes, PRICING, BRANCH)

    def test_both_full_replies_project_to_the_same_view(self):
        roles = self.check()
        self.assertTrue(set(self.replies.values()) <= set(roles.values()))
        self.assertNotIn(self.dropped, roles.values())
        self.policy["public_replies"][self.replies["deployed"]] = pin("different public reply")
        with self.assertRaisesRegex(ValueError, "crosses"):
            self.check()

    def test_another_valid_terminal_history_cannot_be_substituted(self):
        self.records[1][self.child]["modeled_history_sha256"] = self.records[1][self.child]["deployed_history_sha256"]
        with self.assertRaisesRegex(ValueError, "crosses"):
            self.check()

    def test_every_arrival_must_work_even_through_a_second_action(self):
        h = self.levels[0][self.root]["actions"]
        h[pin("different action")] = deepcopy(h[self.action])
        with self.assertRaisesRegex(ValueError, "crosses"):
            self.check()

    def test_silent_stop_preserves_both_histories_and_view(self):
        child = self.levels[1][self.child]
        child.update(stopped=True, deployed_stop_vote=False, modeled_stop_vote=False, public_history_sha256=self.initial)
        self.records[1][self.child] = {**self.records[0][self.root], "arrival": {"kind": "silent_stop"}}
        self.check()
        child["stopped"] = False
        with self.assertRaisesRegex(ValueError, "end both"):
            self.check()

    def test_unknown_vote_zero_depth_root_and_scope(self):
        self.levels.pop()
        self.records.pop()
        self.check()
        del self.votes[self.tape][self.records[0][self.root]["deployed_history_sha256"]]
        with self.assertRaisesRegex(ValueError, "terminal test"):
            self.check()
        self.witness["kernel_graph_sha256"] = pin("another graph")
        with self.assertRaisesRegex(ValueError, "different graph"):
            self.check()
