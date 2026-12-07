"""Verify exact original marginal scaling and indexed timing credit."""

from copy import deepcopy
from pathlib import Path
import runpy
import unittest

from branch_timing_occurrences import qualified_joint, replay
from timing_audit import certified_indices, uncertified


HERE = Path(__file__).resolve().parent
BRANCH = runpy.run_path(str(HERE / "branch_audit.py"))
PRICING = runpy.run_path(str(HERE.parent / "padded-v2-release-pricing/check.py"))


def pin(label):
    return PRICING["digest"](label.encode())


def outcome(successor, reply, weight):
    return {"successor_sha256": successor, "reply_sha256": reply, "weight": weight}


def edge(i, j, weight, continuation):
    return {"left": i, "right": j, "weight": weight, "continuation": continuation}


class OccurrenceTiming(unittest.TestCase):
    def setUp(self):
        self.reply = pin("matched complete timed reply")
        l, r = pin("left successor"), pin("right successor")
        self.data = {
            "left": [outcome(l, self.reply, 1), outcome(l, self.reply, 2), outcome(l, None, 1)],
            "right": [outcome(r, self.reply, 2), outcome(r, self.reply, 4), outcome(r, None, 2)],
            "joint": [edge(0, 0, 3, 1), edge(1, 1, 6, 1), edge(2, 2, 3, None)],
        }
        self.mask = {"left": {0}, "right": {0}}
        self.pricing = type("Pricing", (), {name: staticmethod(PRICING[name])
                         for name in ("fields", "natural", "hash_pin", "digest", "canonical")})
        self.width = 24

    def qualify(self, matrix=None, mask=None):
        return qualified_joint(self.data if matrix is None else matrix, self.mask if mask is None else mask,
                               self.width, self.pricing, BRANCH["positive_scale"])

    def test_only_continuation_metadata_changes(self):
        exact = deepcopy(self.data)
        actual = self.qualify()
        self.assertEqual(actual, [edge(0, 0, 3, 1), edge(1, 1, 6, None), edge(2, 2, 3, None)])
        self.assertEqual(self.data, exact)

    def test_exact_normalized_marginals_reject_moves_between_equal_occurrences(self):
        for side in ("left", "right"):
            crossed = deepcopy(self.data)
            crossed["joint"][1][side] = 0
            with self.subTest(side=side), self.assertRaisesRegex(ValueError, f"original {side} occurrence marginal"):
                self.qualify(crossed)
        crossed = deepcopy(self.data)
        crossed["left"].append(outcome(self.data["left"][0]["successor_sha256"], self.reply, 0))
        with self.assertRaisesRegex(ValueError, "original left occurrence marginal"):
            crossed["joint"][1]["left"] = 3
            self.qualify(crossed)

    def test_zero_mass_occurrences_not_removed_or_used_for_credit(self):
        copied = deepcopy(self.data)
        copied["right"].append(outcome(copied["right"][0]["successor_sha256"], self.reply, 0))
        copied["joint"].append(edge(0, 3, 0, 1))
        self.assertEqual(self.qualify(copied)[-1], edge(0, 3, 0, None))

    def test_legacy_blocks_reply_while_indexed_replay_keeps_qualified_mass(self):
        tape, history, view, action, projection = map(pin, ("tape", "history", "view", "action", "public reply"))
        left, right = self.data["left"][0]["successor_sha256"], self.data["right"][0]["successor_sha256"]
        document = {
            "format": BRANCH["FORMAT"], "orientation": "real", "host_tape_sha256": tape,
            "width": self.width, "depth": 1, "history_sha256": history,
            "roots": [{"attachment_sha256": pin("root"), "node": 0, "weight": 3}],
            "nodes": [
                {"depth": 1, "left_state_sha256": pin("left root"), "right_state_sha256": pin("right root"),
                 "history_sha256": history, "public_history_sha256": view, "actions": {action: self.data}},
                {"depth": 0, "left_state_sha256": left, "right_state_sha256": right, "actions": {},
                 "history_sha256": BRANCH["history_after"](self.pricing, history, action, self.reply),
                 "public_history_sha256": BRANCH["public_history_after"](self.pricing, view, action, projection)},
            ],
        }
        policy = {"initial_public_history_sha256": view, "public_replies": {self.reply: projection},
                  "choices": {tape: {view: action}}}
        scope = dict(orientation="real", tape_pin=tape, pricing=self.pricing, optional_ticket=True,
                     arm={"width": self.width, "depth": 1, "roots": [{"weight": 3, "reserve": 0}]},
                     attached_roots=None, host_policy=policy, all_actions={view: {action}})
        snapshot = deepcopy(document)
        certain = {"clock_sha256": pin("clock"), "observation_sha256": pin("returned record"),
                   "sample_ns": 10, "earliest_ns": 5, "latest_ns": 10, "returned_ns": 9,
                   "pending_reply_sha256": None, "done_reply_sha256": self.reply}
        assignment = {"left": [certain, None, None], "right": [certain, {**certain, "latest_ns": 11}, None]}
        legacy, _ = BRANCH["replay"](document, timing=lambda i, a, table, roles: uncertified(
            self.pricing, assignment, table, roles, None), **scope)
        indexed, _ = replay(document, legacy=BRANCH, timing=lambda i, a, table, roles: certified_indices(
            self.pricing, assignment, table, roles, None), **scope)
        self.assertEqual(legacy["computed_retained_weight"], 0)
        self.assertNotIn("timing_credit_scope", legacy)
        self.assertEqual(indexed["computed_retained_weight"], 18)
        self.assertEqual(indexed["timing_credit_scope"], "original_occurrences")
        self.assertEqual(indexed["exterior_action_scope"], "all_allowed_public_actions")
        self.assertEqual(document, snapshot)


if __name__ == "__main__":
    unittest.main()
