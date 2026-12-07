"""Replay lower-graph weights using independently pinned occurrence rosters."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import runpy
from types import SimpleNamespace
import unittest

import kernel_graph_rosters as adapter


HERE = Path(__file__).resolve().parent
PRICING = SimpleNamespace(**runpy.run_path(str(HERE.parent / "padded-v2-release-pricing/check.py")))


def pin(label):
    return sha256(label.encode()).hexdigest()


TAPE, ROOT, STOP, ACTION, UNKNOWN_ACTION, VIEW = map(pin, ("tape", "root", "stop", "receive", "other", "view"))
FIRST, SECOND, HEAVY, ZERO = map(pin, ("first occurrence", "second occurrence", "heavy occurrence", "zero occurrence"))
OTHER = pin("classified outcome outside graph claims")


def pair(outcome):
    return {side: [{"joint_outcome_sha256": outcome, "probability_lower": "1/2"}]
            for side in ("deployed", "modeled")}


def node(stopped, actions):
    return {"public_history_sha256": VIEW, "stopped": stopped, "deployed_stop_vote": False,
            "modeled_stop_vote": False, "actions": actions}


class KernelRosterTest(unittest.TestCase):
    def setUp(self):
        self.files = {}
        self.graph = {"format": adapter.LOWER_GRAPH, "reference_selection_sha256": pin("signed reference"),
                      "by_tape": {TAPE: {
                          "real": {"initial": pair(ROOT), "levels": [
                              {ROOT: node(False, {ACTION: pair(STOP), UNKNOWN_ACTION: None})}, {STOP: node(True, {})}]},
                          "ideal": {"initial": {"deployed": [], "modeled": []}, "levels": [{}, {}]},
                      }}}
        self.select_graph()

    def select_graph(self):
        self.graph_pin = self.put(self.graph)
        self.document = {"format": adapter.FORMAT, "kernel_graph_sha256": self.graph_pin, "rosters": []}
        for side in ("deployed", "modeled"):
            for arm, origin, action, outcome in (("real", None, None, ROOT), ("real", ROOT, ACTION, STOP),
                                                  ("ideal", None, None, None)):
                context = {"kernel_graph_sha256": self.graph_pin, "tape_sha256": TAPE, "arm": arm, "side": side,
                           "depth": 0, "from_outcome_sha256": origin, "action_sha256": action}
                occurrences = [{"occurrence_sha256": occurrence, "weight": weight}
                               for occurrence, weight in ((FIRST, 2), (SECOND, 3), (HEAVY, 5), (ZERO, 0))]
                original = self.put({"format": adapter.LAW, "context": context, "occurrences": occurrences})
                labels = [] if outcome is None else [
                    {"occurrence_sha256": FIRST, "joint_outcome_sha256": outcome},
                    {"occurrence_sha256": SECOND, "joint_outcome_sha256": outcome},
                    {"occurrence_sha256": ZERO, "joint_outcome_sha256": OTHER},
                ]
                self.document["rosters"].append(self.put({"format": adapter.LABELS, "context": context,
                                                         "original_law_sha256": original, "labels": labels}))

    def put(self, document):
        raw = PRICING.canonical(document)
        digest = PRICING.digest(raw)
        self.files[digest] = raw
        return digest

    def read(self, digest):
        raw = self.files[digest]
        if PRICING.digest(raw) != digest:
            raise ValueError("protected roster bytes differ from selected SHA-256")
        return json.loads(raw, object_pairs_hook=PRICING.unique)

    def change_first(self, apply, *, law=False):
        roster = self.read(self.document["rosters"][0])
        if law:
            original = self.read(roster["original_law_sha256"])
            apply(original)
            roster["original_law_sha256"] = self.put(original)
        else:
            apply(roster)
        self.document["rosters"][0] = self.put(roster)

    def check(self):
        return adapter.check(self.document, self.graph, self.graph_pin, PRICING, self.read)

    def test_full_rosters_keep_unlabeled_weight_and_repeat_outcome_occurrences(self):
        report, roles = self.check()
        self.assertEqual(report["status"], "conditional_on_qualified_original_rosters_and_outcome_labels")
        self.assertEqual(len(report["by_roster"]), 6)
        audited = report["by_roster"][self.document["rosters"][0]]
        self.assertEqual((audited["original_weight"], audited["classified_weight"], audited["unclassified_weight"]),
                         (10, 5, 5))
        self.assertEqual(audited["bounds_by_outcome"][ROOT],
                         {"classified_weight": 5, "audited_lower": "1/2", "claimed_lower": "1/2"})
        empty = report["by_roster"][self.document["rosters"][2]]
        self.assertEqual((empty["original_weight"], empty["unclassified_weight"], empty["bounds_by_outcome"]),
                         (10, 10, {}))
        self.assertTrue({ROOT, STOP, FIRST, SECOND, HEAVY, ZERO, OTHER, audited["original_law_sha256"],
                         *self.document["rosters"]} <= set(roles.values()))

    def test_sparse_labels_cannot_reduce_denominator(self):
        self.change_first(lambda roster: roster["labels"].pop(1))
        with self.assertRaisesRegex(ValueError, "lower mass exceeds its classified original roster weight"):
            self.check()

    def test_outcome_may_only_be_asserted_to_the_certified_fraction(self):
        self.graph["by_tape"][TAPE]["real"]["initial"]["deployed"][0]["probability_lower"] = "2/3"
        self.select_graph()
        with self.assertRaisesRegex(ValueError, "lower mass exceeds its classified original roster weight"):
            self.check()
        self.graph["by_tape"][TAPE]["real"]["initial"]["deployed"][0]["probability_lower"] = "1/4"
        self.select_graph()
        audit, _ = self.check()
        result = audit["by_roster"][self.document["rosters"][0]]["bounds_by_outcome"][ROOT]
        self.assertEqual((result["audited_lower"], result["claimed_lower"]), ("1/2", "1/4"))

    def test_empty_and_explicit_zero_columns_can_omit_rosters(self):
        self.graph["by_tape"][TAPE]["ideal"]["initial"]["deployed"] = [
            {"joint_outcome_sha256": STOP, "probability_lower": "0"},
        ]
        self.select_graph()
        optional = [self.document["rosters"][index] for index in (2, 5)]
        audit, _ = self.check()
        zero = audit["by_roster"][optional[0]]["bounds_by_outcome"][STOP]
        self.assertEqual(zero, {"classified_weight": 0, "audited_lower": "0", "claimed_lower": "0"})
        self.document["rosters"] = [roster for roster in self.document["rosters"] if roster not in optional]
        audit, _ = self.check()
        self.assertEqual(set(audit["by_roster"]), set(self.document["rosters"]))

        invalid = {**self.read(optional[0]), "labels": [{"occurrence_sha256": pin("foreign"),
                                                         "joint_outcome_sha256": STOP}]}
        self.document["rosters"].append(self.put(invalid))
        with self.assertRaisesRegex(ValueError, "outside the original"):
            self.check()

    def test_duplicate_occurrences_and_duplicate_or_foreign_labels_reject(self):
        for original, edit, error in (
                (True, lambda law: law["occurrences"].append(law["occurrences"][-1]), "duplicate original"),
                (False, lambda roster: roster["labels"].append(roster["labels"][-1]), "duplicate label"),
                (False, lambda roster: roster["labels"][0].update(occurrence_sha256=pin("foreign")),
                 "outside the original")):
            with self.subTest(error=error):
                self.select_graph()
                self.change_first(edit, law=original)
                with self.assertRaisesRegex(ValueError, error):
                    self.check()

    def test_wrong_scope_duplicate_and_missing_slots_reject(self):
        selected = deepcopy(self.document)
        self.document["kernel_graph_sha256"] = pin("different graph")
        with self.assertRaisesRegex(ValueError, "different lower kernel graph"):
            self.check()
        self.document = deepcopy(selected)
        self.document["rosters"].append(self.document["rosters"][0])
        with self.assertRaisesRegex(ValueError, "duplicate protected"):
            self.check()
        self.document = deepcopy(selected)
        self.document["rosters"].pop(0)
        with self.assertRaisesRegex(ValueError, "every side with a positive"):
            self.check()
        self.document = deepcopy(selected)
        self.change_first(lambda roster: roster["context"].update(
            from_outcome_sha256=ROOT, action_sha256=UNKNOWN_ACTION))
        with self.assertRaisesRegex(ValueError, "unselected conditional law slot"):
            self.check()
        self.document = deepcopy(selected)
        self.change_first(lambda roster: roster["context"].update(side="modeled"), law=True)
        with self.assertRaisesRegex(ValueError, "different graph slot"):
            self.check()

    def test_protected_weights_and_labels_are_read_by_exact_digest(self):
        roster_pin = self.document["rosters"][0]
        law = self.read(roster_pin)["original_law_sha256"]
        for digest in (roster_pin, law):
            with self.subTest(digest=digest):
                raw = self.files[digest]
                self.files[digest] = raw + b" "
                with self.assertRaisesRegex(ValueError, "differ from selected SHA-256"):
                    self.check()
                self.files[digest] = raw

    def test_zero_total_and_noninteger_weights_reject(self):
        self.change_first(lambda law: law.update(occurrences=[]), law=True)
        with self.assertRaisesRegex(ValueError, "positive total weight"):
            self.check()
        self.select_graph()
        self.change_first(lambda law: law["occurrences"][0].update(weight=True), law=True)
        with self.assertRaisesRegex(ValueError, "integer"):
            self.check()


if __name__ == "__main__":
    unittest.main()
