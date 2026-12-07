"""Check exact original endpoint vote intervals and sparse proof binding."""

from copy import deepcopy
from fractions import Fraction
from itertools import product
import json
import runpy
import unittest

import check
import middle_votes as middle


CONTINUATION = runpy.run_path(str(check.PROOF / "padded-v2-response-continuation-pricing/price.py"))


class MiddleVotes(unittest.TestCase):
    def put(self, raw):
        pin = check.PRICING.digest(raw)
        self.blobs[pin] = raw
        return pin

    def put_json(self, document):
        return self.put(check.PRICING.canonical(document))

    def setUp(self):
        self.blobs = {}
        self.context = {
            name: self.put(f"independently selected {name}".encode()) for name in middle.CONTEXT
            if name not in ("limit", "original_law_sha256")
        }
        self.context["limit"] = 29
        # An occurrence identity can appear in both independent laws.
        self.ids = [self.put(f"original occurrence {i}".encode()) for i in range(5)]
        self.ideal = {
            "format": middle.IDEAL_ROSTER,
            "context": {name: self.context[name] for name in middle.IDEAL_SCOPE},
            "rows": self.rows((0, 1, 2, 3), (2, 3, 5, 0)),
        }
        self.alternate = {
            "format": CONTINUATION["ORIGINAL"],
            "installation_sha256": self.context["installation_sha256"],
            "limit": self.context["limit"],
            "environments": [{"environment_sha256": self.context["environment_sha256"],
                              "rows": self.rows((0, 2, 4), (2, 7, 11))}],
        }
        self.context["original_law_sha256"] = self.put_json(self.alternate)
        self.ideal_pin = self.put_json(self.ideal)
        self.evidence = self.put(b"reviewed terminal scoring derivation")
        self.audit = {
            "format": middle.AUDIT,
            "context": self.context.copy(),
            "reviewed_ideal_roster_sha256": self.ideal_pin,
            "ballots": {"reviewed_ideal": self.scored("reviewed_ideal", ((0, True), (1, False), (3, True))),
                        "alternate": self.scored("alternate", ((0, True), (2, False)))},
        }

    def rows(self, indices, weights):
        return [{"occurrence_sha256": self.ids[i], "weight": weight}
                for i, weight in zip(indices, weights, strict=True)]

    def proof(self, arm, occurrence, ballot):
        return {
            "format": middle.SCORED_PROOF,
            "context": {**self.context, "reviewed_ideal_roster_sha256": self.ideal_pin},
            "arm": arm,
            "occurrence_sha256": self.ids[occurrence],
            "ballot": ballot,
            "evidence_sha256": self.evidence,
        }

    def scored(self, arm, ballots):
        return [{"occurrence_sha256": self.ids[i], "scored_proof_sha256": self.put_json(self.proof(arm, i, vote))}
                for i, vote in ballots]

    def replay(self):
        return middle.audit(self.put_json(self.audit), self.context, check.PRICING, self.blobs.__getitem__,
                            lambda raw: json.loads(raw, object_pairs_hook=check.PRICING.unique), CONTINUATION)

    def test_sparse_marginals_keep_independent_original_denominators(self):
        report = self.replay()
        self.assertEqual(report["by_arm"], {
            "reviewed_ideal": {"original_weight": 10, "qualified_true_weight": 2, "qualified_false_weight": 3,
                               "unknown_weight": 5, "lower": "1/5", "upper": "7/10"},
            "alternate": {"original_weight": 20, "qualified_true_weight": 2, "qualified_false_weight": 7,
                          "unknown_weight": 11, "lower": "1/10", "upper": "13/20"},
        })
        self.assertEqual(report["reviewed_ideal_minus_alternate"], {"lower": "-9/20", "upper": "3/5"})
        self.assertEqual(report["alternate_minus_reviewed_ideal"], {"lower": "-3/5", "upper": "9/20"})
        self.assertEqual(report["symmetric_gap_upper"], "3/5")
        self.assertNotIn(self.ids[0], json.dumps(report))

    def test_interval_exactly_matches_all_boolean_completions(self):
        missing = None
        left_weights, right_weights = (2, 3, 5), (2, 7, 11)
        for expected in product((missing, False, True), repeat=6):
            left, right = expected[:3], expected[3:]
            for arm, indices, ballots in (("reviewed_ideal", (0, 1, 2), left), ("alternate", (0, 2, 4), right)):
                self.audit["ballots"][arm] = self.scored(arm, ((i, val) for i, val in zip(indices, ballots)
                                                               if val is not missing))
            report = self.replay()
            possible = []
            for completion in product(*(tuple((False, True) if val is missing else (val,)) for val in expected)):
                a = Fraction(sum(w for w, val in zip(left_weights, completion[:3]) if val), 10)
                b = Fraction(sum(w for w, val in zip(right_weights, completion[3:]) if val), 20)
                possible.append(a - b)
            self.assertEqual(report["reviewed_ideal_minus_alternate"],
                             {"lower": str(min(possible)), "upper": str(max(possible))})
            self.assertEqual(report["symmetric_gap_upper"], str(max(map(abs, possible))))

    def test_reject_crossed_proofs_even_when_both_laws_use_same_id(self):
        row = self.audit["ballots"]["reviewed_ideal"][0]
        independently_scored = self.proof("reviewed_ideal", 0, True)
        for replacement, error in (
            (self.proof("alternate", 0, True), "changes the original arm or occurrence"),
            (self.proof("reviewed_ideal", 1, True), "changes the original arm or occurrence"),
            ({**independently_scored, "ballot": 1}, "ballot must be Boolean"),
            ({**independently_scored, "context": {**independently_scored["context"], "limit": 30}},
             "changes the selected original context"),
            ({**independently_scored, "context": {**independently_scored["context"],
                                                 "reviewed_ideal_roster_sha256": self.context["original_law_sha256"]}},
             "changes the selected original context"),
        ):
            row["scored_proof_sha256"] = self.put_json(replacement)
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                self.replay()

    def test_reject_unknown_duplicate_and_missing_original_occurrence_keys(self):
        rows = self.audit["ballots"]["alternate"]
        for alternative, error in (
            ([*rows, rows[0]], "duplicate identity"),
            (self.scored("alternate", ((1, False),)), "outside the original alternate roster"),
            ([{"scored_proof_sha256": rows[0]["scored_proof_sha256"]}], "missing identity"),
            ([{"occurrence_sha256": self.ids[0]}], "wrong fields"),
        ):
            self.audit["ballots"]["alternate"] = alternative
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                self.replay()

    def test_scope_of_reviewed_ideal_roster_and_its_original_weights(self):
        for field in middle.IDEAL_SCOPE:
            roster = deepcopy(self.ideal)
            roster["context"][field] = self.context["installation_sha256"]
            self.audit["reviewed_ideal_roster_sha256"] = self.put_json(roster)
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "roster changes the selected original context"):
                self.replay()
        for rows, error in (
            ([self.ideal["rows"][0]] * 2, "duplicate identity"),
            (self.rows((0,), (0,)), "positive total weight"),
            (self.rows((0,), (True,)), "original occurrence weight"),
            (self.rows((0,), (-1,)), "original occurrence weight"),
        ):
            self.audit["reviewed_ideal_roster_sha256"] = self.put_json({**self.ideal, "rows": rows})
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                self.replay()

    def test_alternate_roster_must_be_exact_continuation_law_scope(self):
        another = self.put(b"unrelated original scope")
        for updates, error in (
            ({"installation_sha256": another}, "exact installed scope"),
            ({"limit": 30}, "exact installed scope"),
            ({"environments": [{**self.alternate["environments"][0], "environment_sha256": another}]},
             "single selected original environment"),
            ({"environments": [*self.alternate["environments"],
                              {**self.alternate["environments"][0], "environment_sha256": another}]},
             "single selected original environment"),
        ):
            with self.subTest(error=error):
                self.context["original_law_sha256"] = self.put_json({**self.alternate, **updates})
                self.audit["context"] = self.context.copy()
                with self.assertRaisesRegex(ValueError, error):
                    self.replay()

    def test_audit_and_scoring_source_bytes_are_authenticated(self):
        self.audit["context"]["host_tape_sha256"] = self.context["installation_sha256"]
        with self.assertRaisesRegex(ValueError, "middle vote audit changes the selected original context"):
            self.replay()
        self.audit["context"] = self.context.copy()
        self.blobs[self.evidence] = b"tampered scoring source"
        with self.assertRaisesRegex(ValueError, "selected SHA-256"):
            self.replay()
        del self.blobs[self.evidence]
        with self.assertRaises(KeyError):
            self.replay()


if __name__ == "__main__":
    unittest.main()
