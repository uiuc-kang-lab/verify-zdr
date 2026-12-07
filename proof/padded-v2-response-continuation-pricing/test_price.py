from copy import deepcopy
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import price


def pin(raw):
    return sha256(raw).hexdigest()


def document_pin(document):
    raw = json.dumps(document, sort_keys=True).encode()
    return raw, pin(raw)


INSTALL = pin(b"installed program, routing and seed law")
EVIDENCE = {
    pin(raw): raw for raw in (b"qualified whole run", b"qualified first response", b"qualified clean remainder")
}
ENV = tuple(pin(f"environment {index}".encode()) for index in range(2))
UNIT = tuple(pin(f"original occurrence {index}".encode()) for index in range(8))


def environment(index, rows):
    return {"environment_sha256": ENV[index], "rows": rows}


def original_occurrence(index, weight):
    return {"occurrence_sha256": UNIT[index], "weight": weight}


def clean(index):
    return {"occurrence_sha256": UNIT[index], "kind": "clean", "whole_run_sha256": pin(b"qualified whole run")}


def response(index, rank, prepared, suffix=False):
    result = {
        "occurrence_sha256": UNIT[index],
        "kind": "response",
        "first_response_sha256": pin(b"qualified first response"),
        "rank": rank,
        "prepared": prepared,
    }
    if suffix:
        result["clean_remainder_sha256"] = pin(b"qualified clean remainder")
    return result


def inputs(weights, qualifications, limit, *, second=False):
    original = {
        "format": price.ORIGINAL,
        "installation_sha256": INSTALL,
        "limit": limit,
        "environments": [environment(0, [original_occurrence(i, w) for i, w in enumerate(weights)])],
    }
    if second:
        original["environments"].append(environment(1, [original_occurrence(0, 100)]))
    qualification = {
        "format": price.QUALIFICATION,
        "installation_sha256": INSTALL,
        "limit": limit,
        "original_law_sha256": document_pin(original)[1],
        "environments": [environment(0, qualifications)],
    }
    return original, qualification


def replay(original, qualification, limit, *, read_evidence=EVIDENCE.__getitem__, **selection):
    original_raw, original_sha256 = document_pin(original)
    qualification_raw, qualification_sha256 = document_pin(qualification)
    options = dict(original_sha256=original_sha256, qualification_sha256=qualification_sha256,
                   installation_sha256=INSTALL, limit=limit, read_evidence=read_evidence)
    options.update(selection)
    return price.price_fixed(original_raw, qualification_raw, **options)


class ContinuationPricing(unittest.TestCase):
    def test_original_weights_survive_partial_suffixes_and_sparse_environment(self):
        rows = [
            clean(0), response(1, 3, False), response(2, 7, True),
            response(3, 3, True, True), response(4, 3, True), response(6, 7, False, True),
        ]
        original, qualification = inputs([2, 3, 5, 7, 11, 13, 0], rows, 7, second=True)
        result = replay(original, qualification, 7)
        self.assertEqual(result["environments"][0], {
            "original_weight": 41,
            "clean_weight": 2,
            "false_positive_weight": 3,
            "false_negative_weight": 5,
            "unknown_weight": 13,
            "matched_response_weight": 18,
            "certified_clean_remainder_weight": 7,
            "unresolved_remainder_weight": 11,
            "first_discrepancy_weight_lower": 8,
            "first_discrepancy_weight_upper": 32,
            "stopped_vote_gap_upper": "32/41",
        })
        self.assertEqual(result["environments"][1]["unknown_weight"], 100)
        self.assertEqual(result["maximum_stopped_vote_gap_upper"], "1")
        self.assertNotIn(UNIT[0], json.dumps(result))

    def test_installed_threshold_includes_all_only_under_null(self):
        top = price.RANK_COUNT - 1
        run_all = replay(*inputs([10], [response(0, top, True, True)], None), None)
        fixed = replay(*inputs([10], [response(0, top, True)], top), top)
        self.assertEqual(run_all["maximum_stopped_vote_gap_upper"], "0")
        self.assertEqual(fixed["maximum_stopped_vote_gap_upper"], "1")
        self.assertEqual(fixed["environments"][0]["false_negative_weight"], 10)

    def test_local_no_prediction_cannot_become_clean(self):
        no_prediction = {"occurrence_sha256": UNIT[0], "kind": "no_prediction"}
        incomplete_clean = {"occurrence_sha256": UNIT[0], "kind": "clean"}
        for label in (no_prediction, incomplete_clean):
            with self.assertRaisesRegex(ValueError, "qualified clean|wrong fields"):
                replay(*inputs([1], [label], 0), 0)
        self.assertEqual(replay(*inputs([1], [], 0), 0)["maximum_stopped_vote_gap_upper"], "1")

    def test_clean_suffix_is_invalid_on_mismatch(self):
        with self.assertRaisesRegex(ValueError, "matching installed prediction"):
            replay(*inputs([1], [response(0, 5, True, True)], 5), 5)

    def test_evidence_and_original_roster_are_independently_digest_bound(self):
        original, qualification = inputs([1, 5], [clean(0)], 0)
        altered = deepcopy(original)
        altered["environments"][0]["rows"].pop()
        with self.assertRaisesRegex(ValueError, "selected SHA-256 for original law"):
            replay(altered, qualification, 0, original_sha256=document_pin(original)[1])
        with self.assertRaisesRegex(ValueError, "does not select this original"):
            replay(altered, qualification, 0)
        with self.assertRaisesRegex(ValueError, "selected SHA-256 for qualification"):
            replay(original, qualification, 0, qualification_sha256="f" * 64)
        with self.assertRaisesRegex(ValueError, "selected SHA-256 for execution evidence"):
            replay(original, qualification, 0, read_evidence=lambda _: b"other bytes")
        with self.assertRaisesRegex(ValueError, "exact installed scope"):
            replay(original, qualification, 1)
        qualification["installation_sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "exact installed scope"):
            replay(original, qualification, 0)

    def test_bad_identity_and_denominator_inputs(self):
        cases = [
            (*inputs([0], [clean(0)], 0), "positive total"),
            (*inputs([True], [clean(0)], 0), "nonnegative integer"),
            (*inputs([1], [clean(0), clean(0)], 0), "duplicate identity"),
            (*inputs([1], [clean(1)], 0), "outside its original environment"),
            (*inputs([1], [response(0, True, True)], 0), "original u64"),
            (*inputs([1], [response(0, 0, 1)], 0), "Boolean preparation"),
        ]
        for original, qualification, pattern in cases:
            with self.subTest(pattern=pattern), self.assertRaisesRegex(ValueError, pattern):
                replay(original, qualification, 0)

    def test_small_original_population_matches_first_event_oracle(self):
        # A row may be clean, a false choice, clean after a match, or unresolved.
        labels = (
            (clean, (0,)),
            (lambda i: response(i, 0, False), (1,)),
            (lambda i: response(i, 1, True), (1,)),
            (lambda i: response(i, 0, True, True), (0,)),
            (lambda i: response(i, 1, False, True), (0,)),
            (lambda i: response(i, 0, True), (0, 1)),
            (lambda i: None, (0, 1)),
        )
        weights = [1, 3, 5]
        for selected in product(labels, repeat=len(weights)):
            qualifications = [label[0](i) for i, label in enumerate(selected)]
            result = replay(*inputs(weights, [q for q in qualifications if q is not None], 1), 1)
            counts = result["environments"][0]
            observed = [sum(w * vote for w, vote in zip(weights, votes))
                        for votes in product(*(label[1] for label in selected))]
            self.assertEqual(counts["first_discrepancy_weight_lower"], min(observed))
            self.assertEqual(counts["first_discrepancy_weight_upper"], max(observed))

    def test_consumer_can_require_exactly_one_original_environment(self):
        original, qualification = inputs([1], [], 0)
        verdict = replay(original, qualification, 0, expected_environment_sha256=ENV[0])
        self.assertEqual(len(verdict["environments"]), 1)
        with self.assertRaisesRegex(ValueError, "single selected environment"):
            replay(original, qualification, 0, expected_environment_sha256=ENV[1])
        original, qualification = inputs([1], [], 0, second=True)
        with self.assertRaisesRegex(ValueError, "single selected environment"):
            replay(original, qualification, 0, expected_environment_sha256=ENV[0])

    def test_cli_uses_fixed_limit_and_does_not_publish_rows(self):
        original, qualification = inputs([5, 13], [response(0, 0, False)], None)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            original_raw, original_sha256 = document_pin(original)
            qualification_raw, qualification_sha256 = document_pin(qualification)
            (path / "original").write_bytes(original_raw)
            (path / "qualification").write_bytes(qualification_raw)
            for evidence_pin, raw in EVIDENCE.items():
                (path / evidence_pin).write_bytes(raw)
            invocation = [sys.executable, "-B", str(Path(__file__).with_name("price.py")),
                          str(path / "original"), str(path / "qualification"), directory,
                          "--original-sha256", original_sha256, "--qualification-sha256", qualification_sha256,
                          "--installation-sha256", INSTALL, "--limit", "all"]
            output = subprocess.check_output(invocation, text=True)
            self.assertNotIn(UNIT[0], output)
            self.assertEqual(json.loads(output)["environments"][0]["false_positive_weight"], 5)
            (path / pin(b"qualified first response")).unlink()
            rejected = subprocess.run(invocation, text=True, capture_output=True)
            self.assertEqual(rejected.returncode, 1)
            self.assertEqual(rejected.stdout, "")


if __name__ == "__main__":
    unittest.main()
