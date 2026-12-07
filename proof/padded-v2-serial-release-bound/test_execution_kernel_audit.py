"""Exercise normalized kernel overlap against explicit small transports."""
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
import runpy
import tempfile
import unittest

import execution_kernel_audit as audit


PROOF = Path(__file__).resolve().parent.parent
EVIDENCE = runpy.run_path(str(PROOF / "padded-v2-pricing-evidence/check.py"))
PRICING = EVIDENCE["pricing_module"]()
TAPE = sha256(b"original host tape").hexdigest()
CASE = sha256(b"original matched cut case").hexdigest()
OUTCOMES = tuple(sha256(value).hexdigest() for value in (b"complete A", b"complete B", b"complete C"))


def occurrence(outcome, weight):
    return {"joint_outcome_sha256": outcome, "weight": weight}


def table(weights):
    return [occurrence(outcome, weight) for outcome, weight in zip(OUTCOMES, weights, strict=True)]


def pair(left, right):
    return {"deployed": left, "modeled": right}


def unsigned_selection():
    return {"profile_sha256": "original-profile", "host_law_sha256": "original-host-law",
            "shared": {"fuel": 1}, "price_requests": {TAPE: "original-price"},
            "qualification_sha256": "separate-release-approval", "execution_law_transfer": {"statement": "separate"}}


def document(selection, initial, rounds):
    reference = {key: value for key, value in selection.items()
                 if key not in ("qualification_sha256", "execution_law_transfer")}
    original = {"initial": initial, "rounds": rounds}
    return {"format": audit.FORMAT, "reference_selection_sha256": PRICING.digest(PRICING.canonical(reference)),
            "by_tape": {TAPE: {"real": deepcopy(original), "ideal": deepcopy(original)}}}


def schedules(initial, rounds):
    original = {"initial_mismatch_upper": initial, "round_mismatch_uppers": rounds}
    return {TAPE: {"real": deepcopy(original), "ideal": deepcopy(original)}}


def allocations(total, capacities):
    if not capacities:
        if total == 0:
            yield ()
        return
    first, *rest = capacities
    for amount in range(min(total, first) + 1):
        for suffix in allocations(total - amount, rest):
            yield (amount, *suffix)


def transports(supply, demand):
    if not supply:
        if not any(demand):
            yield ()
        return
    for row in allocations(supply[0], demand):
        remaining = tuple(cap - used for cap, used in zip(demand, row, strict=True))
        for suffix in transports(supply[1:], remaining):
            yield (row, *suffix)


class ExecutionKernelAudit(unittest.TestCase):
    def test_exact_normalization_matches_explicit_integer_transports(self):
        distributions = [row for row in product(range(3), repeat=3) if 0 < sum(row) <= 4]
        for left, right in product(distributions, repeat=2):
            n, m = sum(left), sum(right)
            supply = tuple(weight * m for weight in left)
            demand = tuple(weight * n for weight in right)
            maximum_equal = max(sum(row[i] for i, row in enumerate(flow))
                                for flow in transports(supply, demand))
            actual = audit.cut_mismatch({CASE: pair(table(left), table(right))}, {}, PRICING)
            self.assertEqual(actual, 1 - Fraction(maximum_equal, n * m), (left, right))

    def test_duplicate_zero_occurrences_unequal_totals_and_worst_case(self):
        a, b, zero = OUTCOMES
        left = [occurrence(a, 1), occurrence(b, 1), occurrence(a, 2), occurrence(zero, 0), occurrence(a, 0)]
        right = [occurrence(zero, 0), occurrence(b, 4), occurrence(a, 2)]
        roles = {}
        weights, total = audit.histogram(left, roles, PRICING)
        self.assertEqual(weights, {a: 3, b: 1, zero: 0})
        self.assertEqual(total, 4)
        self.assertEqual(audit.cut_mismatch({CASE: pair(left, right)}, roles, PRICING), Fraction(5, 12))
        second = sha256(b"second original matched cut case").hexdigest()
        identical = pair(left, left)
        self.assertEqual(audit.cut_mismatch({CASE: identical, second: pair(left, right)}, roles, PRICING),
                         Fraction(5, 12))
        self.assertEqual(set(roles.values()), {CASE, second, a, b, zero})

    def test_empty_and_explicitly_unresolved_cuts_charge_one(self):
        roles = {}
        self.assertEqual(audit.cut_mismatch({}, roles, PRICING), Fraction(1))
        self.assertEqual(roles, {})
        exact = pair(table((1, 1, 0)), table((1, 1, 0)))
        second = sha256(b"unresolved original cut case").hexdigest()
        self.assertEqual(audit.cut_mismatch({CASE: exact, second: None}, roles, PRICING), Fraction(1))
        self.assertIn(f"execution_kernel.case.{second}", roles)
        for malformed in (None, [], "unresolved"):
            with self.subTest(cases=malformed), self.assertRaises(ValueError):
                audit.cut_mismatch(malformed, {}, PRICING)

    def test_separate_initial_and_ordered_round_caps(self):
        selection = unsigned_selection()
        normalized = pair(table((1, 1, 0)), table((2, 2, 0)))
        mismatch = pair(table((2, 0, 0)), table((1, 2, 0)))
        original = document(selection, {CASE: normalized}, [{CASE: mismatch}])
        caps = schedules("0", ["2/3"])
        support = {TAPE: object()}
        result, roles = audit.check(original, selection, caps, support, 1, PRICING)
        self.assertEqual(result[TAPE], {arm: {"initial_mismatch_upper": "0", "round_mismatch_uppers": ["2/3"]}
                                        for arm in ("real", "ideal")})
        self.assertIn(f"execution_kernel.case.{CASE}", roles)

        tampered = deepcopy(original)
        tampered["by_tape"][TAPE]["ideal"]["rounds"][0][CASE]["modeled"][0]["weight"] = 0
        with self.assertRaisesRegex(ValueError, "exceeds the selected allowance"):
            audit.check(tampered, selection, caps, support, 1, PRICING)
        reduced = schedules("0", ["1/2"])
        with self.assertRaisesRegex(ValueError, "exceeds the selected allowance"):
            audit.check(original, selection, reduced, support, 1, PRICING)
        missing = deepcopy(original)
        missing["by_tape"][TAPE]["real"]["rounds"][0] = {}
        with self.assertRaisesRegex(ValueError, "exceeds the selected allowance"):
            audit.check(missing, selection, caps, support, 1, PRICING)
        checked, _ = audit.check(missing, selection, schedules("0", ["1"]), support, 1, PRICING)
        self.assertEqual(checked[TAPE]["real"]["round_mismatch_uppers"], ["1"])
        self.assertEqual(checked[TAPE]["ideal"]["round_mismatch_uppers"], ["2/3"])

    def test_rounds_cannot_be_reordered_under_signed_caps(self):
        selection = {**unsigned_selection(), "shared": {"fuel": 2}}
        same = pair(table((1, 0, 0)), table((2, 0, 0)))
        mismatch = pair(table((1, 0, 0)), table((1, 1, 0)))
        original = document(selection, {CASE: same}, [{CASE: same}, {CASE: mismatch}])
        caps = schedules("0", ["0", "1/2"])
        result, _ = audit.check(original, selection, caps, {TAPE: None}, 2, PRICING)
        self.assertEqual(result[TAPE]["real"]["round_mismatch_uppers"], ["0", "1/2"])
        original["by_tape"][TAPE]["real"]["rounds"].reverse()
        with self.assertRaisesRegex(ValueError, "exceeds the selected allowance"):
            audit.check(original, selection, caps, {TAPE: None}, 2, PRICING)

    def test_reference_binding_original_support_and_fuel(self):
        selection = unsigned_selection()
        original = document(selection, {}, [{CASE: None}])
        caps = schedules("1", ["1"])
        support = {TAPE: object()}
        for extra in (
            {"profile_sha256": "different-profile"},
            {"host_law_sha256": "different-host-law"},
            {"shared": {"fuel": 0}},
            {"price_requests": {TAPE: "different-conditional-price"}},
            {"host_policy_sha256": "new-original-policy"},
        ):
            with self.subTest(extra=extra), self.assertRaisesRegex(ValueError, "different reference selection"):
                audit.check(original, {**selection, **extra}, caps, support, 1, PRICING)
        excluded = {**selection, "qualification_sha256": "replacement approval",
                    "execution_law_transfer": {"statement": "different transfer wrapper"}}
        audit.check(original, excluded, caps, support, 1, PRICING)

        with self.assertRaisesRegex(ValueError, "exact original positive tape support"):
            audit.check(original, selection, caps, {TAPE: None, "foreign": None}, 1, PRICING)
        with self.assertRaisesRegex(ValueError, "exact original positive tape support"):
            audit.check(original, selection, {}, support, 1, PRICING)
        for changed in (0, 2):
            with self.subTest(fuel=changed), self.assertRaisesRegex(ValueError, "rounds must match original fuel"):
                audit.check(original, selection, caps, support, changed, PRICING)
        with self.assertRaisesRegex(ValueError, "rounds must match original fuel"):
            audit.check(original, selection, schedules("1", []), support, 1, PRICING)

    def test_outcome_roles_require_exact_original_bytes(self):
        outcome_bytes, case_bytes = b"complete joint outcome", b"original matched history/action case"
        outcome, case = [sha256(raw).hexdigest() for raw in (outcome_bytes, case_bytes)]
        same = [occurrence(outcome, 1)]
        selection = unsigned_selection()
        original = document(selection, {case: pair(same, same)}, [{}])
        _, roles = audit.check(original, selection, schedules("0", ["1"]), {TAPE: None}, 1, PRICING)
        with tempfile.TemporaryDirectory(prefix="execution-kernel-audit-") as temp:
            directory = Path(temp)
            (directory / outcome).write_bytes(outcome_bytes)
            (directory / case).write_bytes(case_bytes)
            matched = EVIDENCE["matched_files"](directory, roles)
            self.assertEqual(matched[f"execution_kernel.outcome.{outcome}"]["sha256"], outcome)
            (directory / outcome).write_bytes(b"tampered complete outcome")
            with self.assertRaisesRegex(ValueError, "evidence digest mismatch"):
                EVIDENCE["matched_files"](directory, roles)

    def test_fail_closed_on_zero_mass_and_malformed_occurrences(self):
        valid = table((1, 0, 0))
        for bad in (
            [],
            table((0, 0, 0)),
            [occurrence(OUTCOMES[0], True)],
            [occurrence(OUTCOMES[0], -1)],
            [occurrence(OUTCOMES[0].upper(), 1)],
            [{"joint_outcome_sha256": OUTCOMES[0], "weight": 1, "extra": "wrong"}],
        ):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                audit.cut_mismatch({CASE: pair(valid, bad)}, {}, PRICING)


if __name__ == "__main__":
    unittest.main()
