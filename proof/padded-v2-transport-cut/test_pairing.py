"""Cross-check exact transport against every small integral coupling."""
from functools import cache
from itertools import product
from math import lcm
import unittest
from unittest.mock import patch

import pairing
from pairing import solve, verify


def scaled_marginals(left, right):
    left_total = sum(row[2] for row in left)
    right_total = sum(row[2] for row in right)
    width = lcm(left_total, right_total)
    return width, [row[2] * (width // left_total) for row in left], [
        row[2] * (width // right_total) for row in right
    ]


def attainable_allocations(total, remaining):
    """Enumerate possible entries of one coupling row in original column order."""
    if not remaining:
        if not total:
            yield ()
        return
    for first in range(min(total, remaining[0]) + 1):
        for rest in attainable_allocations(total - first, remaining[1:]):
            yield (first, *rest)


def brute_retained(left, right, support):
    _, supplies, demands = scaled_marginals(left, right)

    @cache
    def opt(index, remaining):
        if index == len(left):
            return 0
        reply, successor, _ = left[index]
        scores = []
        for allocated in attainable_allocations(supplies[index], remaining):
            retained = sum(weight for weight, (target_reply, target, _) in zip(allocated, right, strict=True)
                           if reply is not None and reply == target_reply and (reply, successor, target) in support)
            next_remaining = tuple(capacity - weight for capacity, weight in zip(remaining, allocated, strict=True))
            scores.append(retained + opt(index + 1, next_remaining))
        return max(scores)

    return opt(0, tuple(demands))


class TransportCut(unittest.TestCase):
    def assert_solution(self, left, right, support, expected):
        certificate = solve(left, right, support)
        self.assertEqual(set(certificate), {"width", "pairs", "left_cut", "right_cut", "retained"})
        width, supplies, demands = scaled_marginals(left, right)
        self.assertEqual(certificate["width"], width)
        self.assertEqual(certificate["retained"], expected)
        self.assertEqual(verify(left, right, support, certificate), expected)

        pairs = certificate["pairs"]
        self.assertTrue(all(weight > 0 for _, _, weight in pairs))
        locations = [(i, j) for i, j, _ in pairs]
        self.assertEqual(locations, sorted(set(locations)))
        self.assertEqual([sum(weight for i, _, weight in pairs if i == row) for row in range(len(left))],
                         supplies)
        self.assertEqual([sum(weight for _, j, weight in pairs if j == col) for col in range(len(right))],
                         demands)
        return certificate

    def test_every_two_by_two_support_and_small_original_weight(self):
        arcs = [("same", a, b) for a in ("A", "B") for b in ("X", "Y")]
        for supplies, demands in product(product(range(3), repeat=2), repeat=2):
            if not sum(supplies) or not sum(demands):
                continue
            left = [("same", name, weight) for name, weight in zip(("A", "B"), supplies)]
            right = [("same", name, weight) for name, weight in zip(("X", "Y"), demands)]
            for present in product((False, True), repeat=len(arcs)):
                support = {arc for arc, allowed in zip(arcs, present) if allowed}
                with self.subTest(supplies=supplies, demands=demands, support=support):
                    self.assert_solution(left, right, support, brute_retained(left, right, support))

    def test_reply_scope_and_none_keep_original_mass(self):
        left = [("r", "A", 1), (None, "A", 2), ("s", "A", 3)]
        right = [("r", "X", 2), (None, "X", 3), ("s", "X", 1)]
        self.assert_solution(left, right, {("r", "A", "X")}, 1)
        self.assert_solution(left, right, {("s", "A", "X")}, 1)
        self.assert_solution(left, right, {("r", "A", "X"), ("s", "A", "X")}, 2)
        self.assert_solution(left, right, set(), 0)

    def test_augmenting_path_reroutes_the_first_match(self):
        left = [("r", "A", 1), ("r", "B", 1)]
        right = [("r", "X", 1), ("r", "Y", 1)]
        support = {("r", "A", "X"), ("r", "A", "Y"), ("r", "B", "X")}
        certificate = self.assert_solution(left, right, support, 2)
        self.assertEqual(certificate["pairs"], [[0, 1, 1], [1, 0, 1]])

    def test_duplicate_occurrences_and_zero_weight_keep_their_indices(self):
        left = [("r", "A", 1), ("r", "zero", 0), ("r", "A", 2)]
        right = [("r", "X", 0), ("r", "X", 2), ("r", "X", 1)]
        support = {("r", "A", "X"), ("r", "zero", "X")}
        certificate = self.assert_solution(left, right, support, 3)
        self.assertEqual({i for i, _, _ in certificate["pairs"]}, {0, 2})
        self.assertEqual({j for _, j, _ in certificate["pairs"]}, {1, 2})

    def test_duplicate_heavy_search_uses_only_distinct_incidences(self):
        copies = 12000
        left = [("r", "A", 2), ("s", "B", 1)] * copies + [("r", "A", 0)]
        right = [("r", "X", 1), ("s", "Y", 2)] * copies + [("r", "X", 0)]
        support = {("r", "A", "X")}
        original = pairing.good_edges

        def only_distinct_incidence_rows(sources, targets, relation):
            self.assertEqual((len(sources), len(targets)), (2, 2))
            return original(sources, targets, relation)

        with patch.object(pairing, "good_edges", only_distinct_incidence_rows):
            certificate = solve(left, right, support)
            self.assertEqual(verify(left, right, support, certificate), copies)
        self.assertEqual(certificate["width"], 3 * copies)
        self.assertEqual(certificate["retained"], copies)
        self.assertEqual(certificate["left_cut"], list(range(len(left))))
        self.assertEqual(certificate["right_cut"], list(range(0, len(right), 2)))
        supply, demand = [0] * len(left), [0] * len(right)
        for i, j, weight in certificate["pairs"]:
            supply[i] += weight
            demand[j] += weight
        self.assertEqual(supply, [row[2] for row in left])
        self.assertEqual(demand, [row[2] for row in right])
        self.assertEqual(solve(left, right, support), certificate)

    def test_verifier_preserves_split_class_cut_semantics_and_checks_zero_targets(self):
        left = [("r", "A", 1), ("r", "A", 0)]
        right = [("r", "X", 1), ("r", "X", 0)]
        support = {("r", "A", "X")}
        certificate = solve(left, right, support)
        # The left class need not be wholly selected for a valid cut.
        split = {**certificate, "left_cut": [0], "right_cut": [0, 1]}
        self.assertEqual(verify(left, right, support, split), 1)
        # Excluding a zero-weight duplicate target still crosses that cut.
        with self.assertRaisesRegex(ValueError, "crosses a supported pair"):
            verify(left, right, support, {**split, "right_cut": [0]})
        harmless = {**certificate, "left_cut": [], "right_cut": [1]}
        self.assertEqual(verify(left, right, support, harmless), 1)

    def test_zero_total_arms_are_rejected(self):
        empty = [("r", "zero", 0)]
        positive = [("r", "A", 1)]
        certificate = {"width": 0, "pairs": [], "left_cut": [], "right_cut": [], "retained": 0}
        for left, right in ((empty, positive), (positive, empty), (empty, empty), ([], positive)):
            with self.subTest(left=left, right=right):
                with self.assertRaises(ValueError):
                    solve(left, right, set())
                with self.assertRaises(ValueError):
                    verify(left, right, set(), certificate)

    def test_unequal_source_totals_are_scaled_to_their_lcm(self):
        left = [("r", "A", 1), ("r", "B", 2)]
        right = [("r", "X", 1), ("r", "Y", 3)]
        support = {("r", "A", "X"), ("r", "B", "Y")}
        certificate = self.assert_solution(left, right, support, 11)
        self.assertEqual(certificate["width"], 12)
        self.assertEqual(certificate["pairs"], [[0, 0, 3], [0, 1, 1], [1, 1, 8]])

    def test_enormous_masses_use_integer_capacity_without_expansion(self):
        huge = 10**240
        left = [("r", "A", huge), ("r", "B", 1)]
        right = [("r", "X", huge + 1), ("r", "Y", 1)]
        support = {("r", "A", "X"), ("r", "B", "Y")}
        width = (huge + 1) * (huge + 2)
        certificate = self.assert_solution(left, right, support, width - 1)
        self.assertEqual(certificate["width"], width)
        self.assertEqual(len(certificate["pairs"]), 3)

    def test_verifier_accepts_a_different_optimal_coupling_and_cut(self):
        left = [("r", "A", 1), ("r", "B", 1)]
        right = [("r", "X", 1), ("r", "Y", 1)]
        support = {("r", a, b) for a in ("A", "B") for b in ("X", "Y")}
        off_diagonal = {"width": 2, "pairs": [[1, 0, 1], [0, 1, 1]],
                        "left_cut": [1, 0], "right_cut": [1, 0], "retained": 2}
        self.assertEqual(verify(left, right, support, off_diagonal), 2)

    def test_adversarial_cuts_and_marginals_are_rejected(self):
        left = [("r", "A", 1), ("r", "B", 1)]
        right = [("r", "X", 1), ("r", "Y", 1)]
        support = {("r", "A", "X")}
        genuine = self.assert_solution(left, right, support, 1)
        doubled = [[i, j, 2 * weight] for i, j, weight in genuine["pairs"]]
        examples = {
            "wrong_left_marginal": {"pairs": [[0, 0, 1], [0, 1, 1]]},
            "wrong_right_marginal": {"pairs": [[0, 0, 1], [1, 0, 1]]},
            "unsupported_cut_crossing": {"left_cut": [0, 1], "right_cut": [1], "retained": 1},
            "non_tight_cut": {"left_cut": [], "right_cut": []},
            "duplicate_cut_occurrence": {"left_cut": [1, 1]},
            "out_of_range_cut": {"left_cut": [2]},
            "out_of_range_pair": {"pairs": [[0, 0, 1], [2, 1, 1]]},
            "false_retained_mass": {"retained": 2},
            "feasible_but_suboptimal": {"pairs": [[0, 1, 1], [1, 0, 1]], "retained": 0},
            "inflated_common_denominator": {"width": 4, "pairs": doubled, "retained": 2},
        }
        for case, patch in examples.items():
            with self.subTest(case=case), self.assertRaises(ValueError):
                verify(left, right, support, {**genuine, **patch})

    def test_certificate_cannot_split_one_occurrence_pair_into_duplicate_entries(self):
        left = [("r", "A", 2)]
        right = [("r", "X", 2)]
        support = {("r", "A", "X")}
        genuine = self.assert_solution(left, right, support, 2)
        with self.assertRaises(ValueError):
            verify(left, right, support, {**genuine, "pairs": [[0, 0, 1], [0, 0, 1]]})

    def test_cut_closure_also_checks_edges_from_zero_weight_occurrences(self):
        left = [("r", "A", 1), ("r", "zero", 0)]
        right = [("r", "X", 1)]
        support = {("r", "zero", "X")}
        genuine = self.assert_solution(left, right, support, 0)
        # The listed capacities still sum to zero. The added index crosses
        # an eligible edge into the unselected right occurrence.
        bogus = {**genuine, "left_cut": [0, 1], "right_cut": []}
        with self.assertRaises(ValueError):
            verify(left, right, support, bogus)


if __name__ == "__main__":
    unittest.main()
