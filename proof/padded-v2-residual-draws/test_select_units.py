"""Check sparse residual selection against all small ordered samples."""

from copy import deepcopy
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
import runpy
import unittest


TOOLS = runpy.run_path(str(Path(__file__).with_name("select_units.py")))
PLANNER = TOOLS["PLANNER"]
SELECT = TOOLS["select_units"]


def occurrence(index, pin, weight, classification="residual", start=0):
    result = {"index": index, "row_sha256": pin, "weight": weight, "classification": classification}
    if classification == "residual":
        result["residual_start"] = start
    return result


class SelectUnitsTest(unittest.TestCase):
    def test_every_small_digit_sequence_maps_bijectively_to_ordered_units(self):
        pin = "a" * 64
        for count in range(1, 7):
            for draws in range(count + 1):
                with self.subTest(population=count, draws=draws):
                    plan = PLANNER(count, 0, 0, 0, Fraction(count - draws, count))
                    plan["occurrences"] = [occurrence(0, pin, count)]
                    outputs = set()
                    for ranks in product(*(range(count - i) for i in range(draws))):
                        selected = SELECT(plan, iter(ranks))
                        units = tuple(row["residual_unit"] for row in selected)
                        self.assertNotIn(units, outputs)
                        outputs.add(units)
                        for unit, row in zip(units, selected, strict=True):
                            self.assertEqual(row, {"residual_unit": unit, "occurrence_index": 0,
                                                   "row_sha256": pin, "unit_offset": unit})
                    self.assertEqual(outputs, set(permutations(range(count), draws)))

    def mixed_plan(self):
        plan = PLANNER(8, 2, 1, "1/8", "1/5")
        plan["occurrences"] = [
            occurrence(0, "a" * 64, 2, "synchronized"),
            occurrence(1, "b" * 64, 2),
            occurrence(2, "c" * 64, 0, start=2),
            occurrence(3, "b" * 64, 3, start=2),
            occurrence(4, "d" * 64, 1, "witnessed_disagreement"),
        ]
        return plan

    def test_distinguishes_duplicate_occurrences_and_skips_zero_weight(self):
        self.assertEqual(SELECT(self.mixed_plan(), [0, 0, 2, 0]), [
            {"residual_unit": 0, "occurrence_index": 1, "row_sha256": "b" * 64, "unit_offset": 0},
            {"residual_unit": 4, "occurrence_index": 3, "row_sha256": "b" * 64, "unit_offset": 2},
            {"residual_unit": 2, "occurrence_index": 3, "row_sha256": "b" * 64, "unit_offset": 0},
            {"residual_unit": 3, "occurrence_index": 3, "row_sha256": "b" * 64, "unit_offset": 1},
        ])

    def test_huge_implicit_residual_roster_and_high_index(self):
        population = 2**256
        plan = PLANNER(population, 0, 0, "1/4", "1/2")
        self.assertEqual(plan["draws"], 3)
        plan["occurrences"] = [occurrence(0, "a" * 64, 1),
                               occurrence(1, "b" * 64, population - 1, start=1)]
        selected = SELECT(plan, [population - 1, 0, 0])
        self.assertEqual([row["residual_unit"] for row in selected], [population - 1, 0, population - 2])
        self.assertEqual([row["occurrence_index"] for row in selected], [1, 0, 1])
        self.assertEqual([row["unit_offset"] for row in selected], [population - 2, 0, population - 3])

    def test_proven_budget_requires_empty_ranks_and_violated_budget_rejects(self):
        plan = PLANNER(3, 2, 0, "1/3", 0)
        plan["occurrences"] = [occurrence(0, "a" * 64, 2, "synchronized"), occurrence(1, "b" * 64, 1)]
        self.assertEqual(SELECT(plan, []), [])
        with self.assertRaisesRegex(ValueError, "rank count"):
            SELECT(plan, [0])
        plan = PLANNER(3, 0, 1, 0, "1/2")
        plan["occurrences"] = [occurrence(0, "a" * 64, 1, "witnessed_disagreement"), occurrence(1, "b" * 64, 2)]
        with self.assertRaisesRegex(ValueError, "already violated"):
            SELECT(plan, [])

    def test_rejects_extra_missing_and_out_of_range_ranks(self):
        for ranks in ([0, 0, 0], [0, 0, 0, 0, 0], [0, 4, 0, 0], [-1, 0, 0, 0], [False, 0, 0, 0]):
            with self.subTest(ranks=ranks), self.assertRaisesRegex(ValueError, "rank count|shrinking range"):
                SELECT(self.mixed_plan(), ranks)

    def test_rejects_plan_count_and_occurrence_changes(self):
        plan = self.mixed_plan()
        mutations = (
            ("population", 9),
            ("certified_good", 1),
            ("unresolved", 4),
            ("draws", 3),
            ("status", "budget_proven"),
        )
        for field, replacement in mutations:
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, f"inconsistent {field}"):
                SELECT({**plan, field: replacement}, [0, 0, 0, 0])
        for index, field, replacement in (
            (0, "weight", -1),
            (1, "weight", True),
            (1, "row_sha256", "B" * 64),
            (2, "residual_start", 1),
            (3, "index", 2),
            (4, "row_sha256", "b" * 64),
        ):
            changed = deepcopy(plan)
            changed["occurrences"][index][field] = replacement
            with self.subTest(index=index, field=field), self.assertRaises(ValueError):
                SELECT(changed, [0, 0, 0, 0])


if __name__ == "__main__":
    unittest.main()
