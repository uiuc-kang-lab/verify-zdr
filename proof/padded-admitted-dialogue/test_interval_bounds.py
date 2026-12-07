import itertools
from fractions import Fraction
import unittest

from interval_bounds import deadline_bounds


class IntervalBounds(unittest.TestCase):
    def test_view_specific_to_one_arm_and_zero_time_return(self):
        def exact(view, weight):
            return dict(view=view, weight=weight, earliest=0, latest=0)

        arms = {"real": [exact("a", 2), exact("b", 1), exact("zero", 0)],
                "ideal": [exact("b", 3)]}
        self.assertEqual(deadline_bounds(arms)["possible_upper"], "0")
        stopped = deadline_bounds(arms, allow_stop=True)
        self.assertEqual(stopped["guaranteed_lower"], "2/3")
        self.assertEqual(stopped["possible_upper"], "2/3")
        self.assertEqual(stopped["lower_witness"]["deadlines"]["a"], 0)
        self.assertIsNone(stopped["lower_witness"]["deadlines"]["b"])

    def test_invalid_interval_and_empty_arm(self):
        row = dict(view="same", weight=1, earliest=4, latest=3)
        with self.assertRaisesRegex(ValueError, "latest"):
            deadline_bounds({"real": [row], "ideal": []})
        with self.assertRaisesRegex(ValueError, "positive mass"):
            deadline_bounds({"real": [{**row, "latest": None}], "ideal": []})

    def test_against_all_completions_and_decisions(self):
        windows = ((None,), (0,), (1, 2), (1, 2, None))
        views = (0, 1, 0, 1)
        weights = (2, 1, 1, 3)
        for table in itertools.product(windows, repeat=4):
            rows = []
            for view, weight, times in zip(views, weights, table):
                positive = [t for t in times if t is not None]
                rows.append(dict(view=str(view), weight=weight, earliest=min(positive, default=None),
                                 latest=None if None in times else max(positive)))
            arms = dict(real=rows[:2], ideal=rows[2:])
            for stop in (False, True):
                result = deadline_bounds(arms, stop)
                attainable = []
                for actual in itertools.product(*table):
                    witness = result["lower_witness"]
                    if witness is not None:
                        ds = witness["deadlines"]
                        votes = [w * (t is not None and ds[str(v)] is not None and t <= ds[str(v)])
                                 for w, t, v in zip(weights, actual, views)]
                        gap = Fraction(sum(votes[:2]), 3) - Fraction(sum(votes[2:]), 4)
                        signed = gap if witness["orientation"] == "real_minus_ideal" else -gap
                        self.assertGreaterEqual(signed, Fraction(result["guaranteed_lower"]))
                        if not stop:
                            self.assertNotIn(None, ds.values())
                    gaps = []
                    for limits in itertools.product(range(-int(stop), 3), repeat=2):
                        votes = [w * (t is not None and t <= limits[v])
                                 for w, t, v in zip(weights, actual, views)]
                        gaps.append(abs(Fraction(sum(votes[:2]), 3) - Fraction(sum(votes[2:]), 4)))
                    attainable.append(max(gaps))
                self.assertLessEqual(Fraction(result["guaranteed_lower"]), min(attainable))
                self.assertEqual(Fraction(result["possible_upper"]), max(attainable))
                if all(len(ts) == 1 for ts in table):
                    self.assertEqual(result["guaranteed_lower"], result["possible_upper"])


if __name__ == "__main__":
    unittest.main()
