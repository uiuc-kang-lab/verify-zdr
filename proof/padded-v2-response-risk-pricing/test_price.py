"""Check exact shared-threshold pricing against the selector semantics."""

from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import price


def populations(*environments):
    return {"format": price.POPULATIONS, "environments": [{"rows": rows} for rows in environments]}


def response(rank, prepared, weight=1):
    return {"kind": "response", "rank": rank, "prepared": prepared, "weight": weight}


def no_prediction(weight):
    return {"kind": "no_prediction", "weight": weight}


def unknown(weight):
    return {"kind": "unknown", "weight": weight}


class ResponseRisk(unittest.TestCase):
    def test_largest_u64_needs_unconditional_enable(self):
        rank = price.RANK_COUNT - 1
        result = price.price(populations([response(rank, True)]))
        self.assertIsNone(result["limit"])
        self.assertEqual(result["maximum_miss_upper"], "0")
        result = price.price(populations([response(rank, False)]))
        self.assertEqual(result["limit"], 0)

    def test_strict_threshold_and_original_denominators(self):
        result = price.price(populations(
            [response(0, True, 3), response(1, False, 7), unknown(2), no_prediction(11)],
            [response(1, False, 2), unknown(1), no_prediction(17), response(1, True, 0)],
        ))
        self.assertEqual(result["limit"], 1)
        self.assertEqual(result["maximum_miss_upper"], "2/23")
        self.assertEqual(result["environments"], [
            {"original_weight": 23, "miss_weight_upper": 2, "miss_upper": "2/23"},
            {"original_weight": 20, "miss_weight_upper": 1, "miss_upper": "1/20"},
        ])

    def test_one_limit_is_minimax_and_not_independently_tuned(self):
        environments = ([response(4, True, 3), response(1, True, 2), no_prediction(5)],
                        [response(4, False, 4), response(1, False, 1), no_prediction(5)])
        self.assertEqual([price.price(populations(rows))["maximum_miss_upper"] for rows in environments], ["0", "0"])
        result = price.price(populations(*environments))
        self.assertEqual((result["limit"], result["maximum_miss_upper"]), (2, "3/10"))

    def test_duplicate_ranks_and_exact_large_weights(self):
        large = 2**256
        result = price.price(populations([response(4, True, large), response(4, False, large),
                                         no_prediction(1), unknown(7)]))
        self.assertEqual(result["limit"], 0)
        self.assertEqual(result["maximum_miss_upper"], str(Fraction(large + 7, 2 * large + 8)))
        self.assertEqual(result["environments"][0]["original_weight"], 2 * large + 8)

    def test_all_unknown_and_no_prediction(self):
        result = price.price(populations([unknown(3)], [no_prediction(5), unknown(0)]))
        self.assertEqual(result["limit"], 0)
        self.assertEqual(result["maximum_miss_upper"], "1")
        self.assertEqual([r["miss_upper"] for r in result["environments"]], ["1", "0"])

    def test_fixed_limit_prices_supplied_law_without_retuning(self):
        document = populations([response(4, True, 2), response(4, False, 5), unknown(1), no_prediction(3)])
        fixed = price.price_fixed(document, 5)
        self.assertEqual(fixed["scope"], "finite_enumerated_installed_response_risk")
        self.assertEqual(fixed["limit"], 5)
        self.assertEqual(fixed["maximum_miss_upper"], "6/11")
        self.assertEqual(fixed["environments"],
                         [{"original_weight": 11, "miss_weight_upper": 6, "miss_upper": "6/11"}])
        optimized = price.price(document)
        self.assertEqual((optimized["limit"], optimized["maximum_miss_upper"]), (0, "3/11"))
        equal_rank = price.price_fixed(document, 4)
        self.assertEqual((equal_rank["limit"], equal_rank["maximum_miss_upper"]), (4, "3/11"))

    def test_fixed_all_differs_from_maximum_finite_limit(self):
        maximum = price.RANK_COUNT - 1
        document = populations([response(maximum, True, 2), response(maximum, False, 5)])
        off = price.price_fixed(document, maximum)
        on = price.price_fixed(document, None)
        self.assertEqual((off["limit"], off["maximum_miss_upper"]), (maximum, "2/7"))
        self.assertEqual((on["limit"], on["maximum_miss_upper"]), (None, "5/7"))
        for value in (-1, price.RANK_COUNT, False, "all"):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, "u64 integer or null"):
                price.price_fixed(document, value)

    def test_sweep_matches_exhaustive_small_rank_oracle(self):
        # Enumerate joint laws with crossed labels, repeated ranks and no uniformity.
        atoms = list(product(range(3), (False, True)))
        cases = []
        for rank0, rank1 in product(atoms, repeat=2):
            cases.append([response(*rank0, 4), response(*rank1, 2), unknown(1), no_prediction(3)])
        for left, right in product(cases, repeat=2):
            populations_to_price = (left, right)

            def risk(limit, rows):
                bad = sum(row["weight"] for row in rows
                          if row["kind"] == "unknown"
                          or (row["kind"] == "response" and (row["rank"] < limit) is not row["prepared"]))
                return Fraction(bad, sum(row["weight"] for row in rows))

            worst, limit = min((max(risk(cut, rows) for rows in populations_to_price), cut) for cut in range(4))
            result = price.price(populations(*populations_to_price))
            self.assertEqual((result["maximum_miss_upper"], result["limit"]), (str(worst), limit))
            self.assertEqual([r["miss_upper"] for r in result["environments"]],
                             [str(risk(limit, rows)) for rows in populations_to_price])

    def test_reject_invalid_original_populations(self):
        invalid = (
            (populations(), "nonempty finite"),
            (populations([]), "positive total"),
            (populations([unknown(0)]), "positive total"),
            (populations([unknown(True)]), "nonnegative integer"),
            (populations([unknown(-1)]), "nonnegative integer"),
            (populations([response(False, True)]), "u64 rank"),
            (populations([response(-1, True)]), "u64 rank"),
            (populations([response(price.RANK_COUNT, True)]), "u64 rank"),
            (populations([response(0, 1)]), "Boolean preparation"),
            (populations([{"kind": "other", "weight": 2}]), "classification"),
            (populations([{**unknown(3), "private_field": "secret"}]), "wrong fields"),
        )
        for document, error in invalid:
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                price.price(document)

    def test_cli_binds_selected_bytes_and_reports_aggregates_only(self):
        rank = 123456789
        raw = json.dumps(populations([response(rank, False), no_prediction(10)])).encode()
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "original.json"
            source.write_bytes(raw)
            command = [sys.executable, "-B", price.__file__, source, "--sha256", sha256(raw).hexdigest()]
            result = subprocess.run(command, check=True, capture_output=True, text=True)
            self.assertNotIn(str(rank), result.stdout)
            self.assertNotIn("prepared", result.stdout)
            self.assertEqual(json.loads(result.stdout), price.price(json.loads(raw)))
            source.write_bytes(raw + b" ")
            wrong = subprocess.run(command, capture_output=True, text=True)
            self.assertNotEqual(wrong.returncode, 0)
            self.assertIn("selected SHA-256", wrong.stderr)
            self.assertEqual(wrong.stdout, "")

    def test_cli_rejects_duplicate_keys(self):
        raw = b'{"format":"first","format":"second","environments":[]}'
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "original.json"
            source.write_bytes(raw)
            result = subprocess.run([sys.executable, "-B", price.__file__, source], capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("duplicate field", result.stderr)
            self.assertEqual(result.stdout, "")

    def test_cli_fixed_zero_all_and_invalid_limit(self):
        document = populations([response(0, True, 1), response(price.RANK_COUNT - 1, False, 2)])
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "original.json"
            raw = json.dumps(document).encode()
            source.write_bytes(raw)
            command = [sys.executable, "-B", price.__file__, source, "--sha256", sha256(raw).hexdigest()]
            for text, value in (("0", 0), ("all", None), (str(price.RANK_COUNT - 1), price.RANK_COUNT - 1)):
                with self.subTest(limit=text):
                    result = subprocess.run([*command, "--limit", text], check=True, capture_output=True)
                    self.assertEqual(json.loads(result.stdout), price.price_fixed(document, value))
            for text in ("-1", "2.5", str(price.RANK_COUNT), "ALL"):
                with self.subTest(limit=text):
                    result = subprocess.run([*command, "--limit", text], capture_output=True, text=True)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertEqual(result.stdout, "")
                    self.assertIn("expected a decimal u64 integer or all", result.stderr)


if __name__ == "__main__":
    unittest.main()
