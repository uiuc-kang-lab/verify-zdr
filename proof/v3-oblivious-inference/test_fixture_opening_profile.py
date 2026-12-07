import copy
import json
import unittest
from pathlib import Path

from profile_fixture_opening import prices,summary


class LocalQualification(unittest.TestCase):
    def test_raw_pmu_rows_and_recomputed_summary(self):
        archived=json.loads(Path(__file__).with_name("fixture-opening-pmu.json").read_bytes())
        result=summary(archived["trials"])
        self.assertEqual(result, archived["summary"])
        self.assertEqual(sum(r["accepted"] for r in result.values()),40)
        for stage,lo_med_hi in result["admitted"]["min_median_max"].items():
            other=result["refused"]["min_median_max"][stage]
            self.assertLessEqual(max(lo_med_hi[0],other[0]),min(lo_med_hi[2],other[2]))
        for change in ("missing","multiplexed","decreasing"):
            row=copy.deepcopy(archived["trials"][0])
            if change=="missing":
                del row["samples"]["draw_start"]
            elif change=="multiplexed":
                row["samples"]["draw_start"][2]-=1
            else:
                row["samples"]["draw_end"][0]=row["samples"]["draw_start"][0]-1
            with self.assertRaises(ValueError):
                prices(row)
