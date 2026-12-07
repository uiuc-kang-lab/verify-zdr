import copy
import unittest
from fractions import Fraction

from prefix_distance import group_audit, paired_upper


def observation(tick, reply=None):
    return [dict(signal=[], public=dict(tick=tick, observation="checkpoint"), private=reply or [])]


def plan():
    region = dict(first_tick=[0, 8], offsets=[0], tick_cap="1/8",
                  rounds=[dict(signal=[], public="checkpoint", private=[])])
    return dict(bands=[region], left=dict(planned=100, alpha="1/40"),
                right=dict(planned=75, alpha="1/40"))


class GroupAuditTest(unittest.TestCase):
    def test_unpaired_different_draws_and_sizes(self):
        result = group_audit(plan(), dict(left=[observation(1)]*100, right=[observation(7)]*75))
        expected = sum(paired_upper(n, 0, Fraction(1, 40)) for n in (75, 100))
        self.assertEqual(Fraction(result["advantage_confidence_upper"]), expected)
        self.assertEqual(result["confidence_level"], "19/20")

    def test_complete_history_and_missing_data(self):
        rows = [observation(7)]*95 + [None, [], observation(None), observation(8), observation(1, ["reply"])]
        result = group_audit(plan(), dict(left=rows, right=[observation(0)]*75))
        self.assertEqual((result["left"]["confirmed_hits"], result["left"]["inconclusive"]), (95, 1))
        with self.assertRaises(ValueError):
            group_audit(plan(), dict(left=rows[:-1], right=[None]*75))

    def test_disjoint_shapes_and_conflicting_evidence(self):
        design = plan()
        extra = copy.deepcopy(design["bands"][0])
        design["bands"].append(extra)
        samples = dict(left=[observation(0)]*100, right=[observation(1)]*75)
        with self.assertRaisesRegex(ValueError, "disjoint"):
            group_audit(design, samples)
        extra["first_tick"] = [9, 10]
        design["bands"][0]["tick_cap"] = extra["tick_cap"] = "1/100"
        result = group_audit(design, samples)
        self.assertTrue(result["confidence_region_empty"])
        self.assertEqual(result["advantage_confidence_upper"], "1")

    def test_offsets_use_first_present_tick(self):
        design = plan()
        band = design["bands"][0]
        band["rounds"] *= 3
        band["offsets"] = [None, 0, 4]
        match = observation(None) + observation(2) + observation(6)
        miss = observation(None) + observation(2) + observation(7)
        result = group_audit(design, dict(left=[match]*100, right=[miss]*75))
        self.assertEqual(result["left"]["confirmed_hits"], 100)
        self.assertEqual(result["right"]["confirmed_hits"], 0)

    def test_bias_is_arm_specific_and_charged_once(self):
        design = plan()
        samples = dict(left=[observation(1)]*100, right=[observation(2)]*75)
        base = Fraction(group_audit(design, samples)["advantage_confidence_upper"])
        design["left"]["hit_inflation_upper"] = "1/100"
        design["right"]["hit_inflation_upper"] = "1/50"
        result = group_audit(design, samples)
        self.assertEqual(Fraction(result["advantage_confidence_upper"]), base+Fraction(3, 100))

    def test_sequential_rounding(self):
        from prefix_distance import anytime_upper
        alpha, stake = Fraction(1, 4), Fraction(2, 3)
        for n in range(9):
            for misses in range(n+1):
                def capital(p):
                    return alpha*(1+stake*p)**(n-misses)*(1-stake*(1-p))**misses
                upper = anytime_upper(n, misses, alpha, stake)
                if upper < 1:
                    self.assertGreaterEqual(capital(upper), 1)
                self.assertLess(capital(upper-Fraction(1, 2**32)), 1)

    def test_stopping_on_first_favorable_result(self):
        from prefix_distance import anytime_upper
        alpha, truth, stake = Fraction(1, 4), Fraction(1, 2), Fraction(1)
        bounds = {(n, k): anytime_upper(n, k, alpha, stake) for n in range(9) for k in range(n+1)}
        def rejected(n, misses):
            if bounds[n, misses] < truth:
                return 1
            if n == 8:
                return 0
            # Conditional probabilities may exceed the target in a history-dependent way.
            prob = Fraction(3, 4) if misses % 2 else truth
            return prob*rejected(n+1, misses+1)+(1-prob)*rejected(n+1, misses)
        self.assertGreater(rejected(0, 0), 0)
        self.assertLessEqual(rejected(0, 0), alpha)

    def test_mixed_sampling_rules(self):
        design = plan()
        design["left"] = dict(stake="1", alpha="1/40")
        samples = dict(left=[], right=[observation(7)]*75)
        self.assertEqual(group_audit(design, samples)["advantage_confidence_upper"], "1")
        samples["left"] = [observation(0)]*100+[None]
        result = group_audit(design, samples)
        self.assertEqual(result["left"]["inconclusive"], 1)
        design["left"]["planned"] = 101
        with self.assertRaises(ValueError):
            group_audit(design, samples)


class AtomAuditTest(unittest.TestCase):
    def test_exact_timing_and_early_stop(self):
        from prefix_distance import atom_audit, anytime_upper
        arm = dict(alpha="1/40", stake="1")
        design = dict(histories=[observation(5)], left=arm, right=arm)
        for n in (370, 371):
            rows = [observation(5)]*n
            result = atom_audit(design, dict(left=rows, right=rows))
            upper = Fraction(result["advantage_confidence_upper"])
            self.assertEqual(upper, anytime_upper(n, 0, Fraction(1,40), Fraction(1)))
            self.assertEqual(upper < Fraction(1,100), n == 371)
        other = [observation(6), observation(5, ["reply"]), [], None]
        result = atom_audit(design, dict(left=rows, right=other))
        self.assertEqual(result["advantage_confidence_upper"], "1")
        self.assertEqual(result["right"]["inconclusive"], 1)

    def test_multiple_histories_share_trials_and_budget(self):
        from prefix_distance import atom_audit
        arm = dict(alpha="1/40", planned=100)
        design = dict(histories=[[], observation(None)], left=arm, right=arm)
        samples = dict(left=[[]]*60+[observation(None)]*40, right=[None]*10+[[]]*30+[observation(None)]*60)
        result = atom_audit(design, samples)
        self.assertEqual(result["left"]["alpha_per_history"], "1/80")
        self.assertEqual(result["right"]["hits"], [30,60])
        upper = sum(paired_upper(100, m, Fraction(1,80)) for m in [70,60])-1
        self.assertEqual(Fraction(result["advantage_confidence_upper"]), upper)
        design["histories"].append([])
        with self.assertRaisesRegex(ValueError, "distinct"):
            atom_audit(design, samples)

    def test_online_discovery_uses_only_future_attempts(self):
        from prefix_distance import atom_audit, anytime_upper
        arm = dict(stake="1", alpha="1/40")
        design = dict(discover=True, left=arm, right=arm)
        a, b = observation(5), observation(6)
        samples = dict(left=[a, None, b]+[a]*40, right=[b, a]+[a]*40)
        result = atom_audit(design, samples)
        left, right = (result[s]["discoveries"] for s in ("left", "right"))
        self.assertEqual([(r["subsequent_attempts"], r["hits"]) for r in left], [(42,40),(40,0)])
        self.assertEqual([r["alpha"] for r in right], ["1/80","1/240"])
        upper = max(anytime_upper(42, 2, Fraction(1,80), Fraction(1)),
                    anytime_upper(40, 0, Fraction(1,240), Fraction(1)))
        self.assertEqual(Fraction(result["advantage_confidence_upper"]), upper)
        self.assertEqual(atom_audit(design, dict(left=[[]],right=[[]]))["advantage_confidence_upper"], "1")
        self.assertEqual(atom_audit(design, dict(left=[],right=[None]))["advantage_confidence_upper"], "1")
        design["right"] = dict(alpha="1/40", planned=42)
        with self.assertRaisesRegex(ValueError, "stake"):
            atom_audit(design, samples)

    def test_discovered_history_example(self):
        from prefix_distance import atom_audit
        arm = dict(stake="1", alpha="1/40")
        design = dict(discover=True, left=arm, right=arm)
        for n in (441, 442):
            rows = [observation(11)]*n
            result = atom_audit(design, dict(left=rows, right=rows))
            self.assertEqual(result["confidence_level"], "19/20")
            self.assertEqual(Fraction(result["advantage_confidence_upper"]) < Fraction(1,100), n == 442)


class SparseAuditTest(unittest.TestCase):
    def test_sparse_records_in_both_calculators(self):
        from prefix_distance import atom_audit
        region = plan()["bands"]
        arm = dict(stake="1/2", alpha="1/40")
        a, b = observation(1), observation(9)
        rows = [a]*73+[b,None]
        sparse = dict(attempts_upper=80, retained=[dict(attempt_id=str(i),history=row) for i,row in enumerate(rows)][::-1])
        for run, design in [(group_audit, dict(bands=region)), (atom_audit, dict(histories=[a,b]))]:
            design.update(left=arm,right=arm)
            full = run(design, dict(left=rows+[None]*5,right=rows))
            bounded = run(design, dict(left=sparse,right=rows))
            self.assertEqual(full["advantage_confidence_upper"], bounded["advantage_confidence_upper"])
            self.assertEqual(bounded["left"]["attempts_upper"],80)
            self.assertNotIn("attempts",bounded["left"])
            self.assertEqual(bounded["left"]["retained_inconclusive"],1)
            self.assertEqual(bounded["left"]["retained"],75)

    def test_fixed_budget_can_stop_and_lose_all_misses(self):
        from prefix_distance import atom_audit
        arm = dict(planned=1000, alpha="1/40")
        saved = [dict(attempt_id=str(i), history=[]) for i in range(999)]
        sample = dict(attempts_upper=1000, retained=saved)
        result = atom_audit(dict(histories=[[]],left=arm,right=arm),dict(left=sample,right=sample))
        upper = Fraction(result["advantage_confidence_upper"])
        self.assertEqual(upper,paired_upper(1000,1,Fraction(1,40)))
        self.assertLess(upper,Fraction(1,100))

    def test_invalid_denominators_and_inapplicable_modes(self):
        from prefix_distance import atom_audit
        arm = dict(stake="1", alpha="1/40")
        config = dict(left=arm,right=arm,histories=[[]])
        for upper in (-1, False, 1.5, 0):
            with self.assertRaises(ValueError):
                atom_audit(config, dict(left=dict(attempts_upper=upper,retained=[[]]),right=[]))
        record = dict(attempt_id="launch-1",history=[])
        with self.assertRaisesRegex(ValueError, "distinct"):
            atom_audit(config, dict(left=dict(attempts_upper=3,retained=[record,record]),right=[]))
        samples = dict(left=dict(attempts_upper=0,retained=[]),right=[])
        self.assertEqual(atom_audit(config,samples)["advantage_confidence_upper"],"1")
        with self.assertRaises(ValueError):
            atom_audit(dict(left=arm,right=arm,discover=True),samples)
        with self.assertRaises(ValueError):
            atom_audit(dict(config,left=dict(planned=2,alpha="1/40")),samples)


class EnclosureAuditTest(unittest.TestCase):
    def test_coverage_matches_exhaustive_exact_observations(self):
        from prefix_distance import audit_regions, in_audit_region
        region = plan()["bands"][0]
        for windows in ([(1,3),(3,5),(6,7)], [(0,1),(2,4)], []):
            regions, cap = audit_regions([dict(region,first_tick=w,tick_cap="1/8") for w in map(list,windows)])
            self.assertEqual(cap, Fraction(sum(b-a for a,b in windows),8))
            for lo in range(8):
                for hi in range(lo+1,9):
                    band = dict(rounds=region["rounds"], offsets=[0], first_tick=[lo,hi])
                    expected = all(any(a<=t<b for a,b in windows) for t in range(lo,hi))
                    self.assertEqual(in_audit_region(dict(possible_bands=[band]),regions), expected)

    def test_ambiguous_metadata_and_invalid_evidence(self):
        design = plan()
        possible = dict(rounds=design["bands"][0]["rounds"], offsets=[0], first_tick=[1,5])
        other = copy.deepcopy(possible)
        other["rounds"][0]["private"] = ["different"]
        samples = dict(left=[dict(possible_bands=[possible])]*99+[dict(possible_bands=[possible,other])],
                       right=[observation(7)]*75)
        self.assertEqual(group_audit(design,samples)["left"]["confirmed_hits"],99)
        for bad in ([], [other,dict(possible,first_tick=[2,2])], [dict(possible,tick_cap=1)]):
            samples["left"][0] = dict(possible_bands=bad)
            with self.assertRaises(ValueError):
                group_audit(design,samples)


class ConditionalOverlapTest(unittest.TestCase):
    def test_no_tick_cap_and_identical_reports(self):
        design = plan()
        band = design["bands"][0]
        del band["tick_cap"]
        band["first_tick"] = [0,2]
        row = dict(possible_bands=[band])
        samples = dict(left=[row]*100,right=[row]*75)
        self.assertEqual(group_audit(design,samples)["advantage_confidence_upper"],"1")
        design["conditional_overlap_floor"] = "3/4"
        result = group_audit(design,samples)
        floor = 1-paired_upper(75,0,Fraction(1,40))
        self.assertEqual(Fraction(result["advantage_confidence_upper"]),1-floor*Fraction(3,4))
        design["conditional_overlap_floor"] = "11/10"
        with self.assertRaises(ValueError):
            group_audit(design,samples)

    def test_single_history_has_automatic_overlap(self):
        design = plan()
        band = design["bands"][0]
        del band["tick_cap"]
        band["first_tick"] = [0,1]
        samples = dict(left=[observation(0)]*100,right=[observation(0)]*75)
        result = group_audit(design,samples)
        self.assertEqual(result["conditional_overlap_floor"],"1")
        self.assertEqual(Fraction(result["advantage_confidence_upper"]),paired_upper(75,0,Fraction(1,40)))


class TicketAuditTest(unittest.TestCase):
    @staticmethod
    def mapping(lo,hi,base,end,reply=None):
        return dict(tickets=[lo,hi],first_tick=[base,end],offsets=[0],
                    rounds=[dict(signal=[],public="checkpoint",private=reply or [])])

    def test_overlapping_outputs_and_ticket_dependent_failures(self):
        from prefix_distance import ticket_audit
        # Both nominal laws put 1/2 at tick 0; the remaining half agrees at tick 2.
        left = dict(width=4,rows=[self.mapping(0,2,0,1),self.mapping(2,4,2,3)])
        right = dict(width=4,rows=[self.mapping(0,2,2,3),self.mapping(2,4,0,1)])
        arm = dict(planned=100,alpha="1/40")
        design = dict(tickets=dict(left=left,right=right),left=arm,right=arm)
        samples = {side:[dict(ticket=t%4,history=observation(tick[t%4])) for t in range(100)]
                   for side,tick in [("left",[0,0,2,2]),("right",[2,2,0,0])]}
        samples["left"][0]["history"] = observation(2)  # a nominee of a different ticket
        samples["right"][1]["history"] = observation(2,["different recipient reply"])
        result = ticket_audit(design,samples)
        self.assertEqual(result["nominal_common_mass"],"1")
        self.assertEqual(result["left"]["confirmed_hits"],99)
        self.assertEqual(result["right"]["confirmed_hits"],99)
        self.assertEqual(Fraction(result["advantage_confidence_upper"]),2*paired_upper(100,1,Fraction(1,40)))

    def test_shifted_partial_maps_and_huge_draw(self):
        from prefix_distance import ticket_audit
        n = 2**27
        arm = dict(stake="1",alpha="1/40")
        left = dict(width=n,rows=[self.mapping(0,n,2,2+n)])
        right = dict(width=n,rows=[self.mapping(1,n,4,3+n)])
        design = dict(tickets=dict(left=left,right=right),left=arm,right=arm)
        rows = [None,dict(ticket=0,history=observation(3)),dict(ticket=1,history=observation(4))]
        result = ticket_audit(design,dict(left=[],right=rows))
        self.assertEqual(result["right"]["confirmed_hits"],1)
        self.assertEqual(Fraction(result["nominal_common_mass"]),Fraction(n-2,n))
        self.assertEqual(Fraction(result["right"]["nominated_mass"]),Fraction(n-1,n))
        right["rows"].append(self.mapping(0,2,1,2))
        with self.assertRaisesRegex(ValueError,"multiple histories"):
            ticket_audit(design,dict(left=[],right=[]))

    def test_relative_ticket_laws_can_be_point_masses(self):
        from prefix_distance import ticket_audit
        arm = dict(planned=1000,alpha="1/40")
        m = dict(width=2**27,rows=[self.mapping(100,101,7,8)])
        design = dict(ticket_excess_upper="1/1000",tickets=dict(left=m,right=m),left=arm,right=arm)
        row = dict(ticket=100,history=observation(7))
        rows = [row]*1000
        result = ticket_audit(design,dict(left=rows,right=rows))
        self.assertEqual(Fraction(result["advantage_confidence_upper"]),2*paired_upper(1000,0,Fraction(1,40))+Fraction(1,1000))
        self.assertNotIn("nominal_common_mass",result)
        design.pop("ticket_excess_upper")
        self.assertTrue(ticket_audit(design,dict(left=rows,right=rows))["confidence_region_empty"])

    def test_relative_credit_requires_same_ticket_and_full_nominee(self):
        from prefix_distance import ticket_audit
        arm = dict(stake="1",alpha="1/40")
        left = dict(width=4,rows=[self.mapping(0,4,10,14)])
        right = dict(width=4,rows=[self.mapping(1,3,11,13),self.mapping(3,4,13,14,["private"])])
        design = dict(ticket_excess_upper="0",tickets=dict(left=left,right=right),left=arm,right=arm)
        rows = [dict(ticket=i,history=observation(10+i)) for i in range(4)]
        for side in ("left","right"):
            self.assertEqual(ticket_audit(design,dict(left=rows,right=rows))[side]["confirmed_hits"],2)
        design["ticket_excess_upper"] = "6/5"
        with self.assertRaisesRegex(ValueError,"ticket_excess"):
            ticket_audit(design,dict(left=rows,right=rows))


class PredictionAuditTest(unittest.TestCase):
    def design(self, n=1000):
        # The two maps use disjoint ticket ranges and produce identical predictions.
        one = TicketAuditTest.mapping
        arm = dict(planned=n,alpha="1/40",mismatch_upper="1/1000")
        return dict(predictions=dict(histories=[observation(8)]),
                    tickets=dict(left=dict(width=10,rows=[one(0,5,8,9)]),
                                 right=dict(width=10,rows=[one(5,10,8,9)])),
                    left=arm.copy(),right=arm.copy())

    def test_disjoint_ticket_supports_and_one_aggregate_charge(self):
        from prefix_distance import ticket_audit
        design = self.design()
        rows = dict(left=[dict(ticket=1)]*1000,right=[dict(ticket=9)]*1000)
        result = ticket_audit(design,rows)
        upper = paired_upper(1000,0,Fraction(1,40))+Fraction(1,1000)
        self.assertEqual(Fraction(result["advantage_confidence_upper"]),upper)
        self.assertEqual(result["confidence_level"],"19/20")
        design["predictions"]["histories"].append(observation(7))
        result = ticket_audit(design,rows)
        self.assertEqual(Fraction(result["advantage_confidence_upper"]),paired_upper(1000,0,Fraction(1,80))+Fraction(1,1000))

    def test_global_budget_wins_across_several_histories(self):
        from prefix_distance import ticket_audit
        design = self.design()
        for side in ("left", "right"):
            design["tickets"][side]["rows"] = [TicketAuditTest.mapping(i,i+1,i,i+1) for i in range(4)]
        design["predictions"]["histories"] = [observation(i) for i in range(4)]
        rows = [dict(ticket=i%4) for i in range(1000)]
        result = ticket_audit(design, dict(left=rows, right=rows))
        aggregate = 1 - Fraction(result["prediction_common_mass_floor"]) + Fraction(2,1000)
        self.assertLess(aggregate, 1 - Fraction(result["corrected_common_mass_floor"]))
        self.assertEqual(Fraction(result["advantage_confidence_upper"]), aggregate)

    def test_one_arm_needs_no_ticket_or_error_estimate(self):
        from prefix_distance import ticket_audit
        design = self.design(100)
        design["tickets"]["right"] = None
        del design["right"]["mismatch_upper"]
        rows = dict(left=[dict(ticket=0)]*100, right=[observation(8)]*95 + [None]*5)
        result = ticket_audit(design, rows)
        self.assertEqual(result["right"]["hits"], [95])
        self.assertEqual(result["right"]["mismatch_upper"], "0")
        self.assertEqual(Fraction(result["advantage_confidence_upper"]), paired_upper(100,5,Fraction(1,40)))
        design["right"]["mismatch_upper"] = "0"
        with self.assertRaises(ValueError):
            ticket_audit(design, rows)

    def test_measure_mismatch_with_partial_captures(self):
        from prefix_distance import ticket_audit
        design = self.design(100)
        design["left"] = dict(planned=100,alpha="1/100",check_alpha="1/50")
        rows = dict(left=[dict(ticket=0,history=observation(8))]*95+
                    [None,dict(ticket=0),dict(ticket=0,history=observation(7)),
                     dict(ticket=9),dict(ticket=9)],right=[dict(ticket=5)]*100)
        result = ticket_audit(design,rows)
        self.assertEqual(result["left"]["hits"],[97])
        self.assertEqual(Fraction(result["left"]["mismatch_upper"]),paired_upper(100,3,Fraction(1,50)))
        self.assertEqual(Fraction(result["confidence_level"]),1-Fraction(1,100)-Fraction(1,50)-Fraction(1,40))

    def test_online_discovery_retains_unmapped_attempts(self):
        from prefix_distance import ticket_audit
        design = self.design()
        design["predictions"] = dict(discover=True)
        arm = dict(stake="1",alpha="1/40",mismatch_upper="0")
        design.update(left=arm,right=arm)
        result = ticket_audit(design,dict(left=[dict(ticket=9),dict(ticket=0),dict(ticket=6),dict(ticket=1)],
                                          right=[dict(ticket=6),dict(ticket=7)]))
        first, = result["left"]["discoveries"]
        self.assertEqual((first["discovery_attempt"],first["subsequent_attempts"],first["hits"]),(2,2,1))
        with self.assertRaisesRegex(ValueError,"ticket outside"):
            ticket_audit(design,dict(left=[],right=[dict(ticket=-1)]))

class PrefixAuditTest(unittest.TestCase):
    def test_stop_and_live_credits_use_their_own_unconditional_mass(self):
        from prefix_distance import prefix_audit
        arm = dict(planned=100, alpha="1/40")
        rows = [dict(rounds=[]), dict(rounds=observation(7), continuation_overlap="1/4")]
        design = dict(cut=1, prefixes=rows, left=arm, right=arm)
        left = [[]]*40 + [dict(prefix=observation(7))]*60
        right = [[]]*50 + [observation(7)+observation(9)]*45 + [None]*5
        result = prefix_audit(design, dict(left=left, right=right))
        stop = 1-paired_upper(100,60,Fraction(1,80))
        live = (1-paired_upper(100,55,Fraction(1,80)))/4
        self.assertEqual(list(map(Fraction,result["prefix_credits"])), [stop,live])
        self.assertEqual(Fraction(result["advantage_confidence_upper"]), 1-stop-live)
        left[0] = dict(prefix=[])
        with self.assertRaisesRegex(ValueError, "reach the cut"):
            prefix_audit(design, dict(left=left,right=right))

    def test_equal_prefixes_with_disjoint_continuations_get_no_credit(self):
        from prefix_distance import prefix_audit
        arm = dict(planned=30, alpha="1/40")
        row = dict(rounds=observation(7), continuation_overlap="0")
        design = dict(cut=1, prefixes=[row], left=arm, right=arm)
        samples = dict(left=[observation(7)+observation(9)]*30, right=[observation(7)+observation(10)]*30)
        self.assertEqual(prefix_audit(design,samples)["advantage_confidence_upper"], "1")
        design["prefixes"].append(row)
        with self.assertRaisesRegex(ValueError,"distinct"):
            prefix_audit(design,samples)
