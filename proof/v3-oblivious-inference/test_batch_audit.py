from collections import Counter
from itertools import product
from math import comb
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

from audit_campaign import assigned_probe, evaluate, initialize, reserve
from prefix_distance import batch_audit


def history(tick):
    return [dict(signal=[], public=dict(observation="read", tick=tick), private=["A"])]


def design(n, nl, nr):
    return dict(batch_alpha="1/20", left=dict(planned=n*nl, batch_size=nl),
                right=dict(planned=n*nr, batch_size=nr))


class BatchAuditTest(unittest.TestCase):
    def test_unpaired_unequal_and_missing(self):
        a, b = history(7), history(8)
        out = batch_audit(design(1, 3, 2), dict(left=[a, b, None], right=[b, a]))
        self.assertEqual(out["batch_overlap"], ["2/3"])
        self.assertEqual(out["advantage_confidence_upper"], "1")

    def test_exact_inversion_and_dependence_within_batch(self):
        a, b = history(7), history(8)
        samples = dict(left=[a, b]*32, right=[b, a]*32)
        out = batch_audit(design(32, 2, 2), samples)
        upper = Fraction(out["advantage_confidence_upper"])
        self.assertTrue((2-upper)**32 <= Fraction(2**32, 20) < (2-upper+Fraction(1, 2**32))**32)
        self.assertEqual(batch_audit(design(1, 64, 64), samples)["advantage_confidence_upper"], "1")

    def test_sparse_campaign_preserves_slot_numbers(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            campaign = root/"audit"
            initialize(campaign, design(2, 1, 1))
            evidence = {}
            for role in ("genuine", "cover"):
                ids = [reserve(campaign, role, root/f"{role}{i}") for i in range(2)]
                evidence[ids[1 if role == "cover" else 0]] = history(42)
            out = evaluate(campaign, evidence)
            self.assertEqual(out["batch_overlap"], ["0", "0"])

    def test_coverage_with_perfect_dependence_inside_batches(self):
        # All slots on the right share one fair bit per batch. The reader's
        # population advantage is 1/2, whatever the number of slots.
        a, b = history(1), history(2)
        plan = dict(design(8, 3, 4), batch_alpha="1/4")
        rejected = 0
        for hits in range(9):
            out = batch_audit(plan, dict(left=[a]*24, right=[a]*(4*hits)+[b]*(4*(8-hits))))
            if Fraction(out["advantage_confidence_upper"]) < Fraction(1, 2):
                rejected += comb(8, hits)
        self.assertGreater(rejected, 0)
        self.assertLessEqual(Fraction(rejected, 2**8), Fraction(1, 4))

    def test_average_gap_slack_preserves_fixed_endpoint(self):
        a, b = history(7), history(8)
        # A balanced schedule with half identical and half disjoint laws.
        # Its deployed target is the equal mixture of those two strata.
        n = 32
        samples = dict(left=[a]*n, right=[a]*(n//2)+[b]*(n//2))
        base = batch_audit(design(n, 1, 1), samples)
        upper = Fraction(base["advantage_confidence_upper"])
        self.assertGreaterEqual(upper, Fraction(1, 2))
        for slack in ("0", "1/20", "1"):
            out = batch_audit(dict(design(n, 1, 1), average_gap_slack=slack), samples)
            self.assertEqual(Fraction(out["advantage_confidence_upper"]), min(1, upper+Fraction(slack)))
            self.assertEqual(out["average_gap_slack"], slack)
        for slack in (-1, "1.01", "-1/2"):
            with self.assertRaises(ValueError):
                batch_audit(dict(design(n, 1, 1), average_gap_slack=slack), samples)

    def test_unconditional_balance_can_give_false_confidence(self):
        # One fair draw determines the right arm for the entire campaign.
        # The marginal gap is 1/2, but one branch yields a much smaller upper.
        plan = design(32, 1, 1)
        a, b = history(7), history(8)
        bounds = [Fraction(batch_audit(plan, dict(left=[a]*32, right=[row]*32))
                           ["advantage_confidence_upper"]) for row in (a, b)]
        self.assertLess(bounds[0], Fraction(1, 2))
        self.assertEqual(bounds[1], 1)

    def test_reader_may_choose_probe_after_seeing_reply(self):
        def row(signal, value):
            return dict(signal=signal, public=dict(observation=value, tick=1), private=[])

        # Each fixed continuation is covered on half the captures. A reader
        # can choose the uncovered continuation after either first reply.
        logs = [[row("poll", 0), row("count", 1)], [row("poll", 1), row("read", 1)]]
        samples = dict(left=logs, right=logs)
        probes = [["poll", "count"], ["poll", "read"]]
        for seq in probes:
            self.assertEqual(batch_audit(dict(design(1, 2, 2), probe_sequences=[seq]), samples)["batch_overlap"],
                             ["1/2"])
        self.assertEqual(batch_audit(dict(design(1, 2, 2), probe_sequences=probes), samples)["batch_overlap"],
                         ["0"])

    def test_batch_minimum_matches_exhaustive_adaptive_replay(self):
        def event(signal, tick):
            return dict(signal=signal, public=dict(observation="ok", tick=tick), private=[])
        logs = [[event("poll", t), event(q, u)] for t, q, u in product((0, 1), ("count", "read"), (1, 2))]
        left, right = logs + [logs[0]], logs + [logs[-1], None]
        plan = dict(design(1, len(left), len(right)), probe_sequences=[["poll", "count"], ["poll", "read"]])
        actual = batch_audit(plan, dict(left=left, right=right))["batch_overlap"][0]
        def decisions(arm, actions):
            counts = Counter()
            for log in arm:
                if log is None:
                    continue
                if actions is None:
                    counts[()] += 1
                    continue
                tick = log[0]["public"]["tick"]
                action = actions[tick]
                if action is None:
                    counts[(tick,)] += 1
                elif action == log[1]["signal"]:
                    counts[(tick, action, log[1]["public"]["tick"])] += 1
            return counts
        scores = []
        for actions in [None, *product((None, "count", "read"), repeat=2)]:
            a, b = decisions(left, actions), decisions(right, actions)
            scores.append(sum(min(Fraction(a[h],len(left)), Fraction(b[h],len(right))) for h in a.keys() & b.keys()))
        self.assertEqual(Fraction(actual), min(scores))

    def test_stopping_preserves_observed_ticks_only(self):
        def trace(first, later):
            return history(first)+history(later)
        samples = dict(left=[trace(None, 7), trace(4, 7)], right=[trace(None, 8), trace(5, 8)])
        # First signal is [] in all records. Only the two timestamp-free
        # first replies match. Later ticks are outside this reader's view.
        plan = dict(design(1, 2, 2), probe_sequences=[[[]]])
        self.assertEqual(batch_audit(plan, samples)["batch_overlap"], ["1/2"])
        self.assertEqual(batch_audit(dict(plan, probe_sequences=[[]]), samples)["batch_overlap"], ["1"])
        self.assertEqual(batch_audit(dict(plan, probe_sequences=[[[], [], []]]), samples)["batch_overlap"], ["0"])
        self.assertEqual(batch_audit(dict(plan, probe_sequences=[[True]]), samples)["batch_overlap"], ["0"])
        with self.assertRaisesRegex(ValueError, "probe_sequences"):
            batch_audit(dict(plan, probe_sequences=[]), samples)

    def test_assigned_root_denominators_and_noncompliance(self):
        def row(signal):
            return [dict(signal=signal, public=dict(tick=3, observation="ok"), private=[])]

        plan = dict(design(1, 3, 4), probe_sequences=[["read"], ["poll"]])
        plan["left"]["first_probes"] = ["read", "poll", "poll"]
        plan["right"]["first_probes"] = ["poll", "read", "read", "poll"]
        samples = dict(left=[row("read"), row("poll"), row("poll")],
                       right=[row("poll"), row("read"), row("read"), row("poll")])
        self.assertEqual(batch_audit(plan, samples)["batch_overlap"], ["1"])
        samples["right"][1] = row("poll")  # Wrong action stays in its assigned stratum.
        samples["left"][1] = None
        self.assertEqual(batch_audit(plan, samples)["batch_overlap"], ["1/2"])
        plan["left"]["first_probes"] = ["poll"]*3
        self.assertEqual(batch_audit(plan, samples)["batch_overlap"], ["0"])
        del plan["right"]["first_probes"]
        with self.assertRaisesRegex(ValueError, "assignment"):
            batch_audit(plan, samples)

    def test_balanced_assignment_preserves_slot_average(self):
        from itertools import combinations
        latent = (1, 0, 1, 1, 0)
        means = [Fraction(sum(latent[i] for i in selected), 2) for selected in combinations(range(5), 2)]
        self.assertEqual(sum(means)/len(means), Fraction(sum(latent), 5))
        # Choosing only confirmed successes breaks the marginal inclusion premise.
        self.assertGreater(max(means), Fraction(sum(latent), 5))

    def test_shuffled_campaign_uses_persisted_assignments(self):
        plan = dict(design(2, 2, 2), probe_sequences=[["poll"], ["count"]])
        for side in ("left", "right"):
            plan[side]["first_probes"] = ["count", "poll"]*2
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            campaign = root/"campaign"
            initialize(campaign, plan, shuffle_first_probes=True)
            captures = {}
            for role in ("genuine", "cover"):
                signals = []
                for i in range(4):
                    folder = root/f"{role}{i}"
                    key = reserve(campaign, role, folder)
                    q = assigned_probe(campaign, folder)
                    signals.append(q)
                    captures[key] = [dict(signal=q, public=dict(tick=1, observation=1), private=[])]
                self.assertEqual(sorted(signals[:2]), ["count", "poll"])
                self.assertEqual(sorted(signals[2:]), ["count", "poll"])
            self.assertEqual(evaluate(campaign, captures)["batch_overlap"], ["1", "1"])

    def test_biased_assignment_credit_has_the_population_ceiling(self):
        plan = dict(design(1, 2, 2), probe_sequences=[["count"], ["poll"]])
        caps = [dict(probe="count", upper=["3/4", "1/4"]),
                dict(probe="poll", upper=["1/4", "3/4"])]
        weighted = unweighted = Fraction(0)
        for assignment, probability in [(("count", "poll"), Fraction(3,4)), (("poll", "count"), Fraction(1,4))]:
            samples = {}
            for side in ("left", "right"):
                plan[side].update(first_probes=list(assignment), first_probe_caps=caps)
                samples[side] = [
                    [dict(signal=q, public=dict(observation="ok", tick=1),
                          private=[int(side=="right" and q=="count" and slot==1)])]
                    for slot, q in enumerate(assignment)]
            result = batch_audit(plan, samples)
            weighted += probability*Fraction(result["batch_overlap"][0])
            # With all replies matching, even a rare draw contributes at most one.
            same = batch_audit(plan, dict(left=samples["left"], right=samples["left"]))
            self.assertLessEqual(Fraction(same["batch_overlap"][0]), 1)
            for side in samples:
                del plan[side]["first_probe_caps"]
            unweighted += probability*Fraction(batch_audit(plan, samples)["batch_overlap"][0])
        self.assertEqual(weighted, Fraction(1, 2))
        self.assertEqual(unweighted, Fraction(3, 4))

    def test_unspecified_inclusion_and_missing_capture(self):
        plan = dict(design(1, 4, 4), probe_sequences=[["count"], ["poll"]])
        signals = ["poll", "count", "count", "count"]
        for arm in ("left", "right"):
            plan[arm].update(first_probes=signals, first_probe_caps=[])
        rows = [[dict(signal=q, public=dict(observation="ok", tick=1), private=[])] for q in signals]
        self.assertEqual(batch_audit(plan, dict(left=rows, right=rows))["batch_overlap"], ["1/4"])
        for arm in ("left", "right"):
            plan[arm]["first_probe_caps"] = [dict(probe="count", upper="1/2"), dict(probe="poll", upper="1/2")]
        # The realized count allocation can exceed its expectation.
        self.assertEqual(batch_audit(plan, dict(left=rows, right=rows))["batch_overlap"], ["1/2"])
        self.assertEqual(batch_audit(plan, dict(left=rows, right=[None]+rows[1:]))["batch_overlap"], ["0"])
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(ValueError, "uniform shuffle"):
                initialize(Path(tmp)/"campaign", plan, shuffle_first_probes=True)
        plan["left"]["first_probe_caps"] = [dict(probe="poll", upper="0")]
        with self.assertRaisesRegex(ValueError, "zero declared"):
            batch_audit(plan, dict(left=rows, right=rows))

    def test_conditional_continuation_cap_covers_both_adaptive_choices(self):
        def row(signal, tick):
            return dict(signal=signal, public=dict(tick=tick, observation="ok"), private=[])
        branches = ["read", "poll"]
        plan = dict(design(1, 4, 4), probe_sequences=[["count", q] for q in branches])
        logs = [[row("count", t), row(q, t+1)] for t, q in product((0, 1), branches)]
        samples = dict(left=logs, right=logs)
        self.assertEqual(batch_audit(plan, samples)["batch_overlap"], ["1/2"])
        for arm in ("left", "right"):
            plan[arm]["probe_step_caps"] = [dict(prefix=["count", q], upper="1/2") for q in branches]
        self.assertEqual(batch_audit(plan, samples)["batch_overlap"], ["1"])
        # Disagreement at an earlier exact tick still limits a stopping reader.
        other = [[row("count", 9)]+log[1:] if log[0]["public"]["tick"] else log for log in logs]
        self.assertEqual(batch_audit(plan, dict(left=logs, right=other))["batch_overlap"], ["1/2"])
        plan["left"]["probe_step_caps"][0]["upper"] = "0"
        with self.assertRaisesRegex(ValueError, "zero-probability"):
            batch_audit(plan, samples)

    def test_joint_cap_then_conditional_step(self):
        def log(*actions):
            return [dict(signal=q, public=dict(tick=i, observation="ok"), private=[])
                    for i, q in enumerate(actions)]
        path = ["count", "poll", "read"]
        plan = dict(design(1, 4, 4), probe_sequences=[path])
        logs = [log(*path), log("count", "poll", "other"), log("count", "other"), log("count", "other")]
        for side in ("left", "right"):
            plan[side]["probe_step_caps"] = [
                dict(prefix=path[:2], joint_upper="1/2"),
                dict(prefix=path, upper="1/2", joint_upper="1/2"),
            ]
        self.assertEqual(batch_audit(plan, dict(left=logs, right=logs))["batch_overlap"], ["1"])

    def test_reused_assignment_coin_cannot_be_charged_twice(self):
        def row(q, value):
            return dict(signal=q, public=dict(tick=1, observation="ok"), private=[value])
        plan = dict(design(1, 4, 4), probe_sequences=[["count", "poll"]])
        # Two slots follow the target and two take a different first action.
        # Whenever the first action matches, the second is always poll.
        left = [[row("count",0), row("poll",0)]]*2+[[row("read",0)]]*2
        right = [left[0], [row("count",0), row("poll",1)], *left[2:]]
        samples = dict(left=left, right=right)
        for side in samples:
            plan[side]["probe_step_caps"] = [dict(prefix=["count"],upper="1/2")]
        self.assertEqual(batch_audit(plan, samples)["batch_overlap"], ["1/2"])
        # One coin selects the entire script. Its joint cap at the second
        # step equals the first-step cap and remains valid for both steps.
        for side in samples:
            plan[side]["probe_step_caps"].append(dict(prefix=["count","poll"],joint_upper="1/2"))
        self.assertEqual(batch_audit(plan, samples)["batch_overlap"], ["1/2"])
        for side in samples:
            del plan[side]["probe_step_caps"][0]
        self.assertEqual(batch_audit(plan, samples)["batch_overlap"], ["1/2"])
        for side in samples:
            plan[side]["probe_step_caps"] = [dict(prefix=["count"],upper="1/2")]
        # Substituting the unconditional poll frequency for its conditional
        # probability overcredits the same slot and illustrates the premise.
        for side in samples:
            plan[side]["probe_step_caps"].append(dict(prefix=["count","poll"],upper="1/2"))
        self.assertEqual(batch_audit(plan, samples)["batch_overlap"], ["1"])

    def test_wrong_batch_shapes(self):
        for plan, samples in [
            (design(2, 1, 1), dict(left=[[]], right=[[], []])),
            (dict(design(1, 1, 1), right=dict(planned=2, batch_size=1)), dict(left=[[]], right=[[], []])),
        ]:
            with self.assertRaises(ValueError):
                batch_audit(plan, samples)
