import itertools
import json
from pathlib import Path
import tarfile
import tempfile
import unittest

from check_public_deadlines import check_details
from dispatcher_reads import check as check_reads
from staged_dispatch import check as check_stage, check_closed_source_trace
from writer_retirement import check as check_guard
from pipe_probe_windows import common_effect_schedule, compare, covering_receipt_timer, evaluate_covering_timers, fit_archived_pairs, joint_origin_schedule, observed_close, receipt_timer_fit, phases, release_windows, writer_close_lag


def archived_windows(folder, role):
    with tempfile.TemporaryDirectory() as scratch, tarfile.open(folder/f"{role}.tar.gz") as archive:
        def report(name):
            return json.load(archive.extractfile(f"{role}/session/{name}.json"))
        summary = report("summary")
        payload = summary if role=="genuine" else report("addressed-reference")
        body = payload["answer"].encode()
        event = summary["readiness"]
        reads = check_reads(payload["private_output_reads"],body,event["start_ns"],event["observed_ns"])
        guard = check_guard(summary["writer_retirement"],event["deadline_ns"],reads)
        stage = check_stage(summary["staged_publication"],event["deadline_ns"],reads,
                            guard["acquired_ns"],guard,event)
        supervisor = report("notification-reader")["pid"]
        run = Path(scratch)
        for tid in (supervisor,stage["closed_source_tid"],stage["retirement_tid"]):
            name = f"checkpoint.timer.{tid}"
            (run/name).write_bytes(archive.extractfile(f"{role}/{name}").read())
        check_closed_source_trace(run,supervisor,stage)
        checked = check_details(run,supervisor,stage,guard,reads["cumulative_bytes"],poll_masks=reads["poll_masks"])
        if not checked["duplicated_pipe_guard"]:
            raise ValueError("missing guarded pipe")
        actual = observed_close(stage,guard,reads,checked["recipient_raw_poll_masks"])
        return body, release_windows(stage,actual,event["observed_ns"]), release_windows(stage,actual,event["deadline_ns"])


class PipeWindowTests(unittest.TestCase):
    def test_phase_support_matches_every_ordered_integer_cut(self):
        intervals = tuple(itertools.combinations_with_replacement(range(-1,3),2))
        for publish, close in itertools.product((None,*intervals),intervals):
            stage = dict(bytes=int(publish is not None),publication_bracket_ns=publish,final_writer_close_bracket_ns=close)
            # The replay conservatively leaves each sampled upper endpoint uncertain for one tick.
            writes = (None,) if publish is None else range(publish[0],publish[1]+2)
            cuts = [(p,c) for p in writes for c in range(close[0],close[1]+2) if p is None or p<=c]
            if not cuts:
                with self.assertRaises(ValueError):
                    release_windows(stage,close,0)
                continue
            windows = release_windows(stage,close,0)
            for at, cursor in itertools.product(range(-2,5),(0,1)):
                expected = {(p is not None and p<=at,c<=at) for p,c in cuts if not cursor or (p is not None and p<=at)}
                self.assertEqual(set(phases(windows,at,cursor)),expected)

    def test_joint_schedule_matches_ordered_integer_cuts(self):
        intervals = list(itertools.combinations_with_replacement(range(-1, 2), 2))
        windows = [dict(publish=p, close=c) for p in [None, *intervals] for c in intervals]
        def cuts(w):
            lo, hi = w["close"]
            ps = [None] if w["publish"] is None else range(w["publish"][0], w["publish"][1] + 1)
            return {(p, c) for p in ps for c in range(lo, hi + 1) if p is None or p <= c}
        for left, right in itertools.product(windows, repeat=2):
            shared = cuts(left) & cuts(right)
            witness = common_effect_schedule(left, right)
            if shared:
                self.assertEqual((witness["publish_ns"], witness["close_ns"]), min(shared))
            else:
                self.assertIsNone(witness)

    def test_both_origins_share_the_same_physical_effects(self):
        intervals = list(itertools.combinations_with_replacement(range(-1, 2), 2))
        schedules = []
        for close in intervals:
            for pub in [None, *intervals]:
                if pub and (pub[0] > close[0] or pub[1] > close[1]):
                    continue
                windows = dict(publish=pub, close=close)
                choices = [range(close[0], close[1] + 1)]
                if pub:
                    choices.insert(0, range(pub[0], pub[1] + 1))
                schedules.append((windows, [cuts for cuts in itertools.product(*choices)
                                            if cuts[0] <= cuts[-1]]))
        for (left, ls), (right, rs) in itertools.product(schedules, repeat=2):
            if (left["publish"] is None) != (right["publish"] is None):
                with self.assertRaises(ValueError):
                    joint_origin_schedule(left, right, 0, 0)
                continue
            for shift in range(-3, 4):
                def loss(a, b):
                    return max(max(abs(x-y), abs(x-y-shift)) for x,y in zip(a,b))
                best = min(loss(a,b) for a,b in itertools.product(ls,rs))
                fit = joint_origin_schedule(left, right, shift + 9, 9)
                self.assertEqual(fit["minimum_max_effect_difference_ns"], best)
                rows = fit["cutoff_relative_effects"]
                effects = ("close",) if left["publish"] is None else ("publish", "close")
                a, b = (tuple(rows[k][role] for k in effects) for role in ("genuine_ns", "cover_ns"))
                self.assertIn(a, ls)
                self.assertIn(b, rs)
                self.assertEqual(loss(a,b), best)

    def test_shared_timer_constants_against_enumeration(self):
        windows = list(itertools.combinations_with_replacement(range(-1, 3), 2))
        epochs = [(offset, lo, hi) for offset in (-1, 0, 1) for lo, hi in windows]
        for rows in itertools.product(epochs, repeat=2):
            candidates = [(f,b) for f,b in itertools.product(range(4), repeat=2)
                          if all(lo <= max(f,b+offset) <= hi for offset,lo,hi in rows)]
            fit = receipt_timer_fit(rows)
            self.assertEqual(fit["fits"], bool(candidates))
            if candidates:
                self.assertIn((fit["cutoff_floor_ns"], fit["receipt_delay_ns"]), candidates)
        self.assertIsNone(receipt_timer_fit([]))

    def test_covering_timer_minimizes_all_endpoint_errors(self):
        windows = list(itertools.combinations_with_replacement(range(-2, 3), 2))
        epochs = [(offset, lo, hi) for offset in (-2, 0, 2) for lo, hi in windows]
        for rows in itertools.product(epochs, repeat=2):
            fit = covering_receipt_timer(rows)
            def worst(f, b):
                return max(abs(max(f,o+b)-endpoint) for o,lo,hi in rows for endpoint in (lo,hi))
            optimum = min(worst(f,b) for f,b in itertools.product(range(7), repeat=2))
            self.assertEqual(fit["radius_ns"], optimum)
            self.assertEqual(worst(fit["cutoff_floor_ns"],fit["receipt_delay_ns"]), optimum)
            self.assertGreaterEqual(min(fit["cutoff_floor_ns"],fit["receipt_delay_ns"]), 0)
        self.assertIsNone(covering_receipt_timer([]))
        with self.assertRaises(ValueError):
            covering_receipt_timer([(0, 2, 1)])

    def test_holdout_distinguishes_partial_overlap_from_coverage(self):
        fitted = {"publish": None, "close": {"covering_timer":
            dict(radius_ns=3, cutoff_floor_ns=10, receipt_delay_ns=0)}}
        windows = {"genuine": dict(publish=None, close=[12,15]), "cover": dict(publish=None, close=[20,21])}
        pair = {"receipt_relative_kernel_probes":windows, "cutoff_relative_kernel_probes":windows}
        result = evaluate_covering_timers(fitted, pair)["close"]
        self.assertTrue(result["genuine"]["some_cut_covered"])
        self.assertFalse(result["genuine"]["all_cuts_covered"])
        self.assertEqual(result["genuine"]["farthest_error_ns"], 5)
        self.assertFalse(result["cover"]["some_cut_covered"])
        self.assertEqual(result["cover"]["nearest_error_ns"], 10)

    def test_receipt_aware_timer_on_matched_epochs(self):
        root = Path(__file__).parent
        def reports(family, cases):
            return [json.loads((root/family/case/"pair.json").read_bytes()) for case in cases]
        current = reports("native-gate-fixture", ("admitted", "refused"))
        fitted = fit_archived_pairs(current)
        self.assertTrue(fitted["publish"]["fits"] and fitted["close"]["fits"])
        self.assertEqual(fitted["publish"]["predicted_after_cutoff_ns"], [500998519, 500539868])
        self.assertEqual(fitted["close"]["predicted_after_cutoff_ns"],
                         [1001016162, 1000557511, 1001467818, 1000883750])
        self.assertEqual(fitted["publish"]["covering_timer"]["radius_ns"], 279796)
        self.assertEqual(fitted["close"]["covering_timer"]["radius_ns"], 1406679)
        for key in ("cutoff_floor_ns", "receipt_delay_ns"):
            self.assertLessEqual(fitted["publish"]["covering_timer"][key], fitted["close"]["covering_timer"][key])
        for pair in current:
            for arms in evaluate_covering_timers(fitted, pair).values():
                for row in arms.values():
                    self.assertTrue(row["all_cuts_covered"])
        older = reports("common-refusal-pair-fixture", ("admitted", "refused", "presealed-admitted"))
        combined = fit_archived_pairs(current + older)
        self.assertTrue(combined["close"]["fits"])
        self.assertFalse(combined["publish"]["fits"])
        self.assertEqual(combined["publish"]["largest_lower_endpoint_shortfall_ns"], 61715)
        current[0]["receipt_relative_kernel_probes"]["genuine"]["publish"][0] += 1
        with self.assertRaises(ValueError):
            fit_archived_pairs(current)

    def test_additional_writer_references_can_outlive_both_closes(self):
        stage = dict(writer_close_begin_ns=10,writer_close_end_ns=12)
        guard = dict(begin_ns=14,end_ns=16)
        reads = dict(read_return_ns=[30,50],read_start_ns=[27,47],select_start_ns=[24,35])
        self.assertEqual(observed_close(stage,guard,reads,[1,16]),[24,47])
        self.assertEqual(observed_close(stage,guard,reads,[1,None]),[24,50])
        self.assertEqual(writer_close_lag(stage,guard,observed_close(stage,guard,reads,[1,16])),
                         {"after_guard_ns": [7,34], "after_both_enrolled_ns": [7,34]})

    def test_writer_close_lag_matches_all_ordered_integer_cuts(self):
        intervals = tuple(itertools.combinations_with_replacement(range(4),2))
        for stage, guard, final in itertools.product(intervals, repeat=3):
            stage_report = dict(writer_close_begin_ns=stage[0], writer_close_end_ns=stage[1])
            guard_report = dict(begin_ns=guard[0], end_ns=guard[1])
            # observed_close also applies the lower bounds of both close calls.
            final = max(final[0], stage[0], guard[0]), final[1]
            if final[0] > final[1]:
                with self.assertRaises(ValueError):
                    writer_close_lag(stage_report, guard_report, final)
                continue
            triples = [(s,g,f) for s,g,f in itertools.product(
                *(range(lo,hi+2) for lo,hi in (stage,guard,final))) if max(s,g)<=f]
            lag = writer_close_lag(stage_report, guard_report, final)
            for key, values in (("after_guard_ns", {f-g for s,g,f in triples}),
                                ("after_both_enrolled_ns", {f-max(s,g) for s,g,f in triples})):
                lo, hi = lag[key]
                self.assertEqual(set(range(lo,hi+1)), values)

    def test_surviving_stage_can_explain_guard_lag(self):
        stage = dict(writer_close_begin_ns=20, writer_close_end_ns=24)
        guard = dict(begin_ns=2, end_ns=5)
        self.assertEqual(writer_close_lag(stage,guard,[20,24]),
                         {"after_guard_ns": [14,23], "after_both_enrolled_ns": [0,5]})

    def test_unread_bytes_and_eof_have_distinct_windows(self):
        left = dict(publish=[10,12],close=[15,18])
        right = dict(publish=[20,22],close=[25,28])
        result = compare(left,right,b"x")
        fresh, drained = result["before_first_read"], result["after_drain"]
        self.assertEqual(fresh["count"],dict(possible_ns=[[10,22]],certain_ns=[[12,20]]))
        self.assertEqual(fresh["poll"],dict(possible_ns=[[10,28]],certain_ns=[[12,25]]))
        self.assertEqual(fresh["read_one"],fresh["count"])
        self.assertEqual(drained["count"],dict(possible_ns=[],certain_ns=[]))
        self.assertEqual(drained["read_one"],dict(possible_ns=[[20,28]],certain_ns=[[20,25]]))
        self.assertEqual(drained["poll"],drained["read_one"])
        for pipe in (left,right):
            pipe["publish"] = None
        result = compare(left,right,b"")
        self.assertEqual(result["before_first_read"],result["after_drain"])
        self.assertEqual(result["before_first_read"]["read_one"],dict(possible_ns=[[15,28]],certain_ns=[[18,25]]))

    def test_archived_admission_and_refusal_windows(self):
        witnesses = {
            "request-release-samples-fixture": (501136069, 1000465417),
            "guard-pipe-refused-fixture": (None, 1000477473),
            "combined-publication-timer-fixture": (500538817, 1000478350),
        }
        for fixture, (publish, close) in witnesses.items():
            folder = Path(__file__).parent/fixture
            arms = []
            bodies = []
            cutoff_arms = []
            for role in ("genuine","cover"):
                body, receipt_window, cutoff_window = archived_windows(folder, role)
                bodies.append(body)
                arms.append(receipt_window)
                cutoff_arms.append(cutoff_window)
            self.assertEqual(*bodies)
            if fixture != "combined-publication-timer-fixture":
                self.assertEqual(compare(*arms,bodies[0]),json.loads((folder/"kernel-probes.json").read_bytes()))
            self.assertIsNone(common_effect_schedule(*arms))
            self.assertEqual(common_effect_schedule(*cutoff_arms), dict(publish_ns=publish, close_ns=close))
            cutoff = compare(*cutoff_arms, bodies[0])
            for cursor in ("before_first_read", "after_drain"):
                for probe in cutoff[cursor].values():
                    self.assertEqual(probe["certain_ns"], [])
            if fixture == "combined-publication-timer-fixture":
                signed = json.loads((folder / "clock-windows.json").read_bytes())
                for origin, bounds in (("receipt", arms), ("cutoff", cutoff_arms)):
                    report = compare(*bounds, bodies[0])
                    report["common_effect_schedule"] = common_effect_schedule(*bounds)
                    self.assertEqual(signed[origin + "_relative_kernel_probes"], report)
