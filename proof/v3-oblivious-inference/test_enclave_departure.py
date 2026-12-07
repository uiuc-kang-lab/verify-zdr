import copy
import unittest

from enclave_departure import INTERVAL_NS, WATCH_NS, observe, readiness_and_absence, replay


class DepartureTests(unittest.TestCase):
    def capture(self, lists, start=10):
        now = start
        def clock():
            nonlocal now
            now += 1
            return now
        def sleep(seconds):
            nonlocal now
            now += round(seconds * 1_000_000_000)
        def rows(ids):
            return [{"EnclaveID": i} for i in ids]
        inventory = iter(lists)
        observation = observe(lambda: rows(next(inventory)), "epoch", 0, clock, sleep)
        return dict(launch={"EnclaveID": "epoch"}, running=rows(["epoch"]),
                    departure_launch_ns=0, departure_running_query_ns=[1, 2],
                    departure_observation=observation, state_after_request=[])

    def test_bracket_and_different_enclave(self):
        report = self.capture([["epoch"], ["other"]])
        result = replay(report, 300)
        self.assertEqual(result["outcome"], "absent_before_cleanup")
        self.assertEqual(result["last_presence_lower_ns_from_launch"], 11)
        self.assertEqual(result["first_absence_upper_ns_from_launch"], 14 + INTERVAL_NS)
        self.assertEqual(replay(self.capture([[]]), 300)["last_presence_lower_ns_from_launch"], 1)

    def test_still_present_and_inflight_query(self):
        report = self.capture([["epoch"]], WATCH_NS - 1)
        self.assertIsNone(replay(report, 300)["first_absence_upper_ns_from_launch"])
        self.assertEqual(replay(report, 300)["outcome"], "present_at_final_query")

    def test_equal_rate_slack_at_the_enrolled_boundary(self):
        target = 300_000_000_000
        for upper, slack in ((target-1, 1), (target, 0), (target+1, 0)):
            result = replay(self.capture([[]], upper-2), 300)
            self.assertEqual(result["minimum_guest_clock_slack_ns_at_equal_rates"], slack)
        self.assertIsNone(replay(self.capture([["epoch"]], WATCH_NS), 300)
                          ["minimum_guest_clock_slack_ns_at_equal_rates"])

    def test_joint_projection_uses_query_completion_and_handles_censoring(self):
        report = replay(self.capture([[]], 100), 300)
        for cutoff, expected in ((101, False), (102, True), (103, True)):
            projected = readiness_and_absence(0, report, cutoff)
            self.assertIs(projected["absence_reported_by_threshold"], expected)
            self.assertIs(projected["ready"], False)
        present = replay(self.capture([["epoch"]], WATCH_NS), 300)
        self.assertEqual(readiness_and_absence(1, present, WATCH_NS),
                         {"ready": True, "absence_reported_by_threshold": False})
        self.assertIsNone(readiness_and_absence(1, present, WATCH_NS+3)["absence_reported_by_threshold"])

    def test_observer_session_must_fit_between_inventory_calls(self):
        report = self.capture([[]], 100)
        # Host window [2,101]. Exercise both signs of the clock offset.
        for origin in (0, 9_000_000_000):
            replay(report, 300, session_window=(origin, origin+99))
            with self.assertRaisesRegex(ValueError, "cannot contain"):
                replay(report, 300, session_window=(origin, origin+100))
        with self.assertRaises(ValueError):
            replay(report, 300, session_window=(100, 99))
        # Only time BEFORE the first call is available, even on a long query.
        report["departure_observation"]["samples"][0][1] += 1_000_000
        with self.assertRaises(ValueError):
            replay(report, 300, session_window=(0, 100))

    def test_early_absence_at_210_second_checkpoint(self):
        from staged_dispatch import PUBLICATION_AFTER_CUTOFF_NS
        horizon = 300_000_000_000
        span = 210_000_000_000 + PUBLICATION_AFTER_CUTOFF_NS
        report = self.capture([[]])
        # A query may start and finish in one sampled clock tick.
        report["departure_observation"]["samples"] = [[horizon, horizon, []]]
        report["departure_running_query_ns"] = [1, horizon - span]
        checked = replay(report, 300, session_window=(7, 7 + span))
        self.assertTrue(readiness_and_absence(1, checked, horizon)["absence_reported_by_threshold"])
        report["departure_running_query_ns"][1] += 1
        with self.assertRaisesRegex(ValueError, "cannot contain"):
            replay(report, 300, session_window=(7, 7 + span))

    def test_invalid_or_truncated_records(self):
        good = self.capture([["epoch"], []])
        for mutate in (lambda r: r["departure_observation"].update(id="other"),
                       lambda r: r["departure_observation"]["samples"].pop(),
                       lambda r: r["departure_observation"]["samples"][0][2].clear(),
                       lambda r: r["departure_observation"]["samples"][1].__setitem__(0, 13),
                       lambda r: r.update(state_after_request=[{"EnclaveID": "epoch"}])):
            report = copy.deepcopy(good)
            mutate(report)
            with self.assertRaises(ValueError):
                replay(report, 300)
        with self.assertRaises(ValueError):
            self.capture([["epoch", "epoch"]])
