import hashlib
import json
from pathlib import Path
import tarfile
import unittest

from canonical_candidate_replay import request_release_timing
from dispatcher_trace import check_decision_observations, check_release_observations
from test_request_release_samples_fixture import checkpoint_result, packets, read_frames, replay


def decision_bounds(fixture):
    with tarfile.open(fixture / "cover.tar.gz") as archive:
        def read(name):
            return archive.extractfile(f"cover/{name}").read()

        def session(name):
            return json.loads(read(f"session/{name}.json"))

        summary = session("summary")
        owner = session("candidate-owner")
        timer = session("timer-entry")
        origin = checkpoint_result(summary, addressed=True, dispatcher_clients=(summary["client_sha256"],))["start_ns"]
        trace = replay(session("socket-returns"), packets(read_frames(read("session/public-frames.bin"))))
        target = timer["request_release_samples"]["entry"]["target_ns"]
        raw = read(f"checkpoint.timer.{timer['client_pid']}").decode().splitlines()
        sleep = check_release_observations(raw, timer["request_release_samples"], target, timer["seen_ns"])
        observed = timer["owner_decision_read_samples"]
        auth = target - 1_000_000_000
        stamps = check_decision_observations(raw, observed, auth, sleep["entry"])
        bounds = request_release_timing(trace, summary.get("request_trace_origin_ns", origin), target,
                                        timer_seen=timer["seen_ns"], samples=sleep, decision_read=stamps,
                                        owner_before_send=owner["prompt_reply_start_ns"],
                                        owner_reply=(owner["prompt_query_ns"], owner["prompt_decision_ns"]))
        return bounds, (raw, observed, auth, sleep["entry"])


class OwnerDecisionReadFixtureTest(unittest.TestCase):
    def test_admitted_and_refused_cover_bounds(self):
        root = Path(__file__).resolve().parent / "owner-decision-read-fixture"
        modules = []
        for case, bit in (("admitted", 1), ("refused", 0)):
            with self.subTest(case=case):
                fixture = root / case
                signed = json.loads((fixture / "cover.json").read_bytes())
                provenance = json.loads((fixture / "cover-supervisor.json").read_bytes())
                modules.append(signed["signed_module"])
                self.assertEqual(provenance["archive_sha256"], hashlib.sha256((fixture / "cover.tar.gz").read_bytes()).hexdigest())
                self.assertEqual((signed["readiness"], signed["closed_source_reads"]), (bit, [3 * bit, 0]))
                bounds, (raw, observed, auth, release) = decision_bounds(fixture)
                self.assertEqual(bounds, signed["request_release_timing"])
                for field in ("entry", "return"):
                    for key in ("fd", "address", "length"):
                        corrupt = {**observed, field: {**observed[field], key: observed[field][key] + 1}}
                        with self.assertRaises(ValueError):
                            check_decision_observations(raw, corrupt, auth, release)
        self.assertEqual(len(set(modules)), 2)
