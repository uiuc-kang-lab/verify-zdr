import json
from pathlib import Path
import sys
import tarfile
import unittest

from canonical_candidate_replay import request_release_timing
from dispatcher_trace import check_release_observations
from replay_session import checkpoint_result, packets, read_frames

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parents[1] / "tee" / "release"))
from observer_tcp_returns import replay


def timing(fixture, role):
    with tarfile.open(fixture / f"{role}.tar.gz") as archive:
        def data(name):
            return archive.extractfile(f"{role}/{name}").read()

        def report(name):
            return json.loads(data(f"session/{name}.json"))

        summary = report("summary")
        event = checkpoint_result(summary, addressed=role == "cover", dispatcher_clients=(summary["client_sha256"],))
        trace = replay(report("socket-returns"), packets(read_frames(data("session/public-frames.bin"))))
        timer = report("timer-entry")
        observations = timer["request_release_samples"]
        target = observations["entry"]["target_ns"]
        raw = data(f"checkpoint.timer.{timer['client_pid']}").decode().splitlines()
        stamps = check_release_observations(raw, observations, target, timer["seen_ns"])
        owner = report("candidate-owner")["prompt_reply_start_ns"] if role == "cover" else None
        result = request_release_timing(trace, summary.get("request_trace_origin_ns", event["start_ns"]), target,
                                        timer_seen=timer["seen_ns"], samples=stamps, owner_before_send=owner)
        return result, (raw, observations, target, timer["seen_ns"])


class RequestReleaseSamplesFixtureTest(unittest.TestCase):
    def test_samples_bound_each_admitted_role(self):
        fixture = ROOT / "request-release-samples-fixture"
        signed = json.loads((fixture / "pair.json").read_bytes())
        self.assertTrue(signed["same_observed_outcome"])
        self.assertEqual(signed["closed_source_reads"], {"genuine": [3, 0], "cover": [3, 0]})
        for role in ("genuine", "cover"):
            with self.subTest(role=role):
                observed, (raw, samples, target, timer_seen) = timing(fixture, role)
                self.assertEqual(observed, signed["request_release_timing"][role])
                for field in ("entry", "return"):
                    altered = {**samples, field: {**samples[field], "length": samples[field]["length"] - 1}}
                    with self.assertRaises(ValueError):
                        check_release_observations(raw, altered, target, timer_seen)
        self.assertIn("owner_before_send_relative_to_target_ns", signed["request_release_timing"]["cover"])
