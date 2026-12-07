"""Controls for the archived client request-thread exit observation."""
import json
from copy import deepcopy
from pathlib import Path
import unittest

from placed_notification_capture import observed_registration, request_worker_exit_bound
from trusted_mailbox_epoch import EARLY_CUTOFF_CLIENT, PRELOADED_CLIENT


class WorkerExitTest(unittest.TestCase):
    def test_pinned_samples(self):
        root = Path(__file__).resolve().parent
        for prefix in ("preloaded-input","early-cutoff","public-launch","receiver-owner","fixed-report","sampled-clock"):
            for role in ("cover","genuine"):
                with self.subTest(prefix=prefix,role=role):
                    folder = root / f"{prefix}-accepted-{role}-fixture"
                    def load(name):
                        return json.loads((folder / (name+".json")).read_bytes())
                    placement, late, trace = load("placement"),load("release-placement"),load("transport")
                    pin = PRELOADED_CLIENT if prefix=="preloaded-input" else EARLY_CUTOFF_CLIENT
                    end = request_worker_exit_bound(placement,late,trace,pin)
                    self.assertEqual(end,late["end_ns"])
                    self.assertLess(end,load("owner" if role=="cover" else "summary")["deadline_ns"])

                    report,grant = load("summary" if role=="genuine" else "owner"),load("relay-grant")
                    interval = observed_registration(report,placement,trace,grant,pin,end,role=role)
                    self.assertEqual(interval,(grant["host"][-1]["at_ns"],end))
                    self.assertEqual(observed_registration(report,placement,trace,grant,pin,None,role=role),
                                     (interval[0],report["deadline_ns"]-1))
                    zero = dict(report,notification="00",receiver=dict(report["receiver"],byte="00"))
                    self.assertIsNone(observed_registration(zero,placement,trace,grant,pin,end,role=role))
                    foreign = dict(report,receiver=dict(report["receiver"],pid=report["client_pid"]+1))
                    with self.assertRaises(ValueError):
                        observed_registration(foreign,placement,trace,grant,pin,end,role=role)
                    with self.assertRaises(ValueError):
                        observed_registration(report,placement,trace,grant,pin,interval[0]-1,role=role)


                    # An exited inference subprocess does not identify the client thread.
                    active = placement["samples"][1]["tasks"]["client"]
                    worker, = (t for t in active["threads"] if t["tid"]!=active["pid"] and t["name"]!="v3-notify")
                    still_running = deepcopy(late)
                    still_running["tasks"]["client"]["threads"].append(worker)
                    self.assertIsNone(request_worker_exit_bound(placement,still_running,trace,pin))
                    changed = deepcopy(placement)
                    first = changed["samples"][0]["tasks"]["client"]
                    next(t for t in first["threads"] if t["tid"]==worker["tid"])["tid"] += 1_000_000
                    self.assertIsNone(request_worker_exit_bound(changed,late,trace,pin))
                    self.assertIsNone(request_worker_exit_bound(placement,late,
                        dict(trace,receipt_forwarded_ns=late["end_ns"]+1),pin))
