"""Check the elapsed observation on original archived bytes and signed stopped fixtures."""
from copy import deepcopy
import hashlib
import json
import runpy
import stat
import subprocess
import sys
import unittest

import elapsed


class FirstPositiveElapsed(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        return_source = elapsed.PROOF / "padded-native-v2-serial-return-source/test_project.py"
        program = """
import json, runpy, sys
source = runpy.run_path(sys.argv[1])
fixtures = {}
for name, delta, eof in (("before_request_send", -2, False), ("before", -1, False), ("positive", 0, False),
                         ("later", 1, False), ("eof", 0, True)):
    sockets, capture, _ = source["fixture"](source["FIRST"] + delta, eof=eof)
    fixtures[name] = [json.loads(sockets), capture]
request_start = source["END"]["second"]
for name, ordinal, eof, terminal in (
    ("request_eof", request_start, True, None),
    ("before_request", request_start - 1, False, None),
    ("request_pending", request_start - 1, False, "pending"),
    ("through_receipt", source["END"]["receipt"] - 1, False, None),
):
    sockets, capture, _ = source["fixture"](ordinal, eof=eof, terminal=terminal)
    fixtures[name] = [json.loads(sockets), capture]
print(json.dumps(fixtures))
"""
        cls.fixtures = json.loads(subprocess.check_output(
            [sys.executable, "-B", "-c", program, str(return_source)]))
        path = elapsed.PROOF / "padded-admitted-dialogue/deadline-evidence.json"
        cls.archive = json.loads(path.read_bytes())["runs"][0]

    def qualified_cut(self, sockets, capture, *, prompt_ingress=False):
        wire = elapsed.PRICING.canonical(sockets)
        capture = {**capture, "socket_returns_sha256": hashlib.sha256(wire).hexdigest()}
        reached = elapsed.PROJECT["verify"](
            wire, elapsed.PRICING.canonical(capture), address=capture["address"], launch_id=capture["launch_id"],
            challenge=capture["challenge"], client_sha256=capture["client_sha256"],
            policy_sha256=capture["policy_sha256"], profile_sha256=capture["profile_sha256"],
            authorized_pending=capture["serial"]["outstanding"])
        return elapsed.elapsed_at_qualified_prefix(sockets, capture, reached, capture["challenge"],
                                                  prompt_ingress=prompt_ingress)

    @staticmethod
    def prompt(capture, time, *, accepted=True):
        return {"event": "prompt", "address": capture["address"], "accepted": accepted, "received_ns": time}

    def test_retained_archive_recovers_original_elapsed_at_the_first_positive(self):
        first = self.qualified_cut(*self.fixtures["positive"])
        later = self.qualified_cut(*self.fixtures["later"])
        self.assertEqual(first, later)
        expected = self.archive
        clock = first["observed_elapsed_interval_ns"]
        self.assertEqual(clock, {"earliest": expected["elapsed_ns"], "latest": expected["elapsed_ns"]})
        self.assertEqual(first["request_send"]["wrapper_ns"][1], expected["request_sent_sample_ns"])
        self.assertEqual(first["first_positive_receive"]["wrapper_ns"][1], expected["first_response_read_sample_ns"])
        self.assertEqual(first["first_positive_receive"]["returned_count"], 4)
        native = first["receive_completion_since_request_sample_ns"]
        self.assertLess(native["earliest"], native["latest"])
        self.assertEqual(native["latest"], clock["latest"])

    def test_before_response_and_eof_are_negative_for_that_stopped_trace(self):
        for cut in ("before", "eof"):
            with self.subTest(cut=cut):
                observed = self.qualified_cut(*self.fixtures[cut])
                self.assertEqual(observed["observation"], "stopped_without_positive_return")
                self.assertIsNotNone(observed["request_send"])
                self.assertIsNone(observed["first_positive_receive"])
                self.assertEqual(observed["observed_elapsed_interval_ns"], {"earliest": None, "latest": None})

    def test_pre_send_cut_has_no_request_origin(self):
        observed = self.qualified_cut(*self.fixtures["before_request_send"])
        self.assertIsNone(observed["request_send"])
        self.assertEqual(observed["observed_elapsed_interval_ns"], {"earliest": None, "latest": None})

    def test_prompt_timing_is_relative_to_first_committed_request_recv(self):
        sockets, capture = deepcopy(self.fixtures["positive"])
        ordinal = len(self.fixtures["before_request"][0]["calls"])
        call = sockets["calls"][ordinal]
        before, after = call[4:]
        for status, sampled, prior in (
                ("consumed_before_entry", before - 1, True),
                ("receipt_sample_tied_with_entry", before, None),
                ("receipt_sample_after_entry", before + 1, None),
                ("receipt_sample_after_entry", after + 1, None),
                ("notice_unobserved", None, None)):
            with self.subTest(status=status, sampled=sampled):
                capture["observations"] = [] if sampled is None else [self.prompt(capture, sampled)]
                measured = self.qualified_cut(sockets, capture, prompt_ingress=True)
                self.assertEqual(measured.pop("prompt_ingress"), {
                    "status": status, "first_request_receive": elapsed.sampled_call(ordinal, call),
                    "prior_accepted": prior, "prior_received_ns": sampled if prior is True else None,
                })
                self.assertEqual(measured, self.qualified_cut(sockets, capture))
        capture["observations"] = [{**self.prompt(capture, before - 1), "address": capture["address"] + 1}]
        with self.assertRaisesRegex(ValueError, "another enrollment"):
            self.qualified_cut(sockets, capture, prompt_ingress=True)
        capture["observations"] = [self.prompt(capture, capture["stop_before_ns"] + 1)]
        with self.assertRaisesRegex(ValueError, "outside the reached stop"):
            self.qualified_cut(sockets, capture, prompt_ingress=True)

    def test_local_completion_does_not_change_prompt_ingress_report(self):
        sockets, capture = deepcopy(self.fixtures["through_receipt"])
        ordinal = len(self.fixtures["before_request"][0]["calls"])
        capture["observations"] = [self.prompt(capture, sockets["calls"][ordinal][4] - 1)]
        before = self.qualified_cut(sockets, capture, prompt_ingress=True)
        capture["observations"].append({"event": "local_completion", "address": capture["address"],
                                        "received_ns": capture["stop_before_ns"]})
        self.assertEqual(self.qualified_cut(sockets, capture, prompt_ingress=True), before)

    def test_negative_prompt_can_precede_original_eof(self):
        sockets, capture = deepcopy(self.fixtures["request_eof"])
        ordinal = len(sockets["calls"]) - 1
        sampled = sockets["calls"][ordinal][4] - 1
        capture["observations"] = [self.prompt(capture, sampled, accepted=False)]
        result = self.qualified_cut(sockets, capture, prompt_ingress=True)
        self.assertEqual(result["prompt_ingress"], {
            "status": "consumed_before_entry", "first_request_receive": elapsed.sampled_call(ordinal, sockets["calls"][-1]),
            "prior_accepted": False, "prior_received_ns": sampled,
        })
        self.assertEqual(result["prompt_ingress"]["first_request_receive"]["returned_count"], 0)
        self.assertEqual(result["observation"], "stopped_without_positive_return")

    def test_stop_and_pending_before_first_request_recv_have_no_prior_bit(self):
        for kind in ("before_request", "request_pending"):
            with self.subTest(kind=kind):
                sockets, capture = deepcopy(self.fixtures[kind])
                capture["observations"] = [self.prompt(capture, capture["stop_before_ns"])]
                result = self.qualified_cut(sockets, capture, prompt_ingress=True)
                self.assertEqual(result["prompt_ingress"], {
                    "status": "request_receive_unreached", "first_request_receive": None,
                    "prior_accepted": None, "prior_received_ns": None,
                })

    def recommit(self, sockets, capture):
        digest = hashlib.sha256(elapsed.TCP.DOMAIN)
        for (leg, method, demand, _, before, after), row in zip(
                sockets["calls"], capture["serial"]["returned"], strict=True):
            elapsed.TCP.add_bytes(digest, leg, method, demand, bytes.fromhex(row["transferred_hex"]), before, after)
        sockets["calls_and_public_bytes_sha256"] = digest.hexdigest()
        return self.qualified_cut(sockets, capture)

    def test_first_positive_can_be_a_short_header_return(self):
        sockets, capture = deepcopy(self.fixtures["positive"])
        sockets["calls"][-1][3] = 1
        saved = capture["serial"]["returned"]
        saved[-1]["transferred_hex"] = saved[-1]["transferred_hex"][:2]
        result = self.recommit(sockets, capture)
        self.assertEqual(result["first_positive_receive"]["returned_count"], 1)
        self.assertEqual(result["observed_elapsed_interval_ns"]["latest"], self.archive["elapsed_ns"])

    def test_partial_request_send_uses_the_final_physical_return_sample(self):
        sockets, capture = deepcopy(self.fixtures["positive"])
        calls = sockets["calls"]
        saved = capture["serial"]["returned"]
        leg, method, demand, count, before, after = calls[-2]
        self.assertGreater(count, 1)
        calls[-2:-1] = [[leg, method, demand, 1, before, before],
                        [leg, method, demand - 1, count - 1, before, after]]
        sent = saved[-2]
        data = sent["transferred_hex"]
        saved[-2:] = [{**sent, "transferred_hex": data[:2]},
                      {**sent, "ordinal": sent["ordinal"] + 1, "demand": demand - 1, "transferred_hex": data[2:]},
                      {**saved[-1], "ordinal": saved[-1]["ordinal"] + 1}]
        actual = self.recommit(sockets, capture)
        self.assertEqual(actual["request_send"]["ordinal"], sent["ordinal"] + 1)
        self.assertEqual(actual["request_send"]["wrapper_ns"][1], after)
        self.assertEqual(actual["observed_elapsed_interval_ns"]["latest"], self.archive["elapsed_ns"])

    def test_signed_guarded_routes_keep_elapsed_and_censored_cuts_distinct(self):
        sys.path.insert(0, str(elapsed.RELEASE))
        try:
            release_tests = runpy.run_path(str(elapsed.RELEASE / "test_check.py"))
        finally:
            sys.path.remove(str(elapsed.RELEASE))
        for kind in ("returned_response", "terminal_receive", "pending_receive"):
            with self.subTest(kind=kind):
                case = release_tests["ReleaseBound"]("runTest")
                try:
                    case.setUp()
                    replay, _, canonical, sign, observer, _ = case.native_cut_fixture(kind)
                    route_pin = replay["route_witness_sha256"]
                    route = json.loads((case.directory / route_pin).read_bytes())
                    address = route["enrollment"]["address"]
                    result = elapsed.verify(case.directory, route_pin, address)
                    self.assertEqual(result["enrollment"]["address"], address)
                    if kind == "returned_response":
                        self.assertEqual(result["observation"], "returned_first_positive")
                        self.assertEqual(result["observed_elapsed_interval_ns"]["latest"], self.archive["elapsed_ns"])
                        with self.assertRaisesRegex(ValueError, "different selected socket"):
                            elapsed.verify(case.directory, route_pin, address + 1)
                        self.check_signed_prompt(case, route, route_pin, result, canonical, sign, observer)
                    else:
                        self.assertEqual(result["observation"], "stopped_without_positive_return")
                        self.assertEqual(result["observed_elapsed_interval_ns"], {"earliest": None, "latest": None})
                        self.assertEqual(result["admitted_callback"] is not None, kind == "pending_receive")
                finally:
                    case.doCleanups()

    def check_signed_prompt(self, case, route, route_pin, default, canonical, sign, observer):
        request_ordinal = len(self.fixtures["before_request"][0]["calls"])

        def endorse(work, qualifier, identities, paths, _receipt):
            capture = json.loads(paths["serial_capture"].read_bytes())
            calls = json.loads(paths["socket_returns"].read_bytes())["calls"]
            sampled = calls[request_ordinal][4] - 1
            capture["observations"] = [self.prompt(capture, sampled)]
            raw = canonical(capture)
            paths["serial_capture"].write_bytes(raw)
            unsigned = {field: path for field, path in paths.items() if field != "observer_signature"}
            statement = qualifier["qualify"](**identities, **unsigned)
            signature = work / "prompt-observer.sig"
            sign(observer, statement, signature)
            return {**route["files"], "serial_capture": case.put(raw),
                    "observer_signature": case.put(signature.read_bytes())}

        signed = elapsed.CUT["SOURCE"]["verify"](
            route, case.directory, elapsed.PRICING, elapsed.REGULAR_FILE, inspect_cut=endorse)["verified_cut"]
        signed_pin = case.put(canonical({**route, "files": signed}))
        address = route["enrollment"]["address"]
        output = case.directory / "protected-prompt.json"
        subprocess.run([sys.executable, "-B", elapsed.__file__, case.directory, signed_pin,
                        "--address", str(address), "--prompt-ingress", "--output", output],
                       check=True, capture_output=True)
        result = json.loads(output.read_bytes())
        self.assertEqual(stat.S_IMODE(output.stat().st_mode), 0o600)
        self.assertEqual(result["format"], elapsed.PROMPT_INGRESS_FORMAT)
        self.assertEqual(result["prompt_ingress"]["status"], "consumed_before_entry")
        self.assertIs(result["prompt_ingress"]["prior_accepted"], True)
        self.assertEqual(result["prompt_ingress"]["first_request_receive"]["ordinal"], request_ordinal)
        self.assertNotEqual(result["route_statement_sha256"], default["route_statement_sha256"])
        with self.assertRaisesRegex(ValueError, "different selected socket"):
            elapsed.verify(case.directory, signed_pin, address + 1, prompt_ingress=True)

        old_output = case.directory / "protected-elapsed-v1.json"
        subprocess.run([sys.executable, "-B", elapsed.__file__, case.directory, route_pin,
                        "--address", str(address), "--output", old_output], check=True, capture_output=True)
        self.assertEqual(old_output.read_bytes(), elapsed.PRICING.canonical(default))
        self.assertEqual(default["format"], elapsed.FORMAT)
        self.assertNotIn("prompt_ingress", default)


if __name__ == "__main__":
    unittest.main()
