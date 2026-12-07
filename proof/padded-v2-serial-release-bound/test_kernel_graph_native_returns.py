"""Replay a signed native return on a specific credited real graph edge."""
from copy import deepcopy
import runpy
import unittest

import check
import kernel_graph_native_returns as native_edges


class NativeGraphReturn(unittest.TestCase):
    def test_original_signed_return_and_scope(self):
        fixture_type = runpy.run_path(str(check.HERE / "test_check.py"))["ReleaseBound"]
        fixture = fixture_type("runTest")
        self.addCleanup(fixture.doCleanups)
        fixture.setUp()
        replay, cut, canonical, sign, observer, observer_key = fixture.native_cut_fixture("returned_response")
        pricing = check.PRICING
        put = lambda obj: fixture.put(pricing.canonical(obj))
        route = replay["route_witness_sha256"]
        native = check.NATIVE_TIMING
        public, complete, clock = native["observation_records"](route, cut)
        reply = put(complete)
        action = put({"format": native["ACTION"], "signal_hex": "ab", "ticket": public["packet_receive"]["ticket"]})
        descriptor = put({"format": native["FORMAT"], **{key: replay[key] for key in
                          ("route_witness_sha256", "current_request", "current_lane")}})
        observed = cut["stopped"]["response"]
        sample = {"native_return_sha256": descriptor, "observation_sha256": fixture.put(canonical(cut)),
                  "clock_sha256": put(clock), "sample_ns": observed["sample_ns"], "earliest_ns": observed["entry_ns"],
                  "latest_ns": observed["returned"]["after_ns"], "returned_ns": observed["returned"]["after_ns"],
                  "pending_reply_sha256": None, "done_reply_sha256": reply}
        tape, parent, child = (fixture.put(s) for s in (b"tape", b"parent", b"child"))
        rows = [{"joint_outcome_sha256": child, "weight": 3}]
        graph = {"by_tape": {tape: {"real": {"levels": [{parent: {"actions": {action: {
            "deployed": rows, "modeled": rows}}}}, {child: {}}]}}}}
        histories = {"by_tape": {tape: {"real": [{}, {child: {"arrival": {
            "kind": "returned", "deployed_reply_sha256": reply}}}]}}}
        graph_pin, history_pin = put(graph), put(histories)
        edge = {"tape_sha256": tape, "depth": 0, "from_outcome_sha256": parent, "action_sha256": action,
                "to_outcome_sha256": child, "sample": sample}
        expected = native_edges.scope(graph_pin, history_pin, edge, reply)
        sig = fixture.directory / "native-graph-edge.sig"
        sign(observer, pricing.canonical(expected), sig)
        edge["scope_endorsement"] = {"statement_sha256": put(expected), "signature_sha256": fixture.put(sig.read_bytes()),
                                     "observer_key_sha256": fixture.put(observer_key.read_bytes())}
        document = {"format": native_edges.FORMAT, "kernel_graph_sha256": graph_pin,
                    "kernel_graph_histories_sha256": history_pin, "edges": [edge]}
        cache = {}
        policy = {"public_replies": {reply: put(public)}}

        def verify(s, returned, selected, roles):
            check.verify_original_native_timing(fixture.directory, s, returned, selected, policy, cache, roles)

        def scope(selection, pin, expected):
            check.check_native_graph_scope(fixture.directory, selection, pin, expected)

        def audit(doc):
            return native_edges.check(doc, graph, graph_pin, histories, history_pin, pricing, check.TIMING, verify, scope)

        checked, roles = audit(document)
        self.assertEqual(checked[0]["native_return_sha256"], descriptor)
        check.EVIDENCE["matched_files"](fixture.directory, roles)
        for changes, error in (({"depth": 1}, "outside the reached"), ({"action_sha256": parent}, "positive shared"),
                               ({"sample": {**sample, "sample_ns": sample["sample_ns"]+1}}, "original native observation")):
            with self.subTest(changes=changes), self.assertRaisesRegex(ValueError, error):
                audit({**document, "edges": [{**edge, **changes}]})
        other = {**expected, "to_outcome_sha256": parent}
        sign(observer, pricing.canonical(other), sig)
        crossed = {**edge["scope_endorsement"], "statement_sha256": put(other),
                   "signature_sha256": fixture.put(sig.read_bytes())}
        with self.assertRaisesRegex(ValueError, "different graph edge"):
            audit({**document, "edges": [{**edge, "scope_endorsement": crossed}]})
        with self.assertRaisesRegex(ValueError, "different route observer"):
            audit({**document, "edges": [{**edge, "scope_endorsement": {**crossed, "observer_key_sha256": graph_pin}}]})
        with self.assertRaisesRegex(ValueError, "repeated native"):
            audit({**document, "edges": [edge, deepcopy(edge)]})
        with self.assertRaisesRegex(ValueError, "different graph"):
            audit({**document, "kernel_graph_histories_sha256": graph_pin})
