"""Replay the serial theorem's exact arithmetic on synthetic evidence."""
from copy import deepcopy
import json
import lzma
from pathlib import Path
import runpy
import stat
import subprocess
import sys
import tempfile
import unittest

import check


class ProofSourceReplay(unittest.TestCase):
    def test_shared_sources_must_match_every_receipt_and_current_bytes(self):
        name = "proof/padded-v2-serial-release-bound/terminal_trace.py"
        digest = check.PRICING.digest((check.ROOT / name).read_bytes())
        receipt = {"strict_flags": ["--no-cheating", "--compile"], "verified": 1,
                   "inputs_sha256": {name: digest}}
        stale = {**receipt, "inputs_sha256": {name: "0" * 64}}
        check.check_proof_group([(receipt, "verified"), (receipt, "verified")])
        with self.assertRaisesRegex(ValueError, "conflicting source hashes"):
            check.check_proof_group([(receipt, "verified"), (stale, "verified")])
        with self.assertRaisesRegex(ValueError, "proof source changed"):
            check.check_proof_group([(stale, "verified"), (stale, "verified")])
        with self.assertRaisesRegex(ValueError, "strict verification receipt"):
            check.check_proof_group([(receipt, "verified"), ({**receipt, "verified": 0}, "verified")])


class ReleaseBound(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)
        self.first = self.put(b"test host tape a")
        self.second = self.put(b"test host tape b")
        self.zero = self.put(b"test host tape with zero weight")
        self.law = {"format": check.LAW_FORMAT, "tapes": [
            {"tape_sha256": self.first, "weight": 2},
            {"tape_sha256": self.zero, "weight": 0},
            {"tape_sha256": self.second, "weight": 1},
            {"tape_sha256": self.first, "weight": 1},
        ]}
        self.shared = {"workload_sha256": self.put(b"test workload"),
                       "roster_sha256": self.put(b"test worker roster"),
                       "roster_mass": 2, "workers": 1, "fuel": 3}
        self.a = {
            "format": check.PRICING.FORMAT,
            "subject": {"workload_sha256": self.shared["workload_sha256"],
                        "roster_sha256": self.shared["roster_sha256"],
                        "tester_domain_sha256": self.put(b"test first domain")},
            "limits": {"time_unit": "fixture steps", "complete_tester_time": 100,
                       "fuel": 3, "evidence_sha256": self.put(b"test resource evidence")},
            "precision": 100, "roster_mass": 2,
            "workers": [{"reach_upper": "1/20", "evidence_sha256": self.put(b"test worker reach")}],
            "primitives": {},
            "outer": {
                "real": self.arm(2, 2, 2, 3, b"test first real marginal"),
                "ideal": self.arm(3, 1, 4, 3, b"test first ideal marginal"),
            },
            "partial_packet": {
                "real": {"uncovered_weight": 0, "evidence_sha256": self.put(b"test first real coverage")},
                "ideal": {"uncovered_weight": 0, "evidence_sha256": self.put(b"test first ideal coverage")},
            },
            "target": "2/5",
        }
        self.b = deepcopy(self.a)
        self.b["subject"]["tester_domain_sha256"] = self.put(b"test second domain")
        self.b["outer"] = {
            "real": self.arm(3, 1, 2, 3, b"test second real marginal"),
            "ideal": self.arm(2, 1, 2, 2, b"test second ideal marginal"),
        }
        self.b["partial_packet"]["real"] = {"uncovered_weight": 1,
                                             "evidence_sha256": self.put(b"test second real coverage")}
        self.config = {
            "format": check.FORMAT,
            "profile_sha256": self.sha(check.PROFILE / "evidence.json"),
            "proof_sha256": self.sha(check.THEOREM / "evidence.json"),
            "qualification_sha256": self.put(b"test deployment qualifications"),
            "host_law_sha256": self.put(check.PRICING.canonical(self.law)),
            "shared": self.shared,
            "price_requests": {self.first: self.put(check.PRICING.canonical(self.a)),
                               self.second: self.put(check.PRICING.canonical(self.b))},
            "target": "2/5",
        }
        self.manifest = self.directory / "review.json"

    def arm(self, width, depth, weight, reserve, evidence):
        return {"width": width, "depth": depth, "roots": [{"weight": weight, "reserve": reserve}],
                "evidence_sha256": self.put(evidence)}

    def put(self, raw):
        digest = check.PRICING.digest(raw)
        (self.directory / digest).write_bytes(raw)
        return digest

    @staticmethod
    def sha(path):
        return check.PRICING.digest(path.read_bytes())

    def replay(self, **options):
        self.manifest.write_bytes(check.PRICING.canonical(self.config))
        return check.replay(self.manifest, self.sha(self.manifest), self.directory, **options)

    def test_exact_per_arm_rescaling_and_original_weights(self):
        result = self.replay()
        self.assertEqual(result["original_host_tapes"], self.law["tapes"])
        self.assertEqual(result["original_tape_mass"], 4)
        self.assertEqual(result["common_conditional_denominator"], {"real": 24, "ideal": 12})
        self.assertEqual(result["aggregate_ballot_denominator"], {"real": 96, "ideal": 48})
        self.assertEqual(result["allowance_precision"], 20)
        certificates = result["fixed_tape_certificates"]
        self.assertEqual(certificates[self.first]["arm_scale"], {"real": 3, "ideal": 1})
        self.assertEqual(certificates[self.second]["arm_scale"], {"real": 4, "ideal": 3})
        self.assertEqual(certificates[self.first]["allowance_units"], 6)
        self.assertEqual(certificates[self.second]["allowance_units"], 11)
        self.assertEqual(result["weighted_gap_upper"], "29/80")
        self.assertEqual(result["uniform_gap_upper"], "11/20")
        self.assertTrue(result["fits_target_conditionally"])
        self.assertFalse(result["fits_uniform_target_conditionally"])
        self.assertEqual(result["release_status"], "requires_independent_qualification")

    def test_policy_uniform_packet_preserves_duplicate_tape_weights(self):
        tapes = [(row["tape_sha256"], row["weight"]) for row in self.law["tapes"]]
        prices = {self.first: {}, self.second: {}}
        self.assertEqual(check.aggregate_policy_uniform_packet(tapes, prices), {})
        prices[self.first]["audited_same_row_ballots"] = {"policy_uniform_packet_upper": "1/4"}
        self.assertEqual(check.aggregate_policy_uniform_packet(tapes, prices), {"policy_uniform_packet": {
            "per_tape_upper": {self.first: "1/4", self.second: "1"},
            "original_weighted_upper": "7/16",
            "any_weighting_upper": "1",
        }})

    def test_complete_all_policy_charges_original_losses_and_clips_before_mixing(self):
        tapes = [(row["tape_sha256"], row["weight"]) for row in self.law["tapes"]]

        def priced(left, right, missed_left, missed_right, ballot):
            return {
                "price": {"packet_upper": "0",
                          "outer": {"real": {"loss": left}, "ideal": {"loss": right}},
                          "partial_packet": {"real": {"charge": missed_left}, "ideal": {"charge": missed_right}}},
                "audited_same_row_ballots": ballot,
            }

        prices = {
            self.first: priced("1/10", "1/20", "1/8", "1/20", {"policy_uniform_packet_upper": "1/4"}),
            self.second: priced("1/2", "1/6", "1/3", "0", {"disagreement_weight_upper": 0}),
        }
        report = check.aggregate_all_policy_bound(tapes, prices, check.Fraction("7/10"))
        self.assertEqual(report["per_tape"][self.first]["raw_gap_upper"], "23/40")
        self.assertEqual(report["per_tape"][self.second], {
            "packet_upper": "1", "packet_basis": "trivial_upper_one",
            "exterior_loss": "2/3", "uncovered_loss": "1/3", "raw_gap_upper": "2", "clipped_gap_upper": "1"})
        self.assertEqual(report["raw_original_weighted_gap_upper"], "149/160")
        self.assertEqual(report["original_weighted_gap_upper"], "109/160")
        self.assertEqual(report["maximum_per_tape_gap_upper"], "1")
        self.assertTrue(report["fits_original_weighted_target_conditionally"])
        self.assertFalse(report["fits_maximum_target_conditionally"])
        prices[self.first]["audited_same_row_ballots"]["policy_uniform_packet_upper"] = "9/8"
        with self.assertRaisesRegex(ValueError, "all-policy packet upper"):
            check.aggregate_all_policy_bound(tapes, prices, check.Fraction("7/10"))

    def test_complete_all_policy_mode_rejects_unreviewed_or_non_boolean_selection(self):
        self.config["all_policy_bound"] = 1
        with self.assertRaisesRegex(ValueError, "all-policy bound selection must be a Boolean"):
            self.replay()
        self.config["all_policy_bound"] = True
        with self.assertRaisesRegex(ValueError, "all-policy bound needs signed release review"):
            self.replay()

    def test_lawful_witness_checks_every_mapped_nonstop_choice_and_scope(self):
        policy = self.audited_original_policy()
        view = policy["initial_public_history_sha256"]
        action = policy["choices"][self.first][view]
        self.assertEqual(policy["choices"][self.second][view], action)
        unregistered = self.put(b"original public history with no legal-action registry entry")
        policy["choices"][self.second][unregistered] = None
        context = {"host_policy_sha256": self.put(check.PRICING.canonical(policy)),
                   "host_law_sha256": policy["host_law_sha256"],
                   "all_action_support_sha256": self.put(b"selected signed action registry"),
                   "terminal_test_sha256": policy["terminal_test_sha256"]}
        authority = self.put(b"original adaptive policy equals the stop-default map")
        witness = {"format": check.POLICY["LAWFUL_SELECTED_POLICY"], "context": context,
                   "default": "stop", "policy_correspondence_sha256": authority}
        actions = {view: frozenset((action,))}
        verify = check.POLICY["verify_lawful_witness"]
        self.assertEqual(verify(witness, policy, actions, context, check.PRICING), authority)
        crossed = {**context, "terminal_test_sha256": self.put(b"different terminal test")}
        with self.assertRaisesRegex(ValueError, "different original scope"):
            verify({**witness, "context": crossed}, policy, actions, context, check.PRICING)
        with self.assertRaisesRegex(ValueError, "Stop default"):
            verify({**witness, "default": "continue"}, policy, actions, context, check.PRICING)
        policy["choices"][self.second][unregistered] = action
        with self.assertRaisesRegex(ValueError, "outside the signed legal action set"):
            verify(witness, policy, actions, context, check.PRICING)
        policy["choices"][self.second][unregistered] = None
        policy["choices"][self.second][view] = self.put(b"different unauthorized action at an authorized view")
        with self.assertRaisesRegex(ValueError, "outside the signed legal action set"):
            verify(witness, policy, actions, context, check.PRICING)

    def test_selected_proof_mode_binds_its_own_strict_receipt(self):
        self.config["proof_mode"] = "early_terminal"
        with self.assertRaisesRegex(ValueError, "serial host-mixture proof differs"):
            self.replay()
        self.config["proof_sha256"] = self.sha(check.THEOREMS["early_terminal"] / "evidence.json")
        result = self.replay()
        self.assertEqual(result["proof_mode"], "early_terminal")
        self.assertEqual(result["weighted_gap_upper"], "29/80")

    def test_wrong_support_or_unreviewed_law_fails(self):
        original = self.config["price_requests"].pop(self.second)
        with self.assertRaisesRegex(ValueError, "positive-weight original tape support"):
            self.replay()
        self.config["price_requests"][self.second] = original
        law = self.directory / self.config["host_law_sha256"]
        law.write_bytes(b"substitution")
        with self.assertRaisesRegex(ValueError, "original host law differs"):
            self.replay()

    def test_omitted_arm_or_changed_tester_fuel_fails(self):
        self.b["partial_packet"].pop("ideal")
        self.config["price_requests"][self.second] = self.put(check.PRICING.canonical(self.b))
        with self.assertRaisesRegex(ValueError, "both arms"):
            self.replay()
        self.b["partial_packet"]["ideal"] = self.a["partial_packet"]["ideal"]
        self.b["limits"]["fuel"] += 1
        self.config["price_requests"][self.second] = self.put(check.PRICING.canonical(self.b))
        with self.assertRaisesRegex(ValueError, "common workload, roster, fuel or release target"):
            self.replay()

    def test_arm_attachment_substitution_fails(self):
        pin = self.b["outer"]["ideal"]["evidence_sha256"]
        (self.directory / pin).write_bytes(b"substituted ideal attachment")
        with self.assertRaisesRegex(ValueError, "outer.ideal.branch_and_marginal"):
            self.replay()

    def audited_attachments(self):
        positive = self.put(b"repeated original roster row")
        zero = self.put(b"zero-weight original roster row")
        population = self.put(check.PRICING.canonical({
            "format": check.AUDIT["POPULATION"], "roster_sha256": self.shared["roster_sha256"],
            "rows": [{"row_sha256": positive, "weight": 1}, {"row_sha256": zero, "weight": 0},
                     {"row_sha256": positive, "weight": 1}],
        }))
        self.config["population_audit_sha256"] = population
        cut = self.put(b"synthetic typed-cut qualification")
        zero_atom = self.put(b"zero-weight conditional atom")
        for tape, config in ((self.first, self.a), (self.second, self.b)):
            for arm, outer in config["outer"].items():
                full = outer["width"] ** outer["depth"]
                retained = {"attachment_sha256": self.put(f"{tape}.{arm}.retained".encode()), "weight": 1,
                            "reserve": full, "cut_certificate_sha256": cut}
                missed = tape == self.second and arm == "real"
                other = {"attachment_sha256": self.put(f"{tape}.{arm}.other".encode()), "weight": 1,
                         "reserve": full, "cut_certificate_sha256": None if missed else cut}
                zero_entry = {"attachment_sha256": zero_atom, "weight": 3, "reserve": 0,
                              "cut_certificate_sha256": None}
                document = {"format": check.AUDIT["ATTACHMENT"], "orientation": arm, "host_tape_sha256": tape,
                            "population_sha256": population, "copies": 2,
                            "kernels": {positive: [retained, other], zero: [zero_entry]}}
                claim = config["partial_packet"][arm]
                claim.update(evidence_sha256=self.put(check.PRICING.canonical(document)), total_weight=4,
                             uncovered_weight=2 if missed else 0)
                outer["roots"] = [{"weight": weight, "reserve": full if weight else 0} for weight in (1, 1, 0, 1, 1)]
            self.config["price_requests"][tape] = self.put(check.PRICING.canonical(config))

    def test_attachment_audit_preserves_duplicate_roots_and_arms(self):
        self.audited_attachments()
        result = self.replay()
        fixed = result["fixed_tape_certificates"][self.second]
        real = fixed["audited_original_attachments"]["real"]
        ideal = fixed["audited_original_attachments"]["ideal"]
        for arm in (real, ideal):
            self.assertEqual((arm["original_weight"], arm["root_count"], arm["copies"]), (4, 5, 2))
        self.assertEqual((real["uncovered_weight"], ideal["uncovered_weight"]), (2, 0))
        self.assertEqual(fixed["price"]["partial_packet"]["real"]["charge"], "1/2")
        self.assertIn("original_packet_population", result["inputs"])

        self.b["partial_packet"]["real"]["uncovered_weight"] -= 1
        self.config["price_requests"][self.second] = self.put(check.PRICING.canonical(self.b))
        with self.assertRaisesRegex(ValueError, "claimed uncovered or total weight differs"):
            self.replay()

    def test_attachment_audit_rejects_crossed_fiber_and_removed_zero_root(self):
        self.audited_attachments()
        real = self.a["partial_packet"]["real"]
        valid = real["evidence_sha256"]
        real["evidence_sha256"] = self.b["partial_packet"]["real"]["evidence_sha256"]
        self.config["price_requests"][self.first] = self.put(check.PRICING.canonical(self.a))
        with self.assertRaisesRegex(ValueError, "different orientation, tape or original population"):
            self.replay()
        real["evidence_sha256"] = valid
        self.a["outer"]["real"]["roots"].pop(2)
        self.config["price_requests"][self.first] = self.put(check.PRICING.canonical(self.a))
        with self.assertRaisesRegex(ValueError, "ordered original attachment products"):
            self.replay()

    def bind_cut_certificates(self):
        self.audited_attachments()
        self.config["cut_binding_audit"] = True
        for tape, config in ((self.first, self.a), (self.second, self.b)):
            for side, claim in config["partial_packet"].items():
                document = json.loads((self.directory / claim["evidence_sha256"]).read_bytes())
                for worker_row, atoms in document["kernels"].items():
                    for atom in atoms:
                        if atom["cut_certificate_sha256"] is None:
                            continue
                        cert = {"format": check.AUDIT["CUT"], "profile_sha256": self.config["profile_sha256"],
                                "proof_sha256": self.config["proof_sha256"], "fuel": self.shared["fuel"],
                                "orientation": side, "host_tape_sha256": tape, "population_sha256": document["population_sha256"],
                                "packet_row_sha256": worker_row, "attachment_sha256": atom["attachment_sha256"],
                                "typed_cut_sha256": atom["cut_certificate_sha256"]}
                        atom["cut_certificate_sha256"] = self.put(check.PRICING.canonical(cert))
                claim["evidence_sha256"] = self.put(check.PRICING.canonical(document))
            self.config["price_requests"][tape] = self.put(check.PRICING.canonical(config))

    def test_cut_certificate_binds_exact_arm_fuel_and_original_attachment(self):
        self.bind_cut_certificates()
        result = self.replay()["fixed_tape_certificates"][self.second]["audited_original_attachments"]
        self.assertEqual(result["real"]["context_bound_cut_artifacts"], 1)
        self.assertEqual(result["ideal"]["context_bound_cut_artifacts"], 2)

        claim = self.a["partial_packet"]["real"]
        document = json.loads((self.directory / claim["evidence_sha256"]).read_bytes())
        atom = next(row for fiber in document["kernels"].values() for row in fiber if row["cut_certificate_sha256"])
        certificate = json.loads((self.directory / atom["cut_certificate_sha256"]).read_bytes())
        certificate["orientation"] = "ideal"
        atom["cut_certificate_sha256"] = self.put(check.PRICING.canonical(certificate))
        claim["evidence_sha256"] = self.put(check.PRICING.canonical(document))
        self.config["price_requests"][self.first] = self.put(check.PRICING.canonical(self.a))
        with self.assertRaisesRegex(ValueError, "different original attachment or proof scope"):
            self.replay()

    def test_native_terminal_cut_replays_with_scope_endorsement(self):
        self.check_native_cut("terminal_receive")

    def test_native_pending_cut_replays_with_scoped_timing_evidence(self):
        self.check_native_cut("pending_receive")

    def test_native_cut_preserves_distinct_pins_and_checks_zero_weight_signatures(self):
        self.check_native_cut("terminal_receive", duplicate=True)

    def native_cut_fixture(self, kind, *, public_header=False):
        # The fixture loads the native stop checker's own module named check.
        previous = sys.modules.pop("check", None)
        if previous is not None:
            self.addCleanup(sys.modules.__setitem__, "check", previous)
        pending = kind == "pending_receive"
        returned = kind == "returned_response"
        ending = {"pending_receive": "pending", "terminal_receive": "terminal", "returned_response": "return"}[kind]
        source = check.PROOF / ("padded-native-v2-signed-" + ending + "-cut")
        sys.path.insert(0, str(source))
        try:
            name = "test_verified.py" if returned else "test_verify_" + ending + ".py"
            fixture_module = runpy.run_path(str(source / name))
        finally:
            sys.path.remove(str(source))
        fixture = fixture_module["Verified" + ending.title()]
        fixture.setUpClass()
        self.addCleanup(fixture.doClassCleanups)
        example = fixture("runTest")
        self.addCleanup(example.doCleanups)
        if returned:
            inputs, _, _ = example.fixture()
            qual = fixture_module["SERIAL"]
            sign = fixture_module["sign"]
        else:
            inputs = example.stopped() if pending else example.stopped("failed")
            verifier = fixture_module[ending]
            qual = verifier.SERIAL
            sign = fixture_module["FIXTURE"]["sign"]
        if public_header:
            del inputs["response_frame"], inputs["authorized_return"]
        frame = inputs.pop("response_frame") if pending else None
        canonical = qual["GATE"].canonical
        capture_path = inputs["serial_capture"]
        capture = json.loads(capture_path.read_bytes())
        calls = json.loads(inputs["socket_returns"].read_bytes())["calls"]
        route_ids = {"relay_pid": 42, "relay_start_ticks": 57, "enclave_cid": 44}
        inputs.update(route_ids)
        installation = qual["installation"](**fixture.identities, **route_ids)
        relay = json.loads(installation)["relay"]
        sign(fixture.operator, installation, inputs["installation_signature"])
        cid = inputs["enclave_cid"]
        upstream = qual["STOP"]["tcp"].RELAY
        samples = [[i, method, demand, before, before]
                   for i, (leg, method, demand, _, before, _) in enumerate(calls) if leg == upstream]
        current = inputs["current_request"]
        if not returned:
            before, after = ((example.wrapper + 1, example.wrapper + 2) if pending else
                             (capture["stop_before_ns"], capture["stop_before_ns"]))
            samples.append([current["ordinal"], current["method"], current["demand"], before, after])
        capture["input_mode"] = "protected_fd"
        capture["relay_custody"] = {
            "pid": relay["pid"], "start_ticks": relay["start_ticks"], "executable_sha256": relay["executable_sha256"],
            "enclave_cid": cid, "guest_port": relay["guest_port"], "enrollment_ns": [0, 0], "checks": samples,
            "binding": {"local_fd": 3, "local_identity": [5, 13], "local_address": ["127.0.0.1", 5222],
                        "relay_address": ["127.0.0.1", inputs["port"]], "relay_inode": 22, "relay_fds": [7, 8]},
            "vsock_binding": {"socket": {"identity": [4, 24], "cookie": 30, "local": [3, 7000],
                                        "peer": [cid, relay["guest_port"]]}, "relay_fds": [9, 10]},
        }
        capture_path.write_bytes(canonical(capture))
        witness = runpy.run_path(str(check.HERE / "native_cut_replay.py"))
        route_impl = witness["SOURCE"]
        route = {"format": route_impl["FORMAT"], "enrollment": {name: inputs[name] for name in route_impl["IDENTITIES"]},
                 "files": {}}
        projection_keys = ("current_request", "current_lane")
        unsigned = {key: value for key, value in inputs.items() if key not in (*projection_keys, "observer_signature")}
        sign(fixture.observer, qual["qualify"](**unsigned), inputs["observer_signature"])
        for name, path in inputs.items():
            if isinstance(path, Path):
                route["files"][name] = self.put(path.read_bytes())
        policy_signature = inputs["policy"].with_suffix(".json.sig")
        route["files"].update(policy_signature=self.put(policy_signature.read_bytes()),
                              launch=self.put(canonical({"EnclaveID": inputs["launch_id"], "EnclaveCID": cid})))
        replay = {"format": witness["FORMAT"], "kind": kind,
                  "route_witness_sha256": self.put(check.PRICING.canonical(route)),
                  **{key: inputs[key] for key in projection_keys}}
        if pending:
            timed, samples = example.timing({**inputs, "response_frame": frame})
            example.sign_timing(timed, samples)
            replay.update({name + "_sha256": self.put(timed[name].read_bytes())
                           for name in ("response_frame", "timing_evidence", "timing_signature")})
            replay["expected_timing_source_sha256"] = timed["expected_timing_source_sha256"]
            projection = verifier.verified_pending(**timed)
        elif public_header:
            replay["format"] = witness["HEADER_FORMAT"]
            projection = runpy.run_path(str(check.NATIVE_TIMING["HEADER"]))["verified_header"](**inputs)
        elif returned:
            projection = fixture_module["verified_cut"](**inputs)
        else:
            projection = verifier.verified_terminal(**inputs)
        return replay, projection, canonical, sign, fixture.observer, inputs["observer_key"]

    def signed_cut_certificate(self, scope, replay, cut, canonical, sign, observer, *, endorsed_scope=None):
        witness = runpy.run_path(str(check.HERE / "native_cut_replay.py"))
        signature = self.directory / "attachment.sig"
        statement = witness["binding_statement"](scope if endorsed_scope is None else endorsed_scope,
                                                 replay, cut, canonical)
        sign(observer, statement, signature)
        replay["scope_signature_sha256"] = self.put(signature.read_bytes())
        selected = {**scope, "typed_cut_sha256": cut,
                    "native_replay_sha256": self.put(check.PRICING.canonical(replay))}
        return self.put(check.PRICING.canonical(selected))

    def test_header_cut_prices_only_the_endorsed_original_occurrence(self):
        self.check_native_cut("returned_response", public_header=True)

    def check_native_cut(self, kind, duplicate=False, public_header=False):
        self.bind_cut_certificates()
        replay, projection, canonical, sign, observer, _ = self.native_cut_fixture(kind, public_header=public_header)
        typed = self.put(canonical(projection))
        claim = self.a["partial_packet"]["real"]
        document = json.loads((self.directory / claim["evidence_sha256"]).read_bytes())
        atom = next(row for fiber in document["kernels"].values() for row in fiber if row["cut_certificate_sha256"])
        opaque = atom["cut_certificate_sha256"]
        certificate = json.loads((self.directory / opaque).read_bytes())
        certificate.pop("typed_cut_sha256")
        if duplicate:
            fiber = document["kernels"][certificate["packet_row_sha256"]]
            self.assertIs(fiber[0], atom)
            fiber[1] = dict(atom)

        def choose(cut, endorsed_scope):
            atom["cut_certificate_sha256"] = self.signed_cut_certificate(
                certificate, replay, cut, canonical, sign, observer, endorsed_scope=endorsed_scope,
            )
            claim["evidence_sha256"] = self.put(check.PRICING.canonical(document))
            self.config["price_requests"][self.first] = self.put(check.PRICING.canonical(self.a))

        choose(typed, certificate)
        real = self.replay()["fixed_tape_certificates"][self.first]["audited_original_attachments"]["real"]
        checked = real["replayed_native_cuts"][atom["cut_certificate_sha256"]]
        self.assertEqual(checked["operation"], "verified_header" if public_header else projection["operation"])
        if public_header:
            self.assertEqual(checked["kind"], "returned_response")
            weight = checked["original_attached_weight"]
            self.assertGreater(weight, 0)
            self.assertEqual(real["native_cut_weights"]["kind_intervals"]["returned_response"]["lower"], weight)
            # Relabel the record but keep the observer's original signature.
            changed = {**replay, "format": check.NATIVE_TIMING["CUT"]["FORMAT"]}
            with self.assertRaisesRegex(ValueError, "signature"):
                check.replay_native_cut(self.directory, certificate, typed, self.put(check.PRICING.canonical(changed)))
        self.assertEqual(checked["route_statement_sha256"], projection["statement_sha256"])
        self.assertNotEqual(checked["route_statement_sha256"], checked["scope_statement_sha256"])
        if duplicate:
            self.assert_duplicate_cut_weights(real, atom["cut_certificate_sha256"], opaque, 2)

            # The same positive original row occurs twice. Each native copy now
            # has zero conditional weight, while the opaque copy keeps the mass.
            atom["weight"], fiber[1]["weight"] = 0, 2
            for root, weight in zip(self.a["outer"]["real"]["roots"], (0, 2, 0, 0, 2), strict=True):
                root["weight"] = weight
            choose(typed, certificate)
            result = self.replay()["fixed_tape_certificates"]
            self.assert_duplicate_cut_weights(
                result[self.first]["audited_original_attachments"]["real"],
                atom["cut_certificate_sha256"], opaque, 0,
            )
            unresolved = result[self.second]["audited_original_attachments"]["real"]["native_cut_weights"]
            self.assertEqual((unresolved["native_replayed"], unresolved["typed_only"], unresolved["absent"]),
                             (0, 2, 2))

            choose(typed, {**certificate, "orientation": "ideal"})
            with self.assertRaisesRegex(ValueError, "signature"):
                self.replay()
            return
        if kind == "pending_receive":
            replay.pop("timing_signature_sha256")
            choose(typed, certificate)
            with self.assertRaisesRegex(ValueError, "wrong fields"):
                self.replay()
            return
        choose(typed, {**certificate, "orientation": "ideal"})
        with self.assertRaisesRegex(ValueError, "signature"):
            self.replay()
        choose(self.put(canonical({**projection, "terminal": "timeout"})), certificate)
        with self.assertRaisesRegex(ValueError, "replayed native cutoff differs"):
            self.replay()

    def assert_duplicate_cut_weights(self, arm, native, opaque, native_weight):
        self.assertNotEqual(native, opaque)
        self.assertEqual((arm["root_count"], arm["original_weight"], arm["uncovered_weight"]), (5, 4, 0))
        self.assertEqual(arm["context_bound_cut_artifacts"], 2)
        self.assertEqual(arm["evidence"][f"cut.{native}"]["sha256"], native)
        self.assertEqual(arm["evidence"][f"cut.{opaque}"]["sha256"], opaque)
        self.assertEqual(set(arm["replayed_native_cuts"]), {native})
        self.assertEqual(arm["replayed_native_cuts"][native]["original_attached_weight"], native_weight)

        opaque_weight = 4 - native_weight
        self.assertEqual(arm["native_cut_weights"], {
            "native_replayed": native_weight,
            "typed_only": opaque_weight,
            "absent": 0,
            "kind_intervals": {
                "terminal_receive": {"lower": native_weight, "upper": 4},
                "pending_receive": {"lower": 0, "upper": opaque_weight},
                "returned_response": {"lower": 0, "upper": opaque_weight},
            },
        })

    def audited_branches(self):
        history = self.put(b"original initial full history")
        l = self.put(b"original left state")
        r = self.put(b"original right state")
        left_next = self.put(b"selected left continuation")
        right_next = self.put(b"selected right continuation")
        left_absent = self.put(b"selected state for left absent ballot")
        right_absent = self.put(b"selected state for right absent ballot")
        action = self.put(b"original selected read")
        reply = self.put(b"matched complete authorized reply")
        child_history = check.BRANCH["history_after"](check.PRICING, history, action, reply)
        self.config["compact_branch_audit"] = True
        for tape, config in ((self.first, self.a), (self.second, self.b)):
            for orientation, arm in config["outer"].items():
                root = {"attachment_sha256": self.put(f"{tape}.{orientation}.root".encode()),
                        "node": 0, "weight": 2}
                source = {
                    "format": check.BRANCH["FORMAT"], "orientation": orientation, "host_tape_sha256": tape,
                    "history_sha256": history, "width": 6, "depth": 1, "roots": [root],
                    "nodes": [
                        {"depth": 1, "left_state_sha256": l, "right_state_sha256": r, "history_sha256": history,
                         "actions": {action: {
                             "left": [{"successor_sha256": left_next, "reply_sha256": reply, "weight": 2},
                                      {"successor_sha256": left_absent, "reply_sha256": None, "weight": 1}],
                             "right": [{"successor_sha256": right_next, "reply_sha256": reply, "weight": 4},
                                       {"successor_sha256": right_absent, "reply_sha256": None, "weight": 2}],
                             "joint": [{"left": 0, "right": 0, "weight": 2, "continuation": 1},
                                       {"left": 1, "right": 1, "weight": 1, "continuation": None}],
                         }}},
                        {"depth": 0, "left_state_sha256": left_next, "right_state_sha256": right_next,
                         "history_sha256": child_history, "actions": {}},
                    ],
                }
                arm.update(width=6, depth=1, evidence_sha256=self.put(check.PRICING.canonical(source)),
                           roots=[{"weight": 2, "reserve": 4}])
            self.config["price_requests"][tape] = self.put(check.PRICING.canonical(config))

    def test_compact_branches_check_different_integer_scales_and_absence(self):
        self.audited_branches()
        result = self.replay()
        fixed = result["fixed_tape_certificates"][self.first]
        for arm in ("real", "ideal"):
            self.assertEqual(fixed["audited_branch_reserves"][arm]["computed_retained_weight"], 8)
            self.assertEqual(fixed["price"]["outer"][arm]["loss"], "1/3")
        self.assertFalse(result["fits_target_conditionally"])
        self.a["outer"]["real"]["roots"][0]["reserve"] += 1
        self.config["price_requests"][self.first] = self.put(check.PRICING.canonical(self.a))
        with self.assertRaisesRegex(ValueError, "reserve exceeds audited conditional continuation credit"):
            self.replay()

    def test_compact_branch_uses_smallest_supplied_action_credit(self):
        self.audited_branches()
        arm = self.a["outer"]["real"]
        document = json.loads((self.directory / arm["evidence_sha256"]).read_bytes())
        absent = self.put(b"state at a stopped or unresolved wait")
        action = self.put(b"original wait that yields no reply")
        document["nodes"][0]["actions"][action] = {
            "left": [{"successor_sha256": absent, "reply_sha256": None, "weight": 1}],
            "right": [{"successor_sha256": absent, "reply_sha256": None, "weight": 1}],
            "joint": [{"left": 0, "right": 0, "weight": 1, "continuation": None}],
        }
        arm["evidence_sha256"] = self.put(check.PRICING.canonical(document))
        self.config["price_requests"][self.first] = self.put(check.PRICING.canonical(self.a))
        with self.assertRaisesRegex(ValueError, "reserve exceeds audited conditional continuation credit"):
            self.replay()

    def audited_original_policy(self):
        self.audited_branches()
        public_start = self.put(b"original authorized initial public history")
        public_reply = self.put(b"authorized public projection, omitting the private result")
        source = {"format": check.POLICY["FORMAT"], "host_law_sha256": self.config["host_law_sha256"],
                  "policy_sha256": self.put(b"original adaptive host implementation"),
                  "terminal_test_sha256": self.put(b"original terminal test"),
                  "initial_public_history_sha256": public_start, "public_replies": {}, "choices": {}}
        for tape, config in ((self.first, self.a), (self.second, self.b)):
            for arm in config["outer"].values():
                document = json.loads((self.directory / arm["evidence_sha256"]).read_bytes())
                root, child = document["nodes"]
                action, table = next(iter(root["actions"].items()))
                complete = table["left"][0]["reply_sha256"]
                source["public_replies"][complete] = public_reply
                source["choices"][tape] = {public_start: action}
                root["public_history_sha256"] = public_start
                child["public_history_sha256"] = check.BRANCH["public_history_after"](
                    check.PRICING, public_start, action, public_reply)
                arm["evidence_sha256"] = self.put(check.PRICING.canonical(document))
            self.config["price_requests"][tape] = self.put(check.PRICING.canonical(config))
        self.config["host_policy_sha256"] = self.put(check.PRICING.canonical(source))
        return source

    def test_original_policy_uses_public_projection_on_the_same_tape(self):
        source = self.audited_original_policy()
        result = self.replay()
        self.assertIn("original_host_policy_replay", result["inputs"])
        report = result["fixed_tape_certificates"][self.first]["audited_branch_reserves"]["real"]
        self.assertEqual((report["computed_retained_weight"], report["nodes_without_a_qualified_action"]), (8, 0))
        arm = self.a["outer"]["real"]
        document = json.loads((self.directory / arm["evidence_sha256"]).read_bytes())
        document["nodes"][1]["public_history_sha256"] = document["nodes"][1]["history_sha256"]
        arm["evidence_sha256"] = self.put(check.PRICING.canonical(document))
        self.config["price_requests"][self.first] = self.put(check.PRICING.canonical(self.a))
        with self.assertRaisesRegex(ValueError, "crosses the authorized public projection"):
            self.replay()
        source["host_law_sha256"] = "0" * 64
        self.config["host_policy_sha256"] = self.put(check.PRICING.canonical(source))
        with self.assertRaisesRegex(ValueError, "different original tape law"):
            self.replay()

    def test_signed_brackets_cover_each_original_positive_occurrence(self):
        self.check_signed_timing_brackets()

    def test_signed_occurrence_timing_credits_only_original_qualified_mass(self):
        self.check_signed_timing_brackets(occurrences=True)

    def check_signed_timing_brackets(self, *, occurrences=False):
        policy = self.audited_original_policy()
        self.config["proof_mode"] = "optional_ticket"
        self.config["proof_sha256"] = self.sha(check.THEOREMS["optional_ticket"] / "evidence.json")
        prepare = runpy.run_path(str(check.PROOF / "padded-v2-transport-cut/build_action.py"))["prepare"]
        key = self.directory / "timing-key.pem"
        public = self.directory / "timing-observer.pem"
        subprocess.run(["openssl", "genpkey", "-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:prime256v1",
                        "-out", key], check=True, capture_output=True)
        subprocess.run(["openssl", "pkey", "-in", key, "-pubout", "-out", public], check=True, capture_output=True)
        timing_format = check.TIMING["OCCURRENCE_FORMAT" if occurrences else "FORMAT"]
        timing_statement = check.TIMING["OCCURRENCE_STATEMENT" if occurrences else "STATEMENT"]
        selected = {"format": timing_format, "observer_key_sha256": self.put(public.read_bytes()),
                    "source_sha256": self.put(b"independently selected test source")}
        context = {name: self.config[name] for name in ("profile_sha256", "proof_sha256", "host_law_sha256",
                                                      "host_policy_sha256", "shared")}
        body = {"format": timing_statement, "context": {**context, "population_audit_sha256": None},
                "source_sha256": selected["source_sha256"], "actions": {}}
        clock = self.put(b"original observation clock for this test")
        observation = self.put(b"protected original sample for this test")

        def update_branch(arm, branch, old_pin=None):
            action, data = next(iter(branch["nodes"][0]["actions"].items()))
            reply = data["left"][0]["reply_sha256"]
            ready = {"clock_sha256": clock, "observation_sha256": observation, "sample_ns": 21, "earliest_ns": 18,
                     "latest_ns": 21, "returned_ns": 20, "pending_reply_sha256": None, "done_reply_sha256": reply}
            if old_pin is not None:
                body["actions"].pop(check.TIMING["action_key"](check.PRICING, old_pin, 0, action,
                                                               occurrences=occurrences))
            pin = self.put(check.PRICING.canonical(branch))
            arm["evidence_sha256"] = pin
            scope = check.TIMING["action_key"](check.PRICING, pin, 0, action, occurrences=occurrences)
            body["actions"][scope] = {side: [ready] + [None] * (len(data[side]) - 1) for side in ("left", "right")}
            return scope

        def endorse():
            path = self.directory / "timing-statement.json"
            signature = self.directory / "timing.sig"
            path.write_bytes(check.PRICING.canonical(body))
            subprocess.run(["openssl", "dgst", "-sha256", "-sign", key, "-out", signature, path],
                           check=True, capture_output=True)
            selected.update(statement_sha256=self.put(path.read_bytes()), signature_sha256=self.put(signature.read_bytes()))
            self.config["timing_assignment_sha256"] = self.put(check.PRICING.canonical(selected))
            for tape, config in ((self.first, self.a), (self.second, self.b)):
                self.config["price_requests"][tape] = self.put(check.PRICING.canonical(config))

        for tape, config in ((self.first, self.a), (self.second, self.b)):
            for orientation, arm in config["outer"].items():
                branch = json.loads((self.directory / arm["evidence_sha256"]).read_bytes())
                actions = branch["nodes"][0]["actions"]
                action, original = next(iter(actions.items()))
                original["joint"] = []
                if tape == self.second and orientation == "ideal":
                    original["left"].append({"successor_sha256": None, "reply_sha256": None, "weight": 0})
                original_sides = deepcopy((original["left"], original["right"]))
                prepared = prepare(branch, 0, action, [1], optional_ticket=True,
                                   public_replies=policy["public_replies"])
                table = prepared["action_table"]
                self.assertEqual(prepared["supported_tickets_at_branch_width"], 4)
                self.assertEqual((table["left"], table["right"]), original_sides)
                self.assertEqual(table["joint"], [
                    {"left": 0, "right": 0, "weight": 4, "continuation": 1},
                    {"left": 1, "right": 1, "weight": 2, "continuation": None},
                ])
                actions[action] = table
                update_branch(arm, branch)

        def real(result):
            return result["fixed_tape_certificates"][self.first]

        endorse()
        result = self.replay()
        self.assertIn("original_timing.source_sha256", result["inputs"])
        baseline = real(result)
        self.assertEqual(baseline["audited_branch_reserves"]["real"]["computed_retained_weight"], 8)
        self.assertTrue(baseline["audited_branch_reserves"]["real"]["source_brackets_audited"])
        arm = self.a["outer"]["real"]
        document = json.loads((self.directory / arm["evidence_sha256"]).read_bytes())
        action_pin = next(iter(document["nodes"][0]["actions"]))
        if occurrences:
            table = document["nodes"][0]["actions"][action_pin]
            for side, weight in (("left", 1), ("right", 2)):
                table[side][0]["weight"] = weight
                table[side].append({**table[side][0]})
            table["joint"][0]["weight"] = 2
            table["joint"].append({"left": 2, "right": 2, "weight": 2, "continuation": 1})
            update_branch(arm, document, old_pin=arm["evidence_sha256"])
            arm["roots"][0]["reserve"] = 2
            endorse()
            selected_report = self.replay()
            self.assertEqual(selected_report["occurrence_timing_credit_proof_sha256"], self.sha(check.OCCURRENCE_TIMING_PROOF))
            credited = real(selected_report)
            reserve = credited["audited_branch_reserves"]["real"]
            self.assertEqual(reserve["timing_credit_scope"], "original_occurrences")
            self.assertEqual(reserve["computed_retained_weight"], 4)
            self.assertEqual(credited["price"]["outer"]["real"], {"total": 12, "retained": 4, "loss": "2/3"})
            self.assertEqual(check.Fraction(credited["price"]["raw_gap_upper"])
                             - check.Fraction(baseline["price"]["raw_gap_upper"]), check.Fraction(1, 3))
            for side in ("left", "right"):
                invalid = deepcopy(document)
                invalid["nodes"][0]["actions"][action_pin]["joint"][-1][side] = 0
                update_branch(arm, invalid, old_pin=arm["evidence_sha256"])
                endorse()
                with self.assertRaisesRegex(ValueError, f"changes an original {side} occurrence marginal"):
                    self.replay()
            scope = update_branch(arm, document, old_pin=arm["evidence_sha256"])
            body["actions"][scope]["right"][0] = None
            endorse()
            with self.assertRaisesRegex(ValueError, "reserve exceeds audited conditional continuation credit"):
                self.replay()
            body["actions"][scope]["right"][0] = deepcopy(body["actions"][scope]["left"][0])
            body["actions"][check.TIMING["action_key"](check.PRICING, arm["evidence_sha256"], 0, action_pin)] = (
                body["actions"].pop(scope))
            endorse()
            with self.assertRaisesRegex(ValueError, "reserve exceeds audited conditional continuation credit"):
                self.replay()
            return
        crossed = deepcopy(document)
        crossed["nodes"][1]["public_history_sha256"] = crossed["nodes"][0]["public_history_sha256"]
        with self.assertRaisesRegex(ValueError, "crosses the original public projection"):
            prepare(crossed, 0, action_pin, [1], public_replies=policy["public_replies"])
        malformed = deepcopy(document)
        malformed["nodes"][0]["actions"][action_pin]["joint"][0]["weight"] -= 1
        malformed["nodes"][0]["actions"][action_pin]["joint"][1]["weight"] += 1
        update_branch(arm, malformed, old_pin=arm["evidence_sha256"])
        endorse()
        with self.assertRaisesRegex(ValueError, "changes an original conditional marginal"):
            self.replay()
        update_branch(arm, document, old_pin=arm["evidence_sha256"])

        action = next(iter(document["nodes"][0]["actions"].values()))
        action["left"].append({**action["left"][0], "weight": 0})
        update_branch(arm, document, old_pin=arm["evidence_sha256"])
        endorse()
        self.assertEqual(real(self.replay())["audited_branch_reserves"]["real"]["computed_retained_weight"], 8)

        # Preserve the marginal. The joint still names only the first copy of the complete reply.
        action["left"][0]["weight"] = 1
        action["left"][2]["weight"] = 1
        scope = update_branch(arm, document, old_pin=arm["evidence_sha256"])
        endorse()
        with self.assertRaisesRegex(ValueError, "reserve exceeds audited conditional continuation credit"):
            self.replay()
        arm["roots"][0]["reserve"] = 0
        endorse()
        conservative = real(self.replay())
        self.assertEqual(conservative["audited_branch_reserves"]["real"]["computed_retained_weight"], 0)
        self.assertEqual(conservative["price"]["outer"]["real"]["total"], baseline["price"]["outer"]["real"]["total"])

        ready = body["actions"][scope]["left"][0]
        for incomplete in ({**ready, "latest_ns": 22}, {**ready, "done_reply_sha256": self.put(b"wrong full reply")}):
            body["actions"][scope]["left"][2] = incomplete
            endorse()
            self.assertEqual(real(self.replay())["audited_branch_reserves"]["real"]["computed_retained_weight"], 0)
        pending = {**ready, "earliest_ns": 22, "latest_ns": None, "returned_ns": None,
                   "pending_reply_sha256": ready["done_reply_sha256"], "done_reply_sha256": None}
        for sample in (ready, pending):
            body["actions"][scope]["left"][2] = sample
            endorse()
            self.assertEqual(real(self.replay())["audited_branch_reserves"]["real"]["computed_retained_weight"], 8)
        body["actions"][scope]["left"][2] = {**pending, "earliest_ns": pending["sample_ns"]}
        endorse()
        self.assertEqual(real(self.replay())["audited_branch_reserves"]["real"]["computed_retained_weight"], 0)

        body["context"]["profile_sha256"] = "0" * 64
        endorse()
        with self.assertRaisesRegex(ValueError, "different experiment or source"):
            self.replay()
        body["context"]["profile_sha256"] = self.config["profile_sha256"]

        body["actions"]["12" * 32] = body["actions"].pop(scope)
        endorse()
        with self.assertRaisesRegex(ValueError, "unselected original branch action"):
            self.replay()
        selected["signature_sha256"] = self.put(b"not the observer signature")
        self.config["timing_assignment_sha256"] = self.put(check.PRICING.canonical(selected))
        with self.assertRaisesRegex(ValueError, "signature"):
            self.replay()

    def test_signed_ticket_bracket_replays_native_clock_and_complete_reply(self):
        self.check_signed_ticket_bracket(public_header=False)

    def test_signed_ticket_bracket_replays_public_header_without_ciphertext(self):
        self.check_signed_ticket_bracket(public_header=True)

    def check_signed_ticket_bracket(self, public_header):
        policy = self.audited_original_policy()
        route, cut, canonical, sign, observer, public_key = self.native_cut_fixture("returned_response", public_header=public_header)
        native = check.NATIVE_TIMING
        source = {name: route[name] for name in ("route_witness_sha256", "current_request", "current_lane")}
        fmt = native["HEADER_FORMAT"] if public_header else native["FORMAT"]
        source_pin = self.put(check.PRICING.canonical({"format": fmt, **source}))
        public, complete, clock = native["observation_records"](route["route_witness_sha256"], cut)
        self.assertEqual(public["packet_receive"]["returned"], {"kind": "bytes", "bytes_hex": "0000f01e"})
        public_pin, reply_pin, clock_pin = (self.put(check.PRICING.canonical(value))
                                           for value in (public, complete, clock))
        observed = public["timing"]
        sample = {"native_return_sha256": source_pin, "observation_sha256": self.put(canonical(cut)),
                  "clock_sha256": clock_pin, "sample_ns": observed["sample_ns"], "earliest_ns": observed["entry_ns"],
                  "latest_ns": observed["returned"]["after_ns"], "returned_ns": observed["returned"]["after_ns"],
                  "pending_reply_sha256": None, "done_reply_sha256": reply_pin}
        self.config["proof_mode"] = "optional_ticket"
        self.config["proof_sha256"] = self.sha(check.THEOREMS["optional_ticket"] / "evidence.json")
        for config in (self.a, self.b):
            for arm in config["outer"].values():
                arm["roots"][0]["reserve"] = 0
        arm = self.a["outer"]["real"]
        arm["roots"][0]["reserve"] = 4
        document = json.loads((self.directory / arm["evidence_sha256"]).read_bytes())
        root, child = document["nodes"]
        tables = next(iter(root["actions"].values()))
        timing_source = self.put(b"reviewed timing replay source fixture")

        def endorse(native_sample, public_digest, ticket, reply_digest=reply_pin):
            action = self.put(check.PRICING.canonical({"format": native["ACTION"], "signal_hex": "ab", "ticket": ticket}))
            view = root["public_history_sha256"]
            for side in ("left", "right"):
                tables[side][0]["reply_sha256"] = reply_digest
            root["actions"] = {action: tables}
            child["history_sha256"] = check.BRANCH["history_after"](check.PRICING, root["history_sha256"], action, reply_digest)
            child["public_history_sha256"] = check.BRANCH["public_history_after"](check.PRICING, view, action, public_digest)
            branch = self.put(check.PRICING.canonical(document))
            arm["evidence_sha256"] = branch
            policy["choices"][self.first][view] = action
            policy["public_replies"][reply_digest] = public_digest
            self.config["host_policy_sha256"] = self.put(check.PRICING.canonical(policy))
            context = {name: self.config[name] for name in ("profile_sha256", "proof_sha256", "host_law_sha256",
                                                          "host_policy_sha256", "shared")}
            key = check.TIMING["action_key"](check.PRICING, branch, 0, action)
            other = {name: sample[name] for name in check.TIMING["SAMPLE_FIELDS"]}
            payload = {"format": check.TIMING["STATEMENT"], "context": {**context, "population_audit_sha256": None},
                       "source_sha256": timing_source, "actions": {key: {"left": [native_sample, None],
                                                                         "right": [other, None]}}}
            raw = check.PRICING.canonical(payload)
            signature = self.directory / "native-timing-assignment.sig"
            sign(observer, raw, signature)
            selection = {"format": check.TIMING["FORMAT"], "source_sha256": timing_source,
                         "observer_key_sha256": self.put(public_key.read_bytes()), "statement_sha256": self.put(raw),
                         "signature_sha256": self.put(signature.read_bytes())}
            self.config["timing_assignment_sha256"] = self.put(check.PRICING.canonical(selection))
            for tape, config in ((self.first, self.a), (self.second, self.b)):
                self.config["price_requests"][tape] = self.put(check.PRICING.canonical(config))

        ticket = public["packet_receive"]["ticket"]
        endorse(sample, public_pin, ticket)
        audit = self.replay()["fixed_tape_certificates"][self.first]["audited_branch_reserves"]["real"]
        self.assertEqual(audit["computed_retained_weight"], 8)
        self.assertIn(f"original_timing.native_return.{source_pin}", audit["evidence"])
        for change in ({"sample_ns": sample["sample_ns"] + 1}, {"clock_sha256": self.put(b"another clock")}):
            endorse({**sample, **change}, public_pin, ticket)
            with self.assertRaisesRegex(ValueError, "differs from the original native observation"):
                self.replay()
        endorse(sample, self.put(b"wrong public projection"), ticket)
        with self.assertRaisesRegex(ValueError, "different complete reply or its public projection"):
            self.replay()
        wrong = self.put(check.PRICING.canonical({**complete, "environment": ["private suffix"]}))
        endorse(sample, public_pin, ticket, reply_digest=wrong)
        with self.assertRaisesRegex(ValueError, "different complete reply or its public projection"):
            self.replay()
        endorse(sample, public_pin, {**ticket, "offset": 1})
        with self.assertRaisesRegex(ValueError, "differs from the original native receive ticket"):
            self.replay()

    def test_signed_tester_costs_cover_exact_tape_and_repeated_work(self):
        policy = self.audited_original_policy()
        self.config["proof_mode"] = "optional_ticket"
        self.config["proof_sha256"] = self.sha(check.THEOREMS["optional_ticket"] / "evidence.json")
        key = self.directory / "cost-key.pem"
        public = self.directory / "cost-observer.pem"
        subprocess.run(["openssl", "genpkey", "-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:prime256v1",
                        "-out", key], check=True, capture_output=True)
        subprocess.run(["openssl", "pkey", "-in", key, "-pubout", "-out", public], check=True, capture_output=True)
        records = {}
        for tape, config in ((self.first, self.a), (self.second, self.b)):
            cost = check.TESTER_COST
            records[tape] = {"format": cost["FORMAT"],
                             "context": cost["scope"](self.config, policy, tape, config, check.PRICING),
                             "callbacks": {"choose": 2, "receive": 3, "test": 5},
                             "roles": {role: {"tester_invocations": 2, "overhead": dict(zip(cost["OVERHEAD"], range(1, 6)))}
                                       for role in check.PRICING.LEAVES}}

        def endorse(missing_tape=False, cross_cost=False, unit="fixture steps"):
            assignments = {}
            for tape, config in ((self.first, self.a), (self.second, self.b)):
                pin = self.put(check.PRICING.canonical(records[tape]))
                config["limits"]["evidence_sha256"] = pin
                self.config["price_requests"][tape] = self.put(check.PRICING.canonical(config))
                assignments[tape] = pin
            if missing_tape:
                assignments.pop(self.second)
            if cross_cost:
                assignments[self.first] = assignments[self.second]
            body = {"format": check.COST_ENDORSEMENT, "time_unit": unit, "costs": assignments}
            raw = check.PRICING.canonical(body)
            path = self.directory / "cost-endorsement.json"
            signature = self.directory / "cost.sig"
            path.write_bytes(raw)
            subprocess.run(["openssl", "dgst", "-sha256", "-sign", key, "-out", signature, path],
                           check=True, capture_output=True)
            selected = {"format": check.COST_SELECTION, "observer_key_sha256": self.put(public.read_bytes()),
                        "statement_sha256": self.put(raw), "signature_sha256": self.put(signature.read_bytes())}
            self.config["tester_cost_qualification_sha256"] = self.put(check.PRICING.canonical(selected))

        endorse()
        report = self.replay()["fixed_tape_certificates"][self.first]["audited_tester_cost"]
        self.assertEqual(report["max_complete_modeled_work"], 85)
        self.assertEqual(report["callbacks_per_invocation"], {"choose": 6, "receive": 6, "test": 1})
        for options, message in (({"missing_tape": True}, "exact positive-weight original tape support"),
                                 ({"cross_cost": True}, "pricing limits differ"),
                                 ({"unit": "another unit"}, "pricing limits differ")):
            endorse(**options)
            with self.assertRaisesRegex(ValueError, message):
                self.replay()
        for role in records[self.first]["roles"].values():
            role["tester_invocations"] = 3
        endorse()
        with self.assertRaisesRegex(ValueError, "omits qualified tester work"):
            self.replay()

    def test_complete_action_audit_takes_the_minimum_across_allowed_actions(self):
        policy = self.audited_original_policy()
        self.config["proof_mode"] = "optional_ticket"
        self.config["proof_sha256"] = self.sha(check.THEOREMS["optional_ticket"] / "evidence.json")
        key = self.directory / "action-key.pem"
        public = self.directory / "action-observer.pem"
        subprocess.run(["openssl", "genpkey", "-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:prime256v1",
                        "-out", key], check=True, capture_output=True)
        subprocess.run(["openssl", "pkey", "-in", key, "-pubout", "-out", public], check=True, capture_output=True)
        view = policy["initial_public_history_sha256"]
        read = policy["choices"][self.first][view]
        wait = self.put(b"other authorized action waits with zero continuation credit")

        def endorse(actions):
            context = {name: self.config[name] for name in ("profile_sha256", "proof_sha256", "host_law_sha256",
                                                          "host_policy_sha256", "shared")}
            payload = {"format": check.ACTION_SUPPORT["STATEMENT"], "actions": actions,
                       "context": {**context, "population_audit_sha256": None}}
            path = self.directory / "actions.json"
            signature = self.directory / "actions.sig"
            path.write_bytes(check.PRICING.canonical(payload))
            subprocess.run(["openssl", "dgst", "-sha256", "-sign", key, "-out", signature, path],
                           check=True, capture_output=True)
            selection = {"format": check.ACTION_SUPPORT["FORMAT"], "statement_sha256": self.put(path.read_bytes()),
                         "signature_sha256": self.put(signature.read_bytes()), "observer_key_sha256": self.put(public.read_bytes())}
            self.config["all_action_support_sha256"] = self.put(check.PRICING.canonical(selection))

        prepare = runpy.run_path(str(check.PROOF / "padded-v2-reply-reserves/prepare_branch.py"))["prepare"]
        plans = [{read: {"eligible_children": [1], "blocked_replies": []}}, {}]
        for tape, config in ((self.first, self.a), (self.second, self.b)):
            for arm in config["outer"].values():
                branch = json.loads((self.directory / arm["evidence_sha256"]).read_bytes())
                branch["nodes"][0]["actions"][read]["joint"] = []
                prepared = prepare(branch, plans, {view: [read]}, policy["public_replies"])
                self.assertEqual(prepared["root_reserves"], [4])
                self.assertEqual(prepared["computed_retained_weight"], 8)
                arm["evidence_sha256"] = self.put(check.PRICING.canonical(prepared["branch"]))
            self.config["price_requests"][tape] = self.put(check.PRICING.canonical(config))
        endorse({view: [read]})
        result = self.replay()
        self.assertEqual(result["all_policy_action_proof_sha256"], self.sha(check.ALL_POLICY_ACTION))
        self.assertEqual(result["all_policy_application_proof_sha256"], self.sha(check.ALL_POLICY_APPLICATION))
        fixed = result["fixed_tape_certificates"][self.first]["audited_branch_reserves"]["real"]
        self.assertEqual(fixed["computed_retained_weight"], 8)
        self.assertEqual(fixed["exterior_action_scope"], "all_allowed_public_actions")
        priced = result["fixed_tape_certificates"][self.first]["price"]["outer"]["real"]
        self.assertEqual(priced["loss"], "1/3")
        arm = self.a["outer"]["real"]
        arm["roots"][0]["reserve"] = 3
        self.config["price_requests"][self.first] = self.put(check.PRICING.canonical(self.a))
        lower_reserve = self.replay()["fixed_tape_certificates"][self.first]
        self.assertEqual(lower_reserve["audited_branch_reserves"]["real"]["computed_retained_weight"], 8)
        self.assertEqual(lower_reserve["price"]["outer"]["real"]["loss"], "1/2")
        arm["roots"][0]["reserve"] = 4
        self.config["price_requests"][self.first] = self.put(check.PRICING.canonical(self.a))
        endorse({view: [read, wait]})
        with self.assertRaisesRegex(ValueError, "does not cover the exact allowed public actions"):
            self.replay()
        absent = self.put(b"original state after the selected alternate wait")
        zero = {"successor_sha256": absent, "reply_sha256": None, "weight": 1}
        for tape, config in ((self.first, self.a), (self.second, self.b)):
            for arm in config["outer"].values():
                branch = json.loads((self.directory / arm["evidence_sha256"]).read_bytes())
                branch["nodes"][0]["actions"][wait] = {"left": [zero], "right": [zero], "joint": [
                    {"left": 0, "right": 0, "weight": 1, "continuation": None}]}
                arm["evidence_sha256"] = self.put(check.PRICING.canonical(branch))
            self.config["price_requests"][tape] = self.put(check.PRICING.canonical(config))
        with self.assertRaisesRegex(ValueError, "reserve exceeds audited conditional continuation credit"):
            self.replay()
        for tape, config in ((self.first, self.a), (self.second, self.b)):
            for arm in config["outer"].values():
                arm["roots"][0]["reserve"] = 0
            self.config["price_requests"][tape] = self.put(check.PRICING.canonical(config))
        policy["choices"][self.first][view] = None
        self.config["host_policy_sha256"] = self.put(check.PRICING.canonical(policy))
        endorse({view: [read, wait]})
        fixed = self.replay()["fixed_tape_certificates"][self.first]["audited_branch_reserves"]["real"]
        self.assertEqual(fixed["computed_retained_weight"], 0)
        self.assertEqual(fixed["nodes_without_complete_action_scope"], 0)
        endorse({})
        missing = self.replay()["fixed_tape_certificates"][self.first]["audited_branch_reserves"]["real"]
        self.assertEqual(missing["computed_retained_weight"], 0)
        self.assertEqual(missing["nodes_without_complete_action_scope"], 1)

    def test_omitted_original_action_cannot_be_replaced_with_another(self):
        source = self.audited_original_policy()
        view = source["initial_public_history_sha256"]
        source["choices"][self.first][view] = self.put(b"actual host waits at this public view")
        self.config["host_policy_sha256"] = self.put(check.PRICING.canonical(source))
        with self.assertRaisesRegex(ValueError, "reserve exceeds audited conditional continuation credit"):
            self.replay()
        source["choices"][self.first].pop(view)
        self.config["host_policy_sha256"] = self.put(check.PRICING.canonical(source))
        with self.assertRaisesRegex(ValueError, "reserve exceeds audited conditional continuation credit"):
            self.replay()

    def test_explicit_original_stop_keeps_full_branch_volume(self):
        source = self.audited_original_policy()
        view = source["initial_public_history_sha256"]
        source["choices"][self.first][view] = None
        self.config["host_policy_sha256"] = self.put(check.PRICING.canonical(source))
        for arm in self.a["outer"].values():
            document = json.loads((self.directory / arm["evidence_sha256"]).read_bytes())
            document["nodes"][0]["actions"] = {}
            arm["roots"][0]["reserve"] = 6
            arm["evidence_sha256"] = self.put(check.PRICING.canonical(document))
        self.config["price_requests"][self.first] = self.put(check.PRICING.canonical(self.a))
        result = self.replay()["fixed_tape_certificates"][self.first]
        self.assertEqual(result["audited_branch_reserves"]["real"]["computed_retained_weight"], 12)
        self.assertEqual(result["price"]["outer"]["real"]["loss"], "0")

    def test_distinct_private_replies_keep_one_shared_public_policy_choice(self):
        source = self.audited_original_policy()
        arm = self.a["outer"]["real"]
        document = json.loads((self.directory / arm["evidence_sha256"]).read_bytes())
        root, first = document["nodes"]
        action, table = next(iter(root["actions"].items()))
        left, right = table["left"][0], table["right"][0]
        complete = self.put(b"same public reply, different authorized private delivery")
        source["public_replies"][complete] = source["public_replies"][left["reply_sha256"]]
        source["choices"][self.first][first["public_history_sha256"]] = None
        second = {**first,
                  "history_sha256": check.BRANCH["history_after"](
                      check.PRICING, root["history_sha256"], action, complete)}
        root["depth"] = document["depth"] = arm["depth"] = 2
        first["depth"] = second["depth"] = 1
        document["nodes"].append(second)
        for orientation, initial in (("left", left), ("right", right)):
            initial["weight"] = 1
            table[orientation] = [initial, {**initial, "reply_sha256": complete}]
        table["joint"] = [{"left": 0, "right": 0, "weight": 1, "continuation": 1},
                          {"left": 1, "right": 1, "weight": 1, "continuation": 2}]
        arm["roots"][0]["reserve"] = 36
        arm["evidence_sha256"] = self.put(check.PRICING.canonical(document))
        self.config["price_requests"][self.first] = self.put(check.PRICING.canonical(self.a))
        self.config["host_policy_sha256"] = self.put(check.PRICING.canonical(source))
        result = self.replay()["fixed_tape_certificates"][self.first]
        self.assertEqual(result["audited_branch_reserves"]["real"]["computed_retained_weight"], 72)

    def test_compact_branch_rejects_crossed_marginal_and_absent_edge(self):
        self.audited_branches()
        arm = self.a["outer"]["real"]
        original = json.loads((self.directory / arm["evidence_sha256"]).read_bytes())

        switched = deepcopy(original)
        action = next(iter(switched["nodes"][0]["actions"].values()))
        action["right"][0]["weight"] = 2
        action["right"][1]["weight"] = 4
        arm["evidence_sha256"] = self.put(check.PRICING.canonical(switched))
        self.config["price_requests"][self.first] = self.put(check.PRICING.canonical(self.a))
        with self.assertRaisesRegex(ValueError, "changes an original conditional marginal"):
            self.replay()

        invented = original
        action = next(iter(invented["nodes"][0]["actions"].values()))
        action["joint"][1]["continuation"] = 1
        arm["evidence_sha256"] = self.put(check.PRICING.canonical(invented))
        self.config["price_requests"][self.first] = self.put(check.PRICING.canonical(self.a))
        with self.assertRaisesRegex(ValueError, "lacks a matched complete reply"):
            self.replay()

    def test_optional_mode_conservatively_prices_the_original_coupling(self):
        self.config["proof_mode"] = "optional_ticket"
        with self.assertRaisesRegex(ValueError, "original coupling"):
            self.replay()
        self.audited_branches()
        self.config["proof_sha256"] = self.sha(check.THEOREMS["optional_ticket"] / "evidence.json")
        result = self.replay()
        self.assertEqual(result["proof_mode"], "optional_ticket")
        self.assertEqual(result["compact_credit_proof_sha256"], self.sha(check.OPTIONAL_CREDIT))
        self.assertEqual(result["compact_action_proof_sha256"], self.sha(check.OPTIONAL_ACTION))
        self.assertEqual(result["uniform_proof_sha256"], self.sha(check.OPTIONAL_UNIFORM))
        self.assertEqual(result["selected_attachment_proof_sha256"], self.sha(check.OPTIONAL_SELECTED))
        self.assertEqual(result["source_bracket_proof_sha256"], self.sha(check.OPTIONAL_BRACKET))

        arm = self.a["outer"]["real"]
        document = json.loads((self.directory / arm["evidence_sha256"]).read_bytes())
        lost_state = deepcopy(document)
        next(iter(lost_state["nodes"][0]["actions"].values()))["right"][1]["successor_sha256"] = None
        arm["evidence_sha256"] = self.put(check.PRICING.canonical(lost_state))
        self.config["price_requests"][self.first] = self.put(check.PRICING.canonical(self.a))
        with self.assertRaisesRegex(ValueError, "state used by its returned or absent ballot"):
            self.replay()

        action = next(iter(document["nodes"][0]["actions"].values()))
        reply = action["left"][0]["reply_sha256"]
        action["left"][0]["weight"] = 1
        action["left"].append({"successor_sha256": self.put(b"ambiguous continuation"), "reply_sha256": reply,
                               "weight": 1})
        action["joint"][0]["weight"] = 1
        action["joint"].append({"left": 2, "right": 0, "weight": 1, "continuation": None})
        arm["evidence_sha256"] = self.put(check.PRICING.canonical(document))
        self.config["price_requests"][self.first] = self.put(check.PRICING.canonical(self.a))
        with self.assertRaisesRegex(ValueError, "one original successor per arm"):
            self.replay()

    def routed_witness_fixture(self):
        sys.modules.pop("check")
        self.addCleanup(sys.modules.__setitem__, "check", check)
        source = check.PROOF / "padded-native-v2-serial-qualification"
        sys.path.insert(0, str(source))
        try:
            helpers = runpy.run_path(str(source / "test_qualify.py"))
        finally:
            sys.path.remove(str(source))
        qual = helpers["qualify"]
        operator, operator_key, operator_pin = helpers["key"](self.directory, "release-operator")
        observer, observer_key, observer_pin = helpers["key"](self.directory, "release-observer")
        archive = helpers["ARCHIVE"]
        client = self.directory / "client"
        policy = self.directory / "policy.json"
        policy_signature = policy.with_suffix(".json.sig")
        client.write_bytes(lzma.decompress((archive.parent / "nitro-client-x86.xz").read_bytes()))
        policy.write_bytes((archive / "policy.json").read_bytes())
        helpers["sign"](operator, policy.read_bytes(), policy_signature)
        identity = {"address": 19, "launch_id": "i-0123456789abcdef0-enc1", "port": 8000, "relay_pid": 19,
                    "relay_start_ticks": 124, "enclave_cid": 44,
                    "expected_operator_spki": operator_pin, "expected_observer_spki": observer_pin}
        files = {"client": client, "policy": policy, "operator_key": operator_key, "observer_key": observer_key}
        installation = self.directory / "installation.sig"
        statement = qual.installation(**identity, **files)
        helpers["sign"](operator, statement, installation)
        relay = json.loads(statement)["relay"]
        challenge = bytes(range(32))
        add = qual.STOP["tcp"]
        log = add.Log()
        rows = []
        header = b"\0\0\0\x20"
        for ordinal, (leg, method, data, before, after) in enumerate([
            (add.CLIENT, "recv", header, 0, 1),
            (add.CLIENT, "recv", challenge, 2, 3),
            (add.RELAY, "send", header + challenge, 4, 7),
        ]):
            log.returned(leg, method, len(data), data, before, after)
            rows.append({"ordinal": ordinal, "leg": leg, "method": method, "demand": len(data),
                         "transferred_hex": data.hex(), "ending": None})
        sockets = self.directory / "returns.json"
        sockets.write_bytes(qual.GATE.canonical(log.archive()))
        capture = self.directory / "capture.json"
        capture.write_bytes(qual.GATE.canonical({
            "schema": "fv-zdr/native-v2-serial-capture/v1", "platform": "linux-x86_64",
            "clock": "original-observer-monotonic-elapsed-ns", "address": identity["address"],
            "launch_id": identity["launch_id"], "challenge": challenge.hex(),
            "client_sha256": qual.BASE["launcher"].CLIENT, "policy_sha256": qual.BASE["launcher"].POLICY,
            "profile_sha256": qual.capture_sources(), "socket_returns_sha256": self.sha(sockets),
            "stop_before_ns": 8, "stop_after_ns": 9, "ownership_checks": [], "observations": [],
            "input_mode": "protected_fd", "completed_fixture": False,
            "serial": {"address": identity["address"], "epoch": identity["launch_id"],
                       "returned": rows, "outstanding": None, "ending": "stopped"},
            "relay_custody": {
                "pid": relay["pid"], "start_ticks": relay["start_ticks"],
                "executable_sha256": relay["executable_sha256"], "enclave_cid": 44, "guest_port": 5000,
                "binding": {"local_fd": 4, "local_identity": [4, 18], "local_address": ["127.0.0.1", 5222],
                            "relay_address": ["127.0.0.1", 8000], "relay_inode": 22, "relay_fds": [7, 8]},
                "enrollment_ns": [0, 0], "checks": [[2, "send", 36, 5, 6]],
                "vsock_binding": {"socket": {"identity": [4, 24], "cookie": 30, "local": [3, 7000],
                                             "peer": [44, 5000]}, "relay_fds": [9, 10]},
            },
        }))
        identity["challenge"] = challenge.hex()
        files.update(installation_signature=installation, socket_returns=sockets, serial_capture=capture)
        expected = qual.qualify(**identity, **files)
        endorsement = self.directory / "observer.sig"
        helpers["sign"](observer, expected, endorsement)
        files.update(observer_signature=endorsement, policy_signature=policy_signature)
        request = {"format": "fv-zdr/padded-v2-serial-route-witness/v1", "enrollment": identity,
                   "files": {field: self.put(path.read_bytes()) for field, path in files.items()}}
        launch = {"EnclaveID": identity["launch_id"], "EnclaveCID": identity["enclave_cid"], "ProcessID": 57}
        request["files"]["launch"] = self.put(qual.GATE.canonical(launch))
        self.config["serial_witness_sha256"] = self.put(check.PRICING.canonical(request))
        result = self.replay()
        verified = result["verified_serial_witness"]
        self.assertEqual(verified["statement_sha256"], check.PRICING.digest(expected))
        self.assertEqual((verified["enclave_cid"], verified["guest_port"], verified["reached_upstream_samples"]),
                         (44, 5000, 1))
        self.assertEqual(result["release_status"], "requires_independent_qualification")

        custody = runpy.run_path(str(check.PROOF / "padded-native-serial-launch-custody/custody.py"))
        review = json.loads(expected)
        claim = self.put(custody["lease_payload"](review["authorized_installation"],
                                                  review["installation_signature_sha256"], request["files"]["launch"]))
        inventory = b"[]"
        retirement = self.directory / "retire.sig"
        helpers["sign"](observer, custody["retirement_payload"](identity["launch_id"], claim, inventory), retirement)
        request["files"].update(launch_claim=claim, retirement_inventory=self.put(inventory),
                                retirement_signature=self.put(retirement.read_bytes()))
        self.config["serial_witness_sha256"] = self.put(check.PRICING.canonical(request))
        self.assertEqual(self.replay()["verified_serial_witness"]["verified_retirement"]["claim_sha256"], claim)

        ready = runpy.run_path(str(check.PROOF / "padded-native-serial-launch-readiness/readiness.py"))
        before = self.put(b"[]")
        running_document = [{**launch, "Flags": "NONE", "State": "RUNNING",
                             "Measurements": review["authorized_installation"]["selected_fixed_profile"]["pcrs"]}]
        running = self.put(qual.GATE.canonical(running_document))
        work = self.directory / "ready-qualification"
        work.mkdir()
        readiness_inputs = {name: value for name, value in identity.items() if name != "challenge"}
        readiness_inputs.update({name: files[name] for name in
                                 ("client", "policy", "operator_key", "observer_key", "installation_signature")})
        readiness = ready["setup"](work, **readiness_inputs, before=self.directory / before,
            launch=self.directory / request["files"]["launch"], running=self.directory / running,
            expected_before_sha256=before, expected_launch_sha256=request["files"]["launch"],
            expected_running_sha256=running)
        readiness["listener_sample"] = {"pid": relay["pid"], "start_ticks": relay["start_ticks"],
                                        "executable_sha256": relay["executable_sha256"],
                                        "listener": {"port": relay["port"], "inode": 25, "fd": 3},
                                        "monotonic_bracket_ns": [20, 21]}
        ready_bytes = qual.GATE.canonical(readiness)
        ready_signature = self.directory / "ready.sig"
        helpers["sign"](observer, ready_bytes, ready_signature)
        request["files"].update(readiness_before=before, readiness_running=running,
                                readiness_statement=self.put(ready_bytes),
                                readiness_signature=self.put(ready_signature.read_bytes()))
        self.config["serial_witness_sha256"] = self.put(check.PRICING.canonical(request))
        stages = self.replay()["verified_serial_witness"]
        self.assertEqual(stages["verified_readiness"]["lease_claim_sha256"], claim)
        self.assertEqual(stages["verified_retirement"]["claim_sha256"], claim)
        return (request, running_document, running, qual.GATE.canonical, identity, stages,
                helpers["sign"], observer, observer_key)

    def test_routed_witness_replays_both_endorsements_and_binds_the_launch(self):
        request, running_document, running, canonical, identity, *_ = self.routed_witness_fixture()
        changed_measurements = {**running_document[0]["Measurements"], "PCR0": "0" * 96}
        request["files"]["readiness_running"] = self.put(
            canonical([{**running_document[0], "Measurements": changed_measurements}]))
        self.config["serial_witness_sha256"] = self.put(check.PRICING.canonical(request))
        with self.assertRaisesRegex(ValueError, "measurements differ from the operator-approved policy"):
            self.replay()
        request["files"]["readiness_running"] = running

        request["files"]["retirement_inventory"] = self.put(
            canonical([{"EnclaveID": identity["launch_id"]}]))
        self.config["serial_witness_sha256"] = self.put(check.PRICING.canonical(request))
        with self.assertRaisesRegex(ValueError, "still present in the trusted inventory"):
            self.replay()

        request["files"]["launch"] = self.put(canonical(
            {"EnclaveID": identity["launch_id"], "EnclaveCID": 45}))
        self.config["serial_witness_sha256"] = self.put(check.PRICING.canonical(request))
        with self.assertRaisesRegex(ValueError, "different selected launch or CID"):
            self.replay()

    def test_signed_release_review_joins_original_custody_laws_costs_and_primitives(self):
        self.check_signed_release_review(with_journal_overlap=True)

    def test_signed_arm_law_native_cut_rates_match_replayed_original_mass(self):
        self.check_signed_release_review(with_native_cut_rates=True)

    def test_signed_packet_sampling_plan_uses_original_occurrences_and_witnesses(self):
        self.check_signed_release_review(with_packet_sampling_plan=True, with_audited_exterior=True)

    def test_signed_all_policy_bound_uses_only_qualified_audited_exterior(self):
        self.check_signed_release_review(with_audited_exterior=True)

    def test_signed_host_law_intervals_charge_off_support_and_bind_qualification(self):
        self.check_signed_release_review(with_host_law_intervals=True)

    def test_signed_execution_law_transfer_prices_both_arms_and_host_intervals(self):
        self.check_signed_release_review(with_execution_law_transfer=True)

    def test_signed_execution_kernel_graph_tracks_reachable_matching_mass(self):
        self.check_signed_release_review(with_execution_kernel_graph=True)

    def test_signed_installed_response_preserves_endpoint_charges_and_original_tape_weights(self):
        self.check_signed_release_review(with_audited_exterior=True, with_installed_response=True)

    def test_signed_private_environment_mixture_replays_host_weighted_components(self):
        self.check_signed_release_review(with_audited_exterior=True, with_environment_mixture=True)

    def check_signed_release_review(self, with_native_cut_rates=False, with_packet_sampling_plan=False,
                                    with_audited_exterior=False, with_host_law_intervals=False,
                                    with_execution_law_transfer=False, with_execution_kernel_graph=False,
                                    with_journal_overlap=False, with_installed_response=False,
                                    with_environment_mixture=False):
        *_, witness, sign, observer, observer_key = self.routed_witness_fixture()
        policy = self.audited_original_policy()
        self.config["proof_mode"] = "optional_ticket"
        self.config["proof_sha256"] = self.sha(check.THEOREMS["optional_ticket"] / "evidence.json")
        self.config["qualification_mode"] = "signed_review"
        for config in (self.a, self.b):
            for arm in config["outer"].values():
                arm["depth"] = 0
        self.bind_cut_certificates()
        population_pin = self.config["population_audit_sha256"]
        population = check.AUDIT["original_population"](
            json.loads((self.directory / population_pin).read_bytes()), self.shared, check.PRICING)
        key_pin = self.put(observer_key.read_bytes())
        packet = check.PACKET_BALLOT
        positive = next(pin for pin, weight in population if weight)
        zero = next(pin for pin, weight in population if not weight)
        lowered_indices = (0, 3)  # Two original occurrences of the first conditional atom.
        if with_audited_exterior:
            for config, orientation in ((self.a, "real"), (self.b, "ideal")):
                claim = config["partial_packet"][orientation]
                attachment = json.loads((self.directory / claim["evidence_sha256"]).read_bytes())
                attachment["kernels"][positive][0]["reserve"] = 0
                claim["evidence_sha256"] = self.put(check.PRICING.canonical(attachment))
                for index in lowered_indices:
                    root = config["outer"][orientation]["roots"][index]
                    self.assertEqual(root, {"weight": 1, "reserve": 1})
                    root["reserve"] = 0
        if with_native_cut_rates:
            source, projection, canonical, sign_cut, cut_observer, _ = self.native_cut_fixture("terminal_receive")
            claim = self.a["partial_packet"]["real"]
            attachment = json.loads((self.directory / claim["evidence_sha256"]).read_bytes())
            atom = attachment["kernels"][positive][0]
            scope = json.loads((self.directory / atom["cut_certificate_sha256"]).read_bytes())
            scope.pop("typed_cut_sha256")
            native_pin = atom["cut_certificate_sha256"] = self.signed_cut_certificate(
                scope, source, self.put(canonical(projection)), canonical, sign_cut, cut_observer,
            )
            claim["evidence_sha256"] = self.put(check.PRICING.canonical(attachment))
            rates = {"terminal_receive": "1/2", "pending_receive": "1/4", "returned_response": "0", "other": "1/4"}
        test_cases, journal_pins = {}, {}
        for tape in (self.first, self.second):
            test_cases[tape], journal_pins[tape] = {}, {}
            for arm in check.ARMS:
                history = self.put(f"fixture original private journal for {tape}.{arm}".encode())
                journal = {"format": packet["JOURNAL"], "host_tape_sha256": tape, "packet_row_sha256": positive,
                           "orientation": arm, "history_sha256": history}
                journal_pins[tape][f"{arm}_journal_sha256"] = self.put(check.PRICING.canonical(journal))
                if tape == self.first or arm == "real":
                    test_cases[tape][history] = True
        native_edge = None
        if with_execution_kernel_graph:
            route, cut, canonical, edge_sign, edge_observer, edge_key = self.native_cut_fixture("returned_response")
            native = check.NATIVE_TIMING
            source = {key: route[key] for key in ("route_witness_sha256", "current_request", "current_lane")}
            descriptor = self.put(check.PRICING.canonical({"format": native["FORMAT"], **source}))
            public, complete, clock = native["observation_records"](route["route_witness_sha256"], cut)
            public_pin, reply, clock_pin = (self.put(check.PRICING.canonical(record))
                                            for record in (public, complete, clock))
            action = self.put(check.PRICING.canonical({"format": native["ACTION"], "signal_hex": "ab",
                                                        "ticket": public["packet_receive"]["ticket"]}))
            view = policy["initial_public_history_sha256"]
            policy["choices"][self.first][view] = action
            policy["public_replies"][reply] = public_pin
            initial = next(iter(test_cases[self.first]))
            history = self.put(check.PRICING.canonical([check.BRANCH["HISTORY"], initial, action, reply]))
            public_history = self.put(check.PRICING.canonical([check.BRANCH["PUBLIC_HISTORY"], view, action, public_pin]))
            test_cases[self.first][history] = False
            timing = cut["stopped"]["response"]
            after = timing["returned"]["after_ns"]
            sample = {"native_return_sha256": descriptor, "observation_sha256": self.put(canonical(cut)),
                      "clock_sha256": clock_pin, "sample_ns": timing["sample_ns"], "earliest_ns": timing["entry_ns"],
                      "latest_ns": after, "returned_ns": after, "pending_reply_sha256": None,
                      "done_reply_sha256": reply}
            native_edge = (sample, initial, history, public_history, edge_sign, edge_observer, edge_key)
        policy["terminal_test_sha256"] = self.put(check.PRICING.canonical({"format": packet["TEST"], "by_tape": test_cases}))
        self.config["host_policy_sha256"] = self.put(check.PRICING.canonical(policy))

        def signed(format_name, body, key_field="observer_key_sha256", **fields):
            raw = check.PRICING.canonical(body)
            signature = self.directory / "signed-release-fixture.sig"
            sign(observer, raw, signature)
            descriptor = {"format": format_name, key_field: key_pin, "statement_sha256": self.put(raw),
                          "signature_sha256": self.put(signature.read_bytes()), **fields}
            return self.put(check.PRICING.canonical(descriptor))

        timing_context = {name: self.config[name] for name in ("profile_sha256", "proof_sha256", "host_law_sha256",
                                                             "host_policy_sha256", "shared", "population_audit_sha256")}
        actions = check.ACTION_SUPPORT
        initial_view = policy["initial_public_history_sha256"]
        selected_action = policy["choices"][self.first][initial_view]
        self.config["all_action_support_sha256"] = signed(actions["FORMAT"], {
            "format": actions["STATEMENT"], "context": timing_context, "actions": {initial_view: [selected_action]},
        })
        timing_context["all_action_support_sha256"] = self.config["all_action_support_sha256"]
        source = self.put(b"fixture timing source")
        self.config["timing_assignment_sha256"] = signed(check.TIMING["FORMAT"], {
            "format": check.TIMING["STATEMENT"], "context": timing_context, "source_sha256": source, "actions": {},
        }, source_sha256=source)
        costs = {}
        qualified_roots = {}
        configs = {self.first: self.a, self.second: self.b}
        for tape, config in configs.items():
            for orientation, arm in config["outer"].items():
                branch = json.loads((self.directory / arm["evidence_sha256"]).read_bytes())
                root = branch["nodes"][0]
                branch.update(depth=0, nodes=[{**root, "depth": 0, "actions": {}}])
                claim = config["partial_packet"][orientation]
                original = json.loads((self.directory / claim["evidence_sha256"]).read_bytes())
                _, _, ids = check.AUDIT["replay"](original, orientation=orientation, tape_pin=tape,
                    population_pin=population_pin, population=population, arm=arm, claim=claim, pricing=check.PRICING)
                branch["roots"] = [{"attachment_sha256": pin, "node": 0, "weight": row["weight"]}
                                   for pin, row in zip(ids, arm["roots"], strict=True)]
                arm["evidence_sha256"] = self.put(check.PRICING.canonical(branch))
                node_fields = ("left_state_sha256", "right_state_sha256", "history_sha256", "public_history_sha256")
                root_authority = self.put(f"fixture original {tape}.{orientation} initial state-pair authority".encode())
                qualified_roots[arm["evidence_sha256"]] = {"attachment_law_sha256": claim["evidence_sha256"],
                    "roots": [{"attachment_sha256": row["attachment_sha256"], "node": row["node"],
                               **{field: root[field] for field in node_fields}, "authority_sha256": root_authority}
                              if row["weight"] else None for row in branch["roots"]]}
            cost = check.TESTER_COST
            per_tape = {"format": cost["FORMAT"], "context": cost["scope"](self.config, policy, tape, config, check.PRICING),
                        "callbacks": {kind: 1 for kind in cost["CALLBACKS"]},
                        "roles": {role: {"tester_invocations": 1, "overhead": dict.fromkeys(cost["OVERHEAD"], 1)}
                                  for role in check.PRICING.LEAVES}}
            costs[tape] = config["limits"]["evidence_sha256"] = self.put(check.PRICING.canonical(per_tape))
        self.config["tester_cost_qualification_sha256"] = signed(check.COST_SELECTION, {
            "format": check.COST_ENDORSEMENT, "time_unit": "fixture steps", "costs": costs,
        })
        def set_signed_roots():
            self.config["root_assignment_sha256"] = signed(check.ROOT_AUDIT["FORMAT"], {
                "format": check.ROOT_AUDIT["STATEMENT"], "context": timing_context, "branches": qualified_roots,
            })

        set_signed_roots()
        review = {"format": check.REVIEW["STATEMENT"], "primitive_reviewer_key_sha256": key_pin,
                  "lifecycle": check.REVIEW["lifecycle"](witness), "tapes": {},
                  "premises": {name: self.put(f"fixture {name}".encode()) for name in check.REVIEW["PREMISES"]}}
        primitive = check.PRIMITIVE_REVIEW
        for tape, config in configs.items():
            domains = check.PRICING.subject_scope(config)
            config["primitives"] = {role: {"upper": 1, "scope_sha256": domain["scope_sha256"],
                "evidence_sha256": self.put(f"fixture bound for {role}".encode()),
                "through_time": config["limits"]["complete_tester_time"], "through_accesses": domain["challenge_accesses"]}
                for role, domain in domains.items()}
            request = self.config["price_requests"][tape] = self.put(check.PRICING.canonical(config))
            entry = review["tapes"][tape] = {"price_request_sha256": request}
            for arm in check.ARMS:
                law = {"format": check.REVIEW["ARM_LAW"], "context": check.REVIEW["law_scope"](tape, arm, request, config),
                       "original_conditional_law_sha256": self.put(f"fixture {arm} law {tape}".encode()),
                       "execution_correspondence_sha256": self.put(f"fixture {arm} law correspondence {tape}".encode())}
                if with_native_cut_rates and tape == self.first and arm == "real":
                    law["native_cut_kind_rates"] = rates
                entry[f"original_{arm}_law_sha256"] = self.put(check.PRICING.canonical(law))
            roles = {role: {"assumption": primitive["ASSUMPTIONS"][role], "tier": "trivial_upper_one", "claim": claim}
                     for role, claim in config["primitives"].items()}
            if tape == self.first:
                roles["first_ddh"].update(tier="reviewed_computational_assumption", reference_transfer={
                    "law": primitive["UNIFORM_DDH_LAW"], "encoding": primitive["DDH_ENCODING"],
                    "proof_sha256": primitive["TRANSFER_SHA256"], "upper": "1/64",
                    "through_time": 100, "through_accesses": 1,
                    "uniform_bound_sha256": self.put(b"fixture uniform DDH bound"),
                    "endpoint_correspondence_sha256": self.put(b"fixture original encoded endpoint correspondence"),
                })
            entry["primitive_qualification_sha256"] = signed(primitive["FORMAT"], {
                "format": primitive["STATEMENT"], "context": check.REVIEW["primitive_scope"](self.config, review, tape),
                "roles": roles,
            }, key_field="reviewer_key_sha256")
        review["context"] = {name: value for name, value in self.config.items() if name != "qualification_sha256"}
        self.config["qualification_sha256"] = signed(check.REVIEW["FORMAT"], review)
        receipt = self.replay()
        if with_native_cut_rates:
            fixed = receipt["fixed_tape_certificates"][self.first]
            self.assertEqual(receipt["native_cut_weight_proof_sha256"], self.sha(check.NATIVE_CUT_WEIGHT))
            self.assertEqual(receipt["native_cut_kind_rate_intervals"]["real"]["terminal_receive"],
                             {"lower": "3/8", "upper": "1"})
            native = fixed["audited_original_attachments"]["real"]["replayed_native_cuts"][native_pin]
            self.assertEqual((native["kind"], native["original_attached_weight"]), ("terminal_receive", 2))
            self.assertEqual(fixed["reviewed_original_laws"]["real"]["native_cut_kind_rates"], rates)

            entry = review["tapes"][self.first]
            field = "original_real_law_sha256"
            law = json.loads((self.directory / entry[field]).read_bytes())
            law["native_cut_kind_rates"] = {**rates, "terminal_receive": "1/4", "pending_receive": "1/2"}
            entry[field] = self.put(check.PRICING.canonical(law))
            prior = json.loads((self.directory / entry["primitive_qualification_sha256"]).read_bytes())
            endorsement = json.loads((self.directory / prior["statement_sha256"]).read_bytes())
            endorsement["context"] = check.REVIEW["primitive_scope"](self.config, review, self.first)
            entry["primitive_qualification_sha256"] = signed(
                primitive["FORMAT"], endorsement, key_field="reviewer_key_sha256",
            )
            self.config["qualification_sha256"] = signed(check.REVIEW["FORMAT"], review)
            with self.assertRaisesRegex(ValueError, "terminal_receive is outside its audited weight interval"):
                self.replay()
            return
        self.assertEqual(receipt["release_status"], "requires_independent_qualification")
        self.assertEqual(receipt["verified_release_review"]["lifecycle"], review["lifecycle"])
        self.assertEqual(receipt["verified_release_review"]["arithmetic_scope"],
                         "selected_host_policy_and_original_tape_support")
        self.assertEqual(receipt["fixed_tape_certificates"][self.first]["audited_primitive_claims"]["roles"][
            "first_public_salt_extract"]["tier"], "trivial_upper_one")
        self.assertEqual(receipt["fixed_tape_certificates"][self.first]["audited_primitive_claims"]["roles"][
            "first_ddh"]["reference_transfer"]["uniform_reference_upper"], "1/64")
        self.assertEqual(receipt["fixed_tape_certificates"][self.first]["reviewed_original_laws"]["real"]["review_sha256"],
                         review["tapes"][self.first]["original_real_law_sha256"])
        self.assertEqual(receipt["fixed_tape_certificates"][self.first]["audited_branch_reserves"]["real"][
            "authorized_exterior_roots"], 4)
        self.assertIn(f"release_review.tape.{self.second}.original_ideal_law_sha256", receipt["inputs"])

        self.config["target"] = "1/2"
        with self.assertRaisesRegex(ValueError, "different manifest selection"):
            self.replay()
        self.config["target"] = review["context"]["target"]
        review["lifecycle"]["retirement_inventory_sha256"] = "0" * 64
        self.config["qualification_sha256"] = signed(check.REVIEW["FORMAT"], review)
        with self.assertRaisesRegex(ValueError, "changes the original verified lifecycle"):
            self.replay()
        review["lifecycle"] = check.REVIEW["lifecycle"](witness)
        original_real_law = review["tapes"][self.first]["original_real_law_sha256"]
        review["tapes"][self.first]["original_real_law_sha256"] = review["tapes"][self.first]["original_ideal_law_sha256"]
        self.config["qualification_sha256"] = signed(check.REVIEW["FORMAT"], review)
        with self.assertRaisesRegex(ValueError, "changes the original arm"):
            self.replay()
        review["tapes"][self.first]["original_real_law_sha256"] = original_real_law
        real_roots = qualified_roots[self.a["outer"]["real"]["evidence_sha256"]]["roots"]
        root_index = 1 if with_audited_exterior else 0
        original_root = real_roots[root_index]
        for replacement, error in ((None, "reserve exceeds audited conditional continuation credit"),
                                   ({**original_root, "left_state_sha256": "0" * 64},
                                    "changes the original attachment, pair or history")):
            real_roots[root_index] = replacement
            set_signed_roots()
            review["context"]["root_assignment_sha256"] = self.config["root_assignment_sha256"]
            self.config["qualification_sha256"] = signed(check.REVIEW["FORMAT"], review)
            with self.assertRaisesRegex(ValueError, error):
                self.replay()

        real_roots[root_index] = original_root
        set_signed_roots()
        del self.config["tester_cost_qualification_sha256"]
        del review["primitive_reviewer_key_sha256"]
        authority = self.put(b"fixture authority for exact paired final ballots")
        ballots = {"format": packet["STATEMENT"], "context": timing_context, "tapes": {}}
        selected_trace = None
        synchronization = None
        for tape, config in configs.items():
            config["primitives"] = {}
            request = self.config["price_requests"][tape] = self.put(check.PRICING.canonical(config))
            entry = review["tapes"][tape]
            del entry["primitive_qualification_sha256"]
            entry["price_request_sha256"] = request
            for arm in check.ARMS:
                field = f"original_{arm}_law_sha256"
                law = json.loads((self.directory / entry[field]).read_bytes())
                law["context"] = check.REVIEW["law_scope"](tape, arm, request, config)
                entry[field] = self.put(check.PRICING.canonical(law))
            if tape == self.first:
                trace = check.TERMINAL_TRACE
                real = json.loads((self.directory / journal_pins[tape]["real_journal_sha256"]).read_bytes())
                context = {**timing_context, "price_request_sha256": request, "host_tape_sha256": tape,
                           "packet_row_sha256": positive, "orientation": "real",
                           "terminal_test_sha256": policy["terminal_test_sha256"]}
                view = policy["initial_public_history_sha256"]
                state = {"state_sha256": self.put(b"fixture ordered original packet state"),
                         "history_sha256": real["history_sha256"], "public_history_sha256": view,
                         "remaining_fuel": self.shared["fuel"]}
                stop = {"from": state, "action_sha256": policy["choices"][tape][view], "steps": 1,
                        "kind": "silent_stop", "successor_sha256": self.put(b"fixture original terminal state"),
                        "reply_sha256": None, "authority_sha256": authority}
                law = {"format": trace["LAW"], "context": context, "initial": state, "transitions": [stop]}
                path = {"format": trace["FORMAT"], "context": context, "transition_indices": [0],
                        "transition_law_sha256": self.put(check.PRICING.canonical(law))}
                selected_trace = real["trace_sha256"] = self.put(check.PRICING.canonical(path))
                journal_pins[tape]["real_journal_sha256"] = self.put(check.PRICING.canonical(real))
                pair_context = {name: value for name, value in context.items() if name != "orientation"}
                pair_context["packet_row_sha256"] = zero
                synchronization = {"format": trace["SYNCHRONIZED"], "context": pair_context}
                for arm in check.ARMS:
                    paired_law = {"format": trace["LAW"], "context": {**pair_context, "orientation": arm},
                                  "initial": state, "transitions": []}
                    synchronization[f"{arm}_law_sha256"] = self.put(check.PRICING.canonical(paired_law))
            ballots["tapes"][tape] = {"price_request_sha256": request, "rows": {
                zero: {"real": True, "ideal": False, "authority_sha256": authority},
                positive: {**journal_pins[tape], "authority_sha256": authority}}}
        ballots["tapes"][self.first]["rows"][zero] = {"authority_sha256": authority,
            "synchronization_sha256": self.put(check.PRICING.canonical(synchronization))}
        self.config["same_row_ballots_sha256"] = signed(packet["FORMAT"], ballots)
        review["context"] = {name: value for name, value in self.config.items() if name != "qualification_sha256"}
        self.config["qualification_sha256"] = signed(check.REVIEW["FORMAT"], review)
        paired = self.replay()
        self.assertEqual(paired["original_packet_view_distance_proof_sha256"], self.sha(check.PACKET_VIEW_DISTANCE))
        self.assertEqual(paired["terminal_view_distance_proof_sha256"], self.sha(check.VIEW_DISTANCE))
        self.assertEqual(paired["same_row_ballot_proof_sha256"], self.sha(check.SAME_ROW_BALLOT))
        self.assertEqual(paired["all_policy_same_row_proof_sha256"], self.sha(check.ALL_POLICY_SAME_ROW))
        self.assertEqual(paired["modeled_ballot_source_proof_sha256"], self.sha(check.MODELED_BALLOT_SOURCE))
        self.assertEqual(paired["terminal_trace_proof_sha256"], self.sha(check.TERMINAL_TRACE_PROOF))
        self.assertEqual(paired["synchronized_ballot_proof_sha256"], self.sha(check.SYNCHRONIZED_BALLOTS))
        self.assertEqual(paired["full_history_packet_proof_sha256"], self.sha(check.FULL_HISTORY_PACKET))
        self.assertEqual(paired["uniform_singleton_packet_proof_sha256"], self.sha(check.UNIFORM_SINGLETON_MIDDLE))
        first = paired["fixed_tape_certificates"][self.first]
        second = paired["fixed_tape_certificates"][self.second]
        self.assertEqual(first["price"]["packet_upper"], "0")
        self.assertEqual(first["price"]["packet_basis"], "original_same_row_ballot_disagreements")
        self.assertEqual(first["audited_same_row_ballots"]["terminal_test_replayed_weight"], 2)
        self.assertEqual(second["audited_same_row_ballots"]["terminal_test_replayed_weight"], 0)
        self.assertEqual(second["audited_same_row_ballots"]["full_journal_distribution"]["ideal_known_weight"], 2)
        self.assertTrue(second["audited_same_row_ballots"]["full_journal_distribution"]["complete_marginals"])
        self.assertEqual(paired["selected_policy_any_test_packet"]["original_weighted_upper"], "1")
        self.assertIn(f"same_row_trace.trace.{selected_trace}", first["audited_same_row_ballots"]["evidence"])
        self.assertEqual(second["audited_same_row_ballots"]["unresolved_weight"], 2)
        self.assertEqual(second["price"]["packet_upper"], "1")
        self.assertEqual(paired["policy_uniform_packet"], {
            "per_tape_upper": {self.first: "1", self.second: "1"},
            "original_weighted_upper": "1",
            "any_weighting_upper": "1",
        })
        self.assertNotIn("all_policy_application_bound", paired)
        self.assertNotIn("application_bound_with_audited_exterior", paired)
        if with_installed_response or with_environment_mixture:
            self.check_signed_installed_response(signed, review, policy, paired, with_environment_mixture)
            return
        # A signed complete view still counts when the finite test has no case for it.
        if with_journal_overlap:
            second_pair = ballots["tapes"][self.second]["rows"][positive]
            original_real = second_pair["real_journal_sha256"]
            same_view = json.loads((self.directory / second_pair["ideal_journal_sha256"]).read_bytes())
            same_view["orientation"] = "real"
            second_pair["real_journal_sha256"] = self.put(check.PRICING.canonical(same_view))
            self.config["same_row_ballots_sha256"] = signed(packet["FORMAT"], ballots)
            review["context"]["same_row_ballots_sha256"] = self.config["same_row_ballots_sha256"]
            self.config["qualification_sha256"] = signed(check.REVIEW["FORMAT"], review)
            partial_test = self.replay()
            distance = partial_test["selected_policy_any_test_packet"]
            self.assertEqual(distance["per_tape_upper"], {self.first: "1", self.second: "0"})
            application = partial_test["selected_policy_selected_test_application"]
            self.assertEqual(application["per_tape"][self.second]["packet_upper"], "0")
            self.assertEqual(application["per_tape"][self.first]["packet_upper"], "0")
            original = partial_test["fixed_tape_certificates"][self.second]["price"]
            other = sum(check.Fraction(original["outer"][arm]["loss"])
                        + check.Fraction(original["partial_packet"][arm]["charge"]) for arm in check.ARMS)
            self.assertEqual(application["per_tape"][self.second]["exterior_and_uncovered_upper"], str(other))
            self.assertEqual(application["per_tape"][self.second]["gap_upper"], str(min(1, other)))
            self.assertEqual(partial_test["fixed_tape_certificates"][self.second]["price"]["packet_upper"], "1")
            self.assertNotIn("selected_policy_all_terminal_tests_application", partial_test)
            self.config["all_terminal_tests"] = True
            review["context"]["all_terminal_tests"] = True
            self.config["qualification_sha256"] = signed(check.REVIEW["FORMAT"], review)
            with self.assertRaisesRegex(ValueError, "reviewed original tape inputs"):
                self.replay()

            descriptors = {}
            for tape, current in review["tapes"].items():
                context = {k: self.config[k] for k in ("profile_sha256", "proof_sha256", "host_law_sha256",
                           "host_policy_sha256", "population_audit_sha256", "same_row_ballots_sha256")}
                context.update(host_tape_sha256=tape, price_request_sha256=current["price_request_sha256"],
                               original_real_law_sha256=current["original_real_law_sha256"],
                               original_ideal_law_sha256=current["original_ideal_law_sha256"])
                descriptors[tape] = {"format": check.REVIEW["ALL_TEST_FORMAT"], "context": context,
                    "full_view_identity_sha256": self.put(f"fixture full view {tape}".encode()),
                    "arms": {arm: {k: self.put(f"fixture {tape}/{arm}/{k}".encode())
                                   for k in check.REVIEW["ALL_TEST_ARM"]} for arm in check.ARMS}}
                current[check.REVIEW["ALL_TEST_INPUT"]] = self.put(check.PRICING.canonical(descriptors[tape]))
            self.config["qualification_sha256"] = signed(check.REVIEW["FORMAT"], review)
            qualified = self.replay()
            self.assertEqual(qualified["all_terminal_tests_application_proof_sha256"], self.sha(check.ALL_JOURNAL_TESTS))
            self.assertEqual(qualified["clipped_tape_allowances_proof_sha256"], self.sha(check.CLIPPED_TAPE_ALLOWANCES))
            every = qualified["selected_policy_all_terminal_tests_application"]
            self.assertEqual(every["scope"], "selected_policy_and_all_full_journal_tests")
            self.assertEqual(every["per_tape"][self.first]["packet_upper"], "1")
            self.assertEqual(every["per_tape"][self.second]["packet_upper"], "0")
            self.assertEqual(every["per_tape"][self.second]["exterior_and_uncovered_upper"], str(other))
            for tape in review["tapes"]:
                cert = qualified["fixed_tape_certificates"][tape]["all_terminal_tests_qualification"]
                self.assertEqual(cert["qualification_sha256"], review["tapes"][tape][check.REVIEW["ALL_TEST_INPUT"]])
            # Qualify the actual stopped populations on the first tape only.
            extended = deepcopy(descriptors[self.first])
            extended.update(format=check.REVIEW["PARTIAL_VIEW_FORMAT"], populations={},
                            selected_test_projection_sha256=self.put(b"selected test reads this complete view"))
            full_view = self.put(b"complete public and private fixture view")
            known = self.put(b"known original occurrence")
            unknown = self.put(b"unclassified original occurrence")
            for arm, weights in (("real", (3, 3)), ("ideal", (4, 6))):
                population = {"format": check.REVIEW["VIEW_POPULATION"],
                              "context": {**extended["context"], "orientation": arm,
                                          "full_view_identity_sha256": extended["full_view_identity_sha256"]},
                              "realization_sha256": self.put(f"original {arm} stopped distribution".encode()),
                              "weights": {known: weights[0], unknown: weights[1]}}
                extended["populations"][arm] = {"population_sha256": self.put(check.PRICING.canonical(population)),
                                                "resolved_views": {known: full_view}}

            def replay_views():
                review["tapes"][self.first][check.REVIEW["ALL_TEST_INPUT"]] = self.put(check.PRICING.canonical(extended))
                self.config["qualification_sha256"] = signed(check.REVIEW["FORMAT"], review)
                return self.replay()

            direct = replay_views()
            self.assertEqual(direct["partial_stopped_view_proof_sha256"], self.sha(check.PARTIAL_VIEW_LAWS))
            coverage = direct["fixed_tape_certificates"][self.first]["partial_stopped_view_bound"]
            self.assertEqual(coverage["original_weight"], {"real": 6, "ideal": 10})
            self.assertEqual(coverage["common_probability_lower"], "2/5")
            summary = direct["selected_policy_all_terminal_tests_application"]
            self.assertEqual(summary["per_tape"][self.first]["gap_upper"], "3/5")
            selected = direct["selected_policy_selected_test_application"]["per_tape"][self.first]
            self.assertEqual(selected["partial_stopped_view_upper"], "3/5")
            self.assertEqual(check.Fraction(selected["gap_upper"]),
                             min(check.Fraction(application["per_tape"][self.first]["gap_upper"]), check.Fraction(3, 5)))
            self.assertEqual(check.Fraction(summary["original_weighted_gap_upper"]),
                             (3 * check.Fraction(3, 5) + check.Fraction(every["per_tape"][self.second]["gap_upper"])) / 4)
            extended["populations"]["ideal"]["resolved_views"][known] = self.put(b"different private delivery")
            self.assertEqual(replay_views()["fixed_tape_certificates"][self.first]
                             ["partial_stopped_view_bound"]["gap_upper"], "1")
            extended["populations"]["real"]["resolved_views"][self.zero] = full_view
            with self.assertRaisesRegex(ValueError, "belong to the original"):
                replay_views()
            del extended["populations"]["real"]["resolved_views"][self.zero]
            extended["populations"]["ideal"]["population_sha256"] = extended["populations"]["real"]["population_sha256"]
            with self.assertRaisesRegex(ValueError, "orientation"):
                replay_views()
            first_law = review["tapes"][self.first]
            first_law[check.REVIEW["ALL_TEST_INPUT"]] = review["tapes"][self.second][check.REVIEW["ALL_TEST_INPUT"]]
            self.config["qualification_sha256"] = signed(check.REVIEW["FORMAT"], review)
            with self.assertRaisesRegex(ValueError, "changes the original tape"):
                self.replay()
            first_law[check.REVIEW["ALL_TEST_INPUT"]] = None
            self.config["qualification_sha256"] = signed(check.REVIEW["FORMAT"], review)
            partly_qualified = self.replay()["selected_policy_all_terminal_tests_application"]
            self.assertEqual(partly_qualified["per_tape"][self.first],
                             {"basis": "unqualified_tape", "gap_upper": "1"})
            self.assertEqual(partly_qualified["per_tape"][self.second], every["per_tape"][self.second])
            incomplete = descriptors[self.first]
            del incomplete["arms"]["ideal"]["terminal_scoring_correspondence_sha256"]
            first_law[check.REVIEW["ALL_TEST_INPUT"]] = self.put(check.PRICING.canonical(incomplete))
            self.config["qualification_sha256"] = signed(check.REVIEW["FORMAT"], review)
            with self.assertRaisesRegex(ValueError, "ideal arm qualification"):
                self.replay()
            for current in review["tapes"].values():
                del current[check.REVIEW["ALL_TEST_INPUT"]]
            del self.config["all_terminal_tests"]
            del review["context"]["all_terminal_tests"]
            second_pair["real_journal_sha256"] = original_real

        first_journals = ballots["tapes"][self.first]["rows"][positive]
        original_journal = first_journals["real_journal_sha256"]
        first_journals["real_journal_sha256"] = first_journals["ideal_journal_sha256"]
        self.config["same_row_ballots_sha256"] = signed(packet["FORMAT"], ballots)
        review["context"]["same_row_ballots_sha256"] = self.config["same_row_ballots_sha256"]
        self.config["qualification_sha256"] = signed(check.REVIEW["FORMAT"], review)
        with self.assertRaisesRegex(ValueError, "different original tape, roster row or arm"):
            self.replay()

        first_journals["real_journal_sha256"] = original_journal
        self.config["same_row_ballots_sha256"] = signed(packet["FORMAT"], ballots)
        self.config["all_policy_bound"] = True

        def endorse_all_policy():
            review["context"] = {name: value for name, value in self.config.items() if name != "qualification_sha256"}
            self.config["qualification_sha256"] = signed(check.REVIEW["FORMAT"], review)

        endorse_all_policy()
        with self.assertRaisesRegex(ValueError, "wrong fields for reviewed original arm law"):
            self.replay()
        coverage_role = check.REVIEW["ALL_POLICY_COVERAGE"]
        for tape, config in configs.items():
            entry = review["tapes"][tape]
            for arm in check.ARMS:
                field = f"original_{arm}_law_sha256"
                law = json.loads((self.directory / entry[field]).read_bytes())
                law["context"] = check.REVIEW["law_scope"](
                    tape, arm, entry["price_request_sha256"], config, all_policy_selection=self.config)
                law[coverage_role] = self.put(f"fixture all-policy coverage for {tape}.{arm}".encode())
                entry[field] = self.put(check.PRICING.canonical(law))
        endorse_all_policy()
        result = self.replay()
        complete = result["all_policy_application_bound"]
        self.assertEqual(complete["status"], "requires_independent_semantic_qualification")
        self.assertEqual(complete["original_weighted_gap_upper"], "1")
        self.assertEqual(complete["maximum_per_tape_gap_upper"], "1")
        self.assertEqual(complete["per_tape"][self.second]["packet_basis"], "trivial_upper_one")
        self.assertEqual(result["clipped_tape_allowances_proof_sha256"], self.sha(check.CLIPPED_TAPE_ALLOWANCES))
        self.assertEqual(result["weighted_gap_upper"], paired["weighted_gap_upper"])
        self.assertEqual(result["uniform_gap_upper"], paired["uniform_gap_upper"])

        def sampling_plan(receipt, tape):
            return receipt["fixed_tape_certificates"][tape]["packet_sampling_plan"]

        def occurrences(classification):
            return [
                {"index": index, "row_sha256": row, "weight": weight, "classification": kind,
                 **({"residual_start": start} if kind == "residual" else {})}
                for index, (row, weight, kind, start) in enumerate((
                    (positive, 1, classification, 0), (zero, 0, "residual", int(classification == "residual")),
                    (positive, 1, classification, 1),
                ))
            ]

        def sampled(receipt, tape):
            plan = sampling_plan(receipt, tape)
            self.assertEqual(plan["status"], "sample_residual")
            self.assertEqual(plan["population"], 2)
            self.assertEqual((plan["certified_good"], plan["certified_bad"], plan["unresolved"]), (0, 0, 2))
            self.assertEqual(plan["draws"], 1)
            self.assertEqual(plan["false_approval_upper"], "1/2")
            self.assertEqual(plan["previous_false_approval_upper"], "1")
            self.assertEqual(plan["occurrences"], occurrences("residual"))

        if with_packet_sampling_plan:
            lawful_scope = {name: self.config[name] for name in
                            ("host_policy_sha256", "host_law_sha256", "all_action_support_sha256")}
            lawful_scope["terminal_test_sha256"] = policy["terminal_test_sha256"]
            classifier_scope = {**lawful_scope, "profile_sha256": self.config["profile_sha256"],
                                "population_audit_sha256": population_pin}
            classifier = {"format": "fv-zdr/padded-v2-residual-packet-classifier/v1", "context": classifier_scope,
                          "predicate": "exists_lawful_policy_with_disagreeing_original_ballots",
                          "classifier_impl_sha256": self.put(b"fixture classifier implementation"),
                          "pass_soundness_sha256": self.put(b"fixture classifier pass soundness")}
            selection = {"charge_budget": "0", "false_approval_risk": "1/2",
                         "classifier_sha256": self.put(check.PRICING.canonical(classifier))}
            self.config["packet_sampling_plan"] = selection
            self.config["host_law_intervals"] = self.exact_original_host_law_intervals()
            with self.assertRaisesRegex(ValueError, "different manifest selection"):
                self.replay()
            self.config["all_policy_bound"] = False
            endorse_all_policy()
            with self.assertRaisesRegex(ValueError, "all.policy"):
                self.replay()
            self.config["all_policy_bound"] = True
            prior_classifier = selection["classifier_sha256"]
            crossed_classifier = {**classifier, "context": {**classifier_scope, "population_audit_sha256": zero}}
            selection["classifier_sha256"] = self.put(check.PRICING.canonical(crossed_classifier))
            endorse_all_policy()
            with self.assertRaisesRegex(ValueError, "classifier.*scope"):
                self.replay()
            selection["classifier_sha256"] = prior_classifier
            endorse_all_policy()
            residual = self.replay()
            # The verified equal ballots belong to the selected policy only.
            sampled(residual, self.first)
            sampled(residual, self.second)
            self.assertEqual(residual["all_policy_application_bound"], complete)
            projection = residual["packet_sampling_application_projection"]
            self.assertEqual(projection["original_weighted_gap_upper"], "5/8")
            self.assertEqual(projection["per_tape"][self.second]["uncovered_loss"], "1/2")
            audited_projection = residual["packet_sampling_application_projection_with_audited_exterior"]
            self.assertEqual(audited_projection["original_weighted_gap_upper"], "1/8")
            self.assertEqual(audited_projection["per_tape"][self.first]["exterior_loss"], "0")
            self.assertEqual(audited_projection["per_tape"][self.second]["uncovered_loss"], "1/2")
            interval_projection = residual["packet_sampling_application_projection_with_host_law_intervals"]
            self.assertEqual(interval_projection["worst_gap_upper"], "1/8")
            self.assertEqual(interval_projection["conditional_tape_bound_status"], audited_projection["status"])
            interval_plan = residual["packet_sampling_host_law_interval_plan"]
            joint_plan = residual["packet_sampling_original_weighted_plan"]
            self.assertEqual(interval_plan["status"], "feasible")
            self.assertEqual(interval_plan["scope"], "qualified_common_host_law_intervals")
            self.assertEqual(interval_plan["charge_budget_by_tape"], joint_plan["charge_budget_by_tape"])
            self.assertEqual(interval_plan["worst_gap_upper"], joint_plan["original_weighted_gap_upper"])

            exact = self.config["host_law_intervals"]
            self.config["host_law_intervals"] = {
                **exact, "by_tape": {tape: {"lower": "1/4", "upper": "1/4"} for tape in (self.first, self.second)},
                "other": {"lower": "1/2", "upper": "1/2"},
            }
            endorse_all_policy()
            impossible = self.replay()["packet_sampling_host_law_interval_plan"]
            self.assertEqual(impossible["status"], "infeasible_with_known_failures")
            self.assertEqual(impossible["minimum_possible_envelope_gap_upper"], "5/8")
            self.assertIsNone(impossible["charge_budget_by_tape"])
            self.config["host_law_intervals"] = exact
            endorse_all_policy()
            frontier = residual["packet_sampling_target_frontier"]
            self.assertEqual(set(frontier), {self.first, self.second})
            first_frontier = frontier[self.first]
            self.assertEqual(first_frontier["status"], "sample_residual")
            self.assertEqual(first_frontier["fixed_loss"], "0")
            self.assertEqual(first_frontier["packet_headroom"], "2/5")
            self.assertEqual(first_frontier["maximum_allowed_bad"], 0)
            self.assertEqual(first_frontier["packet_budget"], "0")
            self.assertEqual(first_frontier["draws"], 1)
            self.assertEqual(first_frontier["false_approval_upper"], "1/2")
            self.assertEqual(first_frontier["existing_audited_gap_upper"], "1")
            self.assertEqual(first_frontier["projected_gap_upper"], "0")
            second_frontier = frontier[self.second]
            self.assertEqual(second_frontier["status"], "infeasible_fixed_costs")
            self.assertEqual(second_frontier["fixed_loss"], "1/2")
            self.assertEqual(second_frontier["packet_headroom"], "-1/10")
            self.assertIsNone(second_frontier["packet_budget"])
            self.assertNotIn("draws", second_frontier)

        sync_context = {**synchronization["context"], "packet_row_sha256": positive}
        exact_pair = {"format": trace["SYNCHRONIZED"], "context": sync_context}
        for arm in check.ARMS:
            exact_pair[f"{arm}_law_sha256"] = self.put(check.PRICING.canonical({
                "format": trace["LAW"], "context": {**sync_context, "orientation": arm},
                "initial": state, "transitions": [stop]}))
        ballots["tapes"][self.first]["rows"][positive] = {
            "authority_sha256": authority, "synchronization_sha256": self.put(check.PRICING.canonical(exact_pair))}
        self.config["same_row_ballots_sha256"] = signed(packet["FORMAT"], ballots)
        endorse_all_policy()
        qualified_pair = self.replay()
        complete = qualified_pair["all_policy_application_bound"]
        self.assertEqual(qualified_pair["fixed_tables_any_test_packet"], {
            "per_tape_upper": {self.first: "0", self.second: "1"},
            "original_weighted_upper": "1/4", "any_weighting_upper": "1",
        })
        self.assertEqual(qualified_pair["fixed_tape_certificates"][self.first]["audited_same_row_ballots"][
            "identical_full_history_weight"], 2)
        self.assertEqual(complete["per_tape"][self.first]["packet_upper"], "0")
        self.assertEqual(complete["per_tape"][self.first]["packet_basis"], "synchronized_original_ballots")
        self.assertEqual(complete["original_weighted_gap_upper"], "5/8" if with_audited_exterior else "1/4")
        self.assertEqual(complete["raw_original_weighted_gap_upper"], "7/8" if with_audited_exterior else "3/8")
        self.assertEqual(complete["maximum_per_tape_gap_upper"], "1")

        if with_host_law_intervals:
            self.check_signed_host_law_intervals(endorse_all_policy, qualified_pair)
            return

        if with_execution_law_transfer:
            self.check_signed_execution_law_transfer(endorse_all_policy, qualified_pair)
            return

        if with_execution_kernel_graph:
            self.check_signed_execution_kernel_graph(endorse_all_policy, qualified_pair, policy, native_edge)
            return

        if with_audited_exterior:
            self.assertEqual(qualified_pair["audited_exterior_application_proof_sha256"],
                             self.sha(check.AUDITED_EXTERIOR_PROOF))
            self.assertEqual(qualified_pair["branch_reserve_readout_proof_sha256"],
                             self.sha(check.BRANCH_RESERVE_READOUT))
            audited = qualified_pair["application_bound_with_audited_exterior"]
            self.assertEqual(audited["original_weighted_gap_upper"], "1/4")
            self.assertEqual(audited["raw_original_weighted_gap_upper"], "3/8")
            self.assertEqual(audited["maximum_per_tape_gap_upper"], "1")
            self.assertEqual(complete["per_tape"][self.first]["raw_gap_upper"], "1/2")
            self.assertEqual(audited["per_tape"][self.first]["raw_gap_upper"], "0")
            self.assertEqual(complete["per_tape"][self.second]["raw_gap_upper"], "2")
            self.assertEqual(audited["per_tape"][self.second]["raw_gap_upper"], "3/2")
            self.assertEqual(complete["per_tape"][self.second]["clipped_gap_upper"], "1")
            self.assertEqual(audited["per_tape"][self.second]["clipped_gap_upper"], "1")
            improvement = {"total": 4, "claimed_retained": 2, "audited_retained": 4, "loss_reduction": "1/2"}
            unchanged = {"total": 4, "claimed_retained": 4, "audited_retained": 4, "loss_reduction": "0"}
            self.assertEqual(audited["per_tape"][self.first]["exterior_by_arm"],
                             {"real": improvement, "ideal": unchanged})
            self.assertEqual(audited["per_tape"][self.second]["exterior_by_arm"],
                             {"real": unchanged, "ideal": improvement})

        if with_audited_exterior and not with_packet_sampling_plan:
            # A missing root authorization keeps positive original mass in
            # the denominator and gives it zero replay reserve.
            roots = qualified_roots[self.a["outer"]["real"]["evidence_sha256"]]["roots"]
            for index in lowered_indices:
                roots[index] = None
            set_signed_roots()
            with self.assertRaisesRegex(ValueError, "different manifest selection"):
                self.replay()
            endorse_all_policy()
            with self.assertRaisesRegex(ValueError, "changes the original arm"):
                self.replay()
            for tape, config in configs.items():
                entry = review["tapes"][tape]
                for arm in check.ARMS:
                    field = f"original_{arm}_law_sha256"
                    law = json.loads((self.directory / entry[field]).read_bytes())
                    law["context"] = check.REVIEW["law_scope"](
                        tape, arm, entry["price_request_sha256"], config, all_policy_selection=self.config)
                    entry[field] = self.put(check.PRICING.canonical(law))
            endorse_all_policy()
            limited = self.replay()
            self.assertEqual(limited["all_policy_application_bound"], complete)
            audit = limited["application_bound_with_audited_exterior"]
            self.assertEqual(audit["original_weighted_gap_upper"], "5/8")
            self.assertEqual(audit["raw_original_weighted_gap_upper"], "3/4")
            self.assertEqual(audit["per_tape"][self.first]["exterior_by_arm"]["real"],
                             {"total": 4, "claimed_retained": 2, "audited_retained": 2, "loss_reduction": "0"})
            return

        if with_packet_sampling_plan:
            frontier = qualified_pair["packet_sampling_target_frontier"][self.first]
            self.assertEqual(frontier["status"], "already_fits_target")
            self.assertEqual(frontier["packet_headroom"], "2/5")
            self.assertEqual(frontier["maximum_allowed_bad"], 2)
            self.assertEqual(frontier["packet_budget"], "1")
            self.assertEqual(frontier["draws"], 0)
            first_plan = sampling_plan(qualified_pair, self.first)
            self.assertEqual(first_plan["status"], "budget_proven")
            self.assertEqual((first_plan["certified_good"], first_plan["certified_bad"], first_plan["unresolved"]),
                             (2, 0, 0))
            self.assertEqual(first_plan["occurrences"], occurrences("synchronized"))
            sampled(qualified_pair, self.second)
            self.assertNotIn("packet_sampling_campaign", qualified_pair)

            second_context = {**sync_context, "host_tape_sha256": self.second,
                              "price_request_sha256": self.config["price_requests"][self.second]}
            second_pair = {"format": trace["SYNCHRONIZED"], "context": second_context}
            for arm in check.ARMS:
                law = json.loads((self.directory / exact_pair[f"{arm}_law_sha256"]).read_bytes())
                law["context"] = {**second_context, "orientation": arm}
                second_pair[f"{arm}_law_sha256"] = self.put(check.PRICING.canonical(law))
            second_sync = self.put(check.PRICING.canonical(second_pair))
            registry = {
                "format": "fv-zdr/padded-v2-sampled-synchronizations/v1",
                "context": {**classifier_scope, "proof_sha256": self.config["proof_sha256"],
                            "classifier_sha256": selection["classifier_sha256"]},
                "by_tape": {self.first: {}, self.second: {positive: second_sync}},
            }
            self.check_signed_sampling_campaign(endorse_all_policy, sign, positive, registry, second_pair)

            ballots["tapes"][self.second]["rows"] = {
                positive: {"real": True, "ideal": False, "authority_sha256": authority},
            }
            self.config["same_row_ballots_sha256"] = signed(packet["FORMAT"], ballots)
            endorse_all_policy()
            sampled(self.replay(), self.second)
            lawful_witness = {
                "format": check.POLICY["LAWFUL_SELECTED_POLICY"], "context": lawful_scope, "default": "stop",
                "policy_correspondence_sha256": self.put(b"fixture original policy is exactly the stop-default map"),
            }
            selection["lawful_selected_policy_evidence_sha256"] = self.put(check.PRICING.canonical(lawful_witness))
            with self.assertRaisesRegex(ValueError, "different manifest selection"):
                self.replay()
            endorse_all_policy()
            witnessed = self.replay()
            self.assertEqual(witnessed["packet_sampling_application_projection"], {
                "status": "planned_envelope_budget_already_exceeded", "host_tapes": [self.second]})
            self.assertEqual(witnessed["packet_sampling_application_projection_with_audited_exterior"],
                             witnessed["packet_sampling_application_projection"])
            self.assertEqual(witnessed["packet_sampling_application_projection_with_host_law_intervals"],
                             witnessed["packet_sampling_application_projection"])
            second_plan = sampling_plan(witnessed, self.second)
            self.assertEqual(second_plan["status"], "budget_violated")
            self.assertEqual((second_plan["certified_good"], second_plan["certified_bad"], second_plan["unresolved"]),
                             (0, 2, 0))
            self.assertEqual(second_plan["occurrences"], occurrences("witnessed_disagreement"))
            frontier = witnessed["packet_sampling_original_weighted_target_frontier"]
            blocked = frontier[self.first]
            self.assertEqual(blocked["status"], "other_tape_budget_violated")
            self.assertEqual(blocked["other_witnessed_violation_count"], 1)
            self.assertIsNone(blocked["packet_budget"])
            self.assertIsNone(blocked["projected_weighted_gap_upper"])
            self.assertNotIn("draws", blocked)
            self.assertTrue(frontier[self.second]["current_signed_budget_violated"])
            self.assertEqual(witnessed["packet_sampling_original_weighted_plan"]["status"], "feasible")

            ballots["tapes"][self.first]["rows"][positive] = {
                "real": True, "ideal": False, "authority_sha256": authority,
            }
            self.config["same_row_ballots_sha256"] = signed(packet["FORMAT"], ballots)
            endorse_all_policy()
            infeasible = self.replay()["packet_sampling_original_weighted_plan"]
            self.assertEqual(infeasible["status"], "infeasible_with_known_failures")

            selection["false_approval_risk"] = 0.5
            endorse_all_policy()
            with self.assertRaisesRegex(ValueError, "exact rational"):
                self.replay()
            return

        entry = review["tapes"][self.second]
        field = "original_ideal_law_sha256"
        law = json.loads((self.directory / entry[field]).read_bytes())
        original_root = law["context"]["root_assignment_sha256"]
        law["context"]["root_assignment_sha256"] = "00" * 32
        entry[field] = self.put(check.PRICING.canonical(law))
        endorse_all_policy()
        with self.assertRaisesRegex(ValueError, "changes the original arm"):
            self.replay()
        law["context"]["root_assignment_sha256"] = original_root
        law[coverage_role] = "00" * 32
        entry[field] = self.put(check.PRICING.canonical(law))
        endorse_all_policy()
        with self.assertRaises(FileNotFoundError):
            self.replay()

    def check_signed_installed_response(self, signed, review, policy, baseline, with_environment_mixture):
        bridge = runpy.run_path(str(check.HERE / "installed_response.py"))
        pricing = runpy.run_path(str(check.PROOF / "padded-v2-response-continuation-pricing/price.py"))
        canonical = check.PRICING.canonical

        def put_json(value):
            return self.put(canonical(value))

        subject = {
            "installation_sha256": self.put(b"fixture one installed public program, route and seed law"),
            "environment_sha256": self.put(b"fixture selected original response environment"),
            "terminal_test_sha256": policy["terminal_test_sha256"],
        }
        manifest = baseline["manifest_sha256"]
        limit = 5
        occurrence_ids = [self.put(f"fixture original continuation unit {i}".encode()) for i in range(4)]
        env = {"environment_sha256": subject["environment_sha256"]}
        original = put_json({
            "format": pricing["ORIGINAL"], "installation_sha256": subject["installation_sha256"], "limit": limit,
            "environments": [{**env, "rows": [
                {"occurrence_sha256": pin, "weight": weight}
                for pin, weight in zip(occurrence_ids, (1, 2, 17, 0), strict=True)
            ]}],
        })
        prefix = self.put(b"fixture qualified original response prefixes and original prepared bits")
        suffix = self.put(b"fixture qualified remainder from its original common successor")
        qualification = put_json({
            "format": pricing["QUALIFICATION"], "installation_sha256": subject["installation_sha256"],
            "limit": limit, "original_law_sha256": original, "environments": [{**env, "rows": [
                {"occurrence_sha256": pin, "kind": "response", "first_response_sha256": prefix,
                 "rank": rank, "prepared": True, **remainder}
                for pin, rank, remainder in zip(
                    occurrence_ids[:3], (5, 4, 4), ({}, {}, {"clean_remainder_sha256": suffix}), strict=True
                )
            ]}],
        })
        selection = {"original_law_sha256": original, "qualification_sha256": qualification}
        link = {
            "format": bridge["CORRESPONDENCE"],
            "context": {**subject, "manifest_sha256": manifest, "limit": limit, "host_tape_sha256": self.first,
                        "reviewed_ideal_law_sha256": review["tapes"][self.first]["original_ideal_law_sha256"], **selection},
            "middle_gap_upper": "1/10",
            **{name: self.put(f"fixture corresponding original endpoint evidence {name}".encode())
               for name in bridge["EVIDENCE"]},
        }
        selection["correspondence_sha256"] = put_json(link)
        body = {"format": bridge["STATEMENT"], **subject, "manifest_sha256": manifest, "limit": limit,
                "tapes": {self.first: selection, self.second: None}}

        def endorsed(statement):
            return signed(bridge["SELECTION"], statement)

        descriptor = endorsed(body)
        self.assertNotIn("installed_response_application", baseline)
        reference = baseline["selected_policy_selected_test_application"]["per_tape"][self.first]["gap_upper"]
        self.assertEqual(reference, "1/2")
        result = self.replay(installed_response_sha256=descriptor)
        report = result["installed_response_application"]
        self.assertEqual(result["selected_policy_selected_test_application"],
                         baseline["selected_policy_selected_test_application"])
        self.assertEqual(result["original_host_tapes"], self.law["tapes"])
        self.assertEqual(result["release_status"], "requires_independent_qualification")
        self.assertEqual(report["proof_sha256"], self.sha(check.CONTINUATION_PROOF))
        self.assertEqual(report["selection_sha256"], descriptor)
        self.assertEqual(report["status"], "conditional_on_original_laws_and_endpoints")
        self.assertEqual(report["scope"], "selected_policy_test_environment_and_installed_response_rule")
        self.assertEqual(report["limit"], limit)
        self.assertEqual({name: report[name] for name in subject}, subject)
        first_total = check.Fraction(reference) + check.Fraction(1, 10) + check.Fraction(3, 20)
        self.assertLess(first_total, 1)
        self.assertEqual(report["per_tape"], {
            self.first: {**selection, "reviewed_application_upper": reference, "middle_gap_upper": "1/10",
                         "installed_response_upper": "3/20", "gap_upper": str(first_total),
                         "qualified_original_weight": 20},
            self.second: {"basis": "unqualified_tape", "gap_upper": "1"},
        })
        original_weighted = (3 * first_total + 1) / 4
        self.assertEqual(report["original_weighted_gap_upper"], str(original_weighted))
        self.assertEqual(report["fits_target_conditionally"], original_weighted <= check.Fraction(self.config["target"]))
        if with_environment_mixture:
            self.check_signed_environment_mixture(signed, baseline, descriptor, report)
            return

        clipped = deepcopy(body)
        clipped["tapes"][self.first]["correspondence_sha256"] = put_json({**link, "middle_gap_upper": "1/2"})
        upper = self.replay(installed_response_sha256=endorsed(clipped))["installed_response_application"]
        self.assertEqual(upper["per_tape"][self.first]["gap_upper"], "1")
        self.assertEqual(upper["original_weighted_gap_upper"], "1")

        misplaced = deepcopy(body)
        misplaced["tapes"] = {self.first: None, self.second: selection}
        with self.assertRaisesRegex(ValueError, "changes the original tape or endpoints"):
            self.replay(installed_response_sha256=endorsed(misplaced))

        for field, replacement in (
            ("reviewed_ideal_law_sha256", review["tapes"][self.first]["original_real_law_sha256"]),
            ("terminal_test_sha256", subject["environment_sha256"]),
            ("limit", limit + 1),
        ):
            crossed = deepcopy(body)
            crossed_link = {**link, "context": {**link["context"], field: replacement}}
            crossed["tapes"][self.first]["correspondence_sha256"] = put_json(crossed_link)
            with self.subTest(crossed_endpoint=field), self.assertRaisesRegex(ValueError, "original tape or endpoints"):
                self.replay(installed_response_sha256=endorsed(crossed))

        changed_limit = deepcopy(body)
        changed_limit["limit"] = limit + 1
        changed_limit["tapes"][self.first]["correspondence_sha256"] = put_json(
            {**link, "context": {**link["context"], "limit": limit + 1}})
        with self.assertRaisesRegex(ValueError, "exact installed scope"):
            self.replay(installed_response_sha256=endorsed(changed_limit))

        missing_tape = deepcopy(body)
        del missing_tape["tapes"][self.second]
        with self.assertRaisesRegex(ValueError, "exact positive original tape support"):
            self.replay(installed_response_sha256=endorsed(missing_tape))

        unsigned = json.loads((self.directory / descriptor).read_bytes())
        unsigned["statement_sha256"] = put_json({**body, "limit": limit + 1})
        with self.assertRaisesRegex(ValueError, "signature does not match pinned key"):
            self.replay(installed_response_sha256=put_json(unsigned))

        self.check_installed_response_middle_votes(body, link, occurrence_ids, review, baseline, endorsed)

    def check_signed_environment_mixture(self, signed, baseline, attachment, host_weighted):
        path = check.HERE / "environment_mixture.py"
        mixture = runpy.run_path(str(path))

        def put_json(value):
            return self.put(check.PRICING.canonical(value))

        first, unresolved, zero = [self.put(f"fixture private coin tape {i}".encode()) for i in range(3)]
        private_law = [{"private_tape_sha256": tape, "weight": weight}
                       for tape, weight in ((first, 2), (zero, 0), (unresolved, 1), (first, 1))]
        environment_program = self.put(b"fixture common adaptive private environment program")
        law = put_json({"format": mixture["LAW"], "environment_program_sha256": environment_program,
                        "tapes": private_law})
        profile = self.put((check.PROFILE / "evidence.json").read_bytes())
        manifest = put_json(self.config)
        self.assertEqual(manifest, baseline["manifest_sha256"])
        self.assertEqual(profile, baseline["profile_sha256"])
        common = {
            "environment_program_sha256": environment_program,
            "host_strategy_sha256": self.config["host_policy_sha256"],
            "profile_sha256": profile,
            "installation_sha256": host_weighted["installation_sha256"],
            "private_tape_law_sha256": law,
        }
        randomness = self.put(b"fixture original private randomness is common to both comparisons")
        first_environment = host_weighted["environment_sha256"]
        unresolved_environment = self.put(b"fixture unqualified deterministic environment")
        qualifier = {
            "format": mixture["COMPONENT"],
            "context": {**common, "limit": host_weighted["limit"], "private_tape_sha256": first,
                        "environment_sha256": first_environment, "original_private_randomness_sha256": randomness},
            "manifest_sha256": manifest,
            "installed_response_sha256": attachment,
            **{name: self.put(f"fixture exact private environment correspondence {name}".encode())
               for name in mixture["EVIDENCE"]},
        }
        qualified = put_json(qualifier)
        body = {
            "format": mixture["STATEMENT"], **common, "limit": host_weighted["limit"], "target": "7/8",
            "original_private_randomness_sha256": randomness,
            "components": {
                first: {"environment_sha256": first_environment, "qualification_sha256": qualified},
                unresolved: {"environment_sha256": unresolved_environment, "qualification_sha256": None},
            },
        }

        def replay(statement):
            return mixture["replay"](self.directory, signed(mixture["SELECTION"], statement))

        incomplete = {**body, "components": {first: body["components"][first]}}
        with self.assertRaisesRegex(ValueError, "exact positive original support"):
            replay(incomplete)
        crossed = deepcopy(body)
        crossed["components"][first]["qualification_sha256"] = put_json({
            **qualifier, "context": {**qualifier["context"], "private_tape_sha256": unresolved}})
        with self.assertRaisesRegex(ValueError, "changes the tape or common installation"):
            replay(crossed)
        different_host = self.put(b"another adaptive host strategy")
        crossed_host = deepcopy(body)
        crossed_host["host_strategy_sha256"] = different_host
        crossed_host["components"][first]["qualification_sha256"] = put_json({
            **qualifier, "context": {**qualifier["context"], "host_strategy_sha256": different_host}})
        with self.assertRaisesRegex(ValueError, "changes the original host strategy"):
            replay(crossed_host)
        wrong_environment = deepcopy(body)
        wrong_environment["components"][first] = {"environment_sha256": unresolved_environment,
            "qualification_sha256": put_json({**qualifier,
                "context": {**qualifier["context"], "environment_sha256": unresolved_environment}})}
        with self.assertRaisesRegex(ValueError, "changes the selected environment"):
            replay(wrong_environment)

        raw_path, key_path, signature_path = (self.directory / name for name in
                                             ("private-statement", "other-reviewer-key", "private-statement.sig"))
        raw_statement = check.PRICING.canonical(body)
        raw_path.write_bytes(raw_statement)
        subprocess.run(["openssl", "genpkey", "-algorithm", "RSA", "-pkeyopt", "rsa_keygen_bits:2048",
                        "-out", str(key_path)], check=True, capture_output=True)
        other_public = subprocess.check_output(["openssl", "pkey", "-in", str(key_path), "-pubout"])
        subprocess.run(["openssl", "dgst", "-sha256", "-sign", str(key_path), "-out", str(signature_path),
                        str(raw_path)], check=True, capture_output=True)
        other_signed = put_json({
            "format": mixture["SELECTION"], "observer_key_sha256": self.put(other_public),
            "statement_sha256": self.put(raw_statement), "signature_sha256": self.put(signature_path.read_bytes()),
        })
        with self.assertRaisesRegex(ValueError, "changes the original profile or selected reviewer"):
            mixture["replay"](self.directory, other_signed)

        selected = signed(mixture["SELECTION"], body)
        output = self.directory / "protected-private-environment-result.json"
        args = [sys.executable, "-B", str(path), "--evidence-directory", str(self.directory),
                "--expected-selection-sha256", selected, "--output", str(output)]
        process = subprocess.run(args, capture_output=True, text=True)
        self.assertEqual(process.returncode, 0, process.stderr)
        self.assertEqual(process.stdout, "")
        self.assertEqual(stat.S_IMODE(output.stat().st_mode), 0o600)
        result = json.loads(output.read_bytes())
        self.assertEqual(result["selection_sha256"], selected)
        self.assertEqual(result["proof_sha256"], self.sha(mixture["PROOF"]))
        self.assertEqual(result["observer_key_sha256"], baseline["verified_release_review"]["observer_key_sha256"])
        self.assertEqual(result["original_private_tapes"], private_law)
        self.assertEqual(result["original_private_tape_mass"], 4)
        self.assertEqual(set(result["per_private_tape"]), {first, unresolved})
        self.assertEqual(result["per_private_tape"][first]["gap_upper"], "13/16")
        self.assertEqual(result["per_private_tape"][first]["original_weight"], 3)
        self.assertEqual(result["per_private_tape"][unresolved]["basis"], "unqualified_private_tape")
        self.assertEqual(result["per_private_tape"][unresolved]["real_minus_installed"], {"lower": "-1", "upper": "1"})
        self.assertEqual(result["private_weighted_real_minus_installed"], {"lower": "-55/64", "upper": "55/64"})
        self.assertEqual(result["original_private_weighted_gap_upper"], "55/64")
        policy_descriptor = self.config["host_policy_sha256"]
        host_program = json.loads((self.directory / policy_descriptor).read_bytes())["policy_sha256"]
        self.assertNotEqual(host_program, policy_descriptor)

        def with_host_program(pin):
            statement = {**deepcopy(body), "format": mixture["STATEMENT_WITH_HOST_PROGRAM"], "host_strategy_sha256": pin}
            statement["components"][first]["qualification_sha256"] = put_json({
                **qualifier, "context": {**qualifier["context"], "host_strategy_sha256": pin}})
            return statement

        executable_result = replay(with_host_program(host_program))
        self.assertNotIn("host_strategy_basis", result)
        self.assertEqual(executable_result["host_strategy_basis"], "original_adaptive_policy_program")
        self.assertEqual(executable_result["host_strategy_sha256"], host_program)
        self.assertEqual(executable_result["original_private_weighted_gap_upper"], "55/64")
        self.assertEqual(executable_result["per_private_tape"], result["per_private_tape"])
        for crossed_program in (policy_descriptor, different_host):
            with self.subTest(crossed_program=crossed_program), self.assertRaisesRegex(
                    ValueError, "changes the original host strategy"):
                replay(with_host_program(crossed_program))
        self.assertEqual(result["maximum_private_component_gap_upper"], "1")
        self.assertTrue(result["fits_original_private_weighted_target_conditionally"])
        self.assertFalse(result["fits_maximum_private_component_target_conditionally"])
        self.assertEqual(result["component_inputs"], {first: {"qualification_sha256": qualified,
            "manifest_sha256": manifest, "installed_response_sha256": attachment}})

    def check_installed_response_middle_votes(self, body, first_link, first_alternate, review, baseline, endorsed):
        middle = runpy.run_path(str(check.HERE / "middle_votes.py"))
        continuation = runpy.run_path(str(check.PROOF / "padded-v2-response-continuation-pricing/price.py"))

        def put_json(value):
            return self.put(check.PRICING.canonical(value))

        def audit(context, alternate, ideal_vote, alternate_vote):
            ideal = self.put(f"fixture reviewed ideal occurrence {context['host_tape_sha256']}".encode())
            roster = put_json({
                "format": middle["IDEAL_ROSTER"],
                "context": {name: context[name] for name in middle["IDEAL_SCOPE"]},
                "rows": [{"occurrence_sha256": ideal, "weight": 7}],
            })
            scope = {**context, "reviewed_ideal_roster_sha256": roster}
            derivation = self.put(b"fixture certified original selected terminal scoring")
            ballots = {}
            for arm, occurrences, vote in (("reviewed_ideal", [ideal], ideal_vote),
                                           ("alternate", alternate, alternate_vote)):
                ballots[arm] = [
                    {"occurrence_sha256": occurrence, "scored_proof_sha256": put_json({
                        "format": middle["SCORED_PROOF"], "context": scope, "arm": arm,
                        "occurrence_sha256": occurrence, "ballot": vote, "evidence_sha256": derivation,
                    })}
                    for occurrence in occurrences
                ]
            return put_json({"format": middle["AUDIT"], "context": context,
                             "reviewed_ideal_roster_sha256": roster, "ballots": ballots})

        def result(statement):
            return self.replay(installed_response_sha256=endorsed(statement))["installed_response_application"]

        first = audit(first_link["context"], first_alternate, True, False)
        conflicting = deepcopy(body)
        conflicting["tapes"][self.first]["correspondence_sha256"] = put_json(
            {**first_link, "middle_vote_audit_sha256": first})
        with self.assertRaisesRegex(ValueError, "qualified votes contradict the signed middle gap ceiling"):
            result(conflicting)

        audited_first_link = {name: value for name, value in first_link.items() if name != "middle_gap_upper"}
        audited_first_link["middle_vote_audit_sha256"] = first
        mixed = deepcopy(body)
        mixed["tapes"][self.first]["correspondence_sha256"] = put_json(audited_first_link)
        mixed_report = result(mixed)
        first_tape = mixed_report["per_tape"][self.first]
        self.assertEqual(mixed_report["middle_vote_proof_sha256"], self.sha(check.MIDDLE_VOTE_PROOF))
        self.assertEqual(first_tape["middle_vote_audit"]["audit_sha256"], first)
        self.assertEqual(first_tape["middle_vote_audit"]["by_arm"]["reviewed_ideal"]["original_weight"], 7)
        self.assertEqual(first_tape["middle_vote_audit"]["by_arm"]["alternate"]["original_weight"], 20)
        self.assertEqual(first_tape["middle_vote_audit"]["reviewed_ideal_minus_alternate"],
                         {"lower": "1", "upper": "1"})
        self.assertEqual(first_tape["real_minus_installed"], {"lower": "7/20", "upper": "1"})
        self.assertEqual(mixed_report["per_tape"][self.second], {"basis": "unqualified_tape", "gap_upper": "1"})
        self.assertEqual(mixed_report["original_weighted_real_minus_installed"], {"lower": "1/80", "upper": "1"})
        self.assertEqual(mixed_report["average_tape_absolute_upper"], "1")
        self.assertEqual(mixed_report["original_weighted_gap_upper"], "1")

        second_alt = self.put(b"fixture second-tape original alternate occurrence")
        orig_common = {name: body[name] for name in ("installation_sha256", "limit")}
        env = {"environment_sha256": body["environment_sha256"]}
        alternate_law = put_json({"format": continuation["ORIGINAL"], **orig_common,
                                  "environments": [{**env, "rows": [{"occurrence_sha256": second_alt, "weight": 13}]}]})
        qualification = put_json({
            "format": continuation["QUALIFICATION"], **orig_common, "original_law_sha256": alternate_law,
            "environments": [{**env, "rows": [{"occurrence_sha256": second_alt, "kind": "clean",
                "whole_run_sha256": self.put(b"fixture original second tape clean through its stop")}]}],
        })
        second_selection = {"original_law_sha256": alternate_law, "qualification_sha256": qualification}
        second_context = {**first_link["context"], **second_selection, "host_tape_sha256": self.second,
                          "reviewed_ideal_law_sha256": review["tapes"][self.second]["original_ideal_law_sha256"]}
        second_audit = audit(second_context, [second_alt], False, True)
        second_link = {**audited_first_link, "context": second_context, "middle_vote_audit_sha256": second_audit,
                       "middle_gap_upper": "1"}
        two_tapes = deepcopy(mixed)
        two_tapes["tapes"][self.second] = {**second_selection, "correspondence_sha256": put_json(second_link)}
        scalar = deepcopy(two_tapes)
        scalar["tapes"][self.second]["correspondence_sha256"] = put_json(
            {name: value for name, value in second_link.items() if name != "middle_vote_audit_sha256"})
        scalar_report = result(scalar)
        self.assertNotIn("middle_vote_audit", scalar_report["per_tape"][self.second])
        self.assertEqual(scalar_report["original_weighted_real_minus_installed"],
                         mixed_report["original_weighted_real_minus_installed"])

        transplanted = deepcopy(two_tapes)
        transplanted["tapes"][self.second]["correspondence_sha256"] = put_json(
            {**second_link, "middle_vote_audit_sha256": first})
        with self.assertRaisesRegex(ValueError, "middle vote audit changes the selected original context"):
            result(transplanted)

        report = result(two_tapes)
        self.assertEqual(report["per_tape"][self.first], first_tape)
        self.assertEqual(baseline["selected_policy_selected_test_application"]["per_tape"][self.second]["gap_upper"], "1")
        self.assertEqual(report["per_tape"][self.second]["installed_response_upper"], "0")
        self.assertEqual(report["per_tape"][self.second]["real_minus_installed"], {"lower": "-1", "upper": "0"})
        self.assertEqual(report["original_weighted_real_minus_installed"], {"lower": "1/80", "upper": "3/4"})
        self.assertEqual(report["average_tape_absolute_upper"], "1")
        self.assertEqual(report["original_weighted_gap_upper"], "3/4")

    def exact_original_host_law_intervals(self):
        return {"by_tape": {self.first: {"lower": "3/4", "upper": "3/4"},
                            self.second: {"lower": "1/4", "upper": "1/4"}},
                "other": {"lower": "0", "upper": "0"},
                "qualification_sha256": self.put(b"fixture common deployment host law and tape correspondence")}

    def check_signed_host_law_intervals(self, endorse, baseline):
        field = "application_bound_with_host_law_intervals"
        self.assertNotIn(field, baseline)
        exact = self.exact_original_host_law_intervals()
        self.config["host_law_intervals"] = exact
        with self.assertRaisesRegex(ValueError, "different manifest selection"):
            self.replay()
        self.config["all_policy_bound"] = False
        endorse()
        with self.assertRaisesRegex(ValueError, "host law intervals require the signed all-policy"):
            self.replay()
        self.config["all_policy_bound"] = True
        endorse()

        replayed = self.replay()
        audited = replayed["application_bound_with_audited_exterior"]
        self.assertEqual(audited, baseline["application_bound_with_audited_exterior"])
        self.assertEqual(replayed["all_policy_application_bound"], baseline["all_policy_application_bound"])
        self.assertEqual(replayed["host_law_intervals_proof_sha256"], self.sha(check.HOST_LAW_INTERVALS_PROOF))
        report = replayed[field]
        self.assertEqual(report["status"], "conditional_on_qualified_common_host_law_intervals")
        self.assertEqual(report["scope"], "all_lawful_policies_with_one_common_host_law")
        self.assertEqual(report["conditional_tape_bound_status"], "requires_independent_semantic_qualification")
        self.assertEqual(report["qualification_sha256"], exact["qualification_sha256"])
        self.assertEqual(report["worst_gap_upper"], audited["original_weighted_gap_upper"])
        self.assertEqual(report["worst_gap_upper"], "1/4")
        self.assertTrue(report["fits_target_conditionally"])
        self.assertEqual(report["maximizing_common_host_law"], {
            "by_tape": {self.first: "3/4", self.second: "1/4"}, "other": "0"})

        # The original tape bound remains the same. The wider common law
        # may put one quarter outside the qualified tape support.
        wider = {**exact, "by_tape": {self.first: {"lower": "1/2", "upper": "3/4"},
                                     self.second: {"lower": "1/8", "upper": "1/4"}},
                 "other": {"lower": "1/8", "upper": "1/4"}}
        self.config["host_law_intervals"] = wider
        endorse()
        uncertain = self.replay()
        self.assertEqual(uncertain["all_policy_application_bound"], baseline["all_policy_application_bound"])
        self.assertEqual(uncertain[field]["other_gap_upper"], "1")
        self.assertEqual(uncertain[field]["worst_gap_upper"], "1/2")
        self.assertEqual(uncertain[field]["dual_gap_upper"], "1/2")
        self.assertFalse(uncertain[field]["fits_target_conditionally"])
        self.assertEqual(uncertain[field]["maximizing_common_host_law"], {
            "by_tape": {self.first: "1/2", self.second: "1/4"}, "other": "1/4"})

        crossed = {**wider, "qualification_sha256": self.put(b"different fixture host law qualification")}
        self.config["host_law_intervals"] = crossed
        with self.assertRaisesRegex(ValueError, "different manifest selection"):
            self.replay()

        malformed = (
            ({**wider, "by_tape": {self.first: wider["by_tape"][self.first]}}, "positive|support"),
            ({**wider, "by_tape": {**wider["by_tape"], self.zero: wider["other"]}}, "positive|support"),
            ({**wider, "other": {"lower": "1/2", "upper": "1/4"}}, "lower|interval"),
            ({**exact, "other": {"lower": "1/4", "upper": "1/4"}}, "feasible|normaliz|one"),
        )
        for intervals, error in malformed:
            with self.subTest(intervals=intervals):
                self.config["host_law_intervals"] = intervals
                endorse()
                with self.assertRaisesRegex(ValueError, error):
                    self.replay()

        self.config["host_law_intervals"] = wider
        endorse()
        authority = self.directory / wider["qualification_sha256"]
        original = authority.read_bytes()
        try:
            authority.write_bytes(b"changed protected host law evidence at the signed digest path")
            with self.assertRaisesRegex(ValueError, r"evidence digest mismatch for host_law_intervals\.qualification_sha256"):
                self.replay()
        finally:
            authority.write_bytes(original)

    def check_signed_execution_law_transfer(self, endorse, baseline):
        field = "application_bound_with_execution_law_transfer"
        self.assertNotIn(field, baseline)
        fuel = self.shared["fuel"]
        self.assertEqual(fuel, 3)
        zero = {"by_tape": {tape: {
                    arm: {"initial_mismatch_upper": "0", "round_mismatch_uppers": ["0"] * fuel}
                    for arm in check.ARMS}
                for tape in (self.first, self.second)},
                "qualification_sha256": self.put(b"fixture original execution-law schedule correspondence")}
        self.config["execution_law_transfer"] = zero
        with self.assertRaisesRegex(ValueError, "different manifest selection"):
            self.replay()
        self.config["all_policy_bound"] = False
        endorse()
        with self.assertRaisesRegex(ValueError, "execution.law transfer.*signed all-policy"):
            self.replay()
        self.config["all_policy_bound"] = True
        endorse()
        zero_report = self.replay()[field]
        self.assertEqual(zero_report["status"], "conditional_on_qualified_execution_law_transfer")
        nominal = baseline["application_bound_with_audited_exterior"]
        self.assertEqual(zero_report["original_weighted_gap_upper"], nominal["original_weighted_gap_upper"])
        for tape, nominal_tape in nominal["per_tape"].items():
            corrected = zero_report["per_tape"][tape]
            self.assertEqual(corrected["mismatch_upper_by_arm"], {"real": "0", "ideal": "0"})
            self.assertEqual(corrected["clipped_gap_upper"], nominal_tape["clipped_gap_upper"])

        transfer = deepcopy(zero)
        transfer["by_tape"][self.first] = {
            "real": {"initial_mismatch_upper": "1/4", "round_mismatch_uppers": ["1/4", "0", "0"]},
            "ideal": {"initial_mismatch_upper": "1/8", "round_mismatch_uppers": ["0", "1/4", "0"]},
        }
        transfer["by_tape"][self.second]["real"]["round_mismatch_uppers"][0] = "1/4"
        self.config["execution_law_transfer"] = transfer
        with self.assertRaisesRegex(ValueError, "different manifest selection"):
            self.replay()
        endorse()
        replayed = self.replay()
        self.assertEqual(replayed["all_policy_application_bound"], baseline["all_policy_application_bound"])
        self.assertEqual(replayed["application_bound_with_audited_exterior"], nominal)
        self.assertEqual(replayed["execution_law_transfer_proof_sha256"], self.sha(check.EXECUTION_TRANSFER_PROOF))
        corrected = replayed[field]
        self.assertEqual(corrected["qualification_sha256"], transfer["qualification_sha256"])
        self.assertEqual(corrected["reference_bound_status"], nominal["status"])
        self.assertEqual(corrected["per_tape"][self.first], {
            "modeled_clipped_gap_upper": "0", "mismatch_upper_by_arm": {"real": "7/16", "ideal": "11/32"},
            "raw_gap_upper": "25/32", "clipped_gap_upper": "25/32",
        })
        self.assertEqual(corrected["per_tape"][self.second], {
            "modeled_clipped_gap_upper": "1", "mismatch_upper_by_arm": {"real": "1/4", "ideal": "0"},
            "raw_gap_upper": "5/4", "clipped_gap_upper": "1",
        })
        self.assertEqual(corrected["original_weighted_gap_upper"], "107/128")

        intervals = self.exact_original_host_law_intervals()
        intervals["by_tape"][self.first] = {"lower": "1/2", "upper": "1/2"}
        intervals["other"] = {"lower": "1/4", "upper": "1/4"}
        self.config["host_law_intervals"] = intervals
        endorse()
        composed = self.replay()
        self.assertEqual(composed[field], corrected)
        both = composed["application_bound_with_execution_law_transfer_and_host_law_intervals"]
        self.assertEqual(both["worst_gap_upper"], "57/64")
        self.assertEqual(both["dual_gap_upper"], "57/64")
        self.assertEqual(both["other_gap_upper"], "1")
        self.assertEqual(both["conditional_tape_bound_status"], corrected["status"])
        self.assertEqual(both["maximizing_common_host_law"], {
            "by_tape": {self.first: "1/2", self.second: "1/4"}, "other": "1/4"})
        self.assertEqual(composed["application_bound_with_host_law_intervals"]["worst_gap_upper"], "1/2")

        reference = {name: value for name, value in self.config.items()
                     if name not in ("qualification_sha256", "execution_law_transfer")}
        outcome = [{"joint_outcome_sha256": self.put(b"fixture complete joint next situation"), "weight": 1}]

        def kernel_case(tape, arm, phase):
            case = self.put(f"fixture original protected kernel case {tape}.{arm}.{phase}".encode())
            return {case: {"deployed": outcome, "modeled": outcome}}

        tables = {
            "format": "fv-zdr/padded-v2-execution-kernel-tables/v1",
            "reference_selection_sha256": check.PRICING.digest(check.PRICING.canonical(reference)),
            "by_tape": {tape: {arm: {"initial": kernel_case(tape, arm, "initial"),
                                      "rounds": [kernel_case(tape, arm, index) for index in range(fuel)]}
                                for arm in check.ARMS} for tape in (self.first, self.second)},
        }
        table_pin = self.put(check.PRICING.canonical(tables))
        self.config["execution_law_transfer"] = {**transfer, "kernel_tables_sha256": table_pin}
        endorse()
        with_kernels = self.replay()
        audit = with_kernels["execution_kernel_audit"]
        self.assertEqual(audit["kernel_tables_sha256"], table_pin)
        self.assertEqual(audit["by_tape"], zero["by_tape"])
        self.assertEqual(with_kernels[field]["original_weighted_gap_upper"], "107/128")
        self.assertEqual(with_kernels["application_bound_with_execution_law_transfer_and_host_law_intervals"][
            "worst_gap_upper"], "57/64")
        from_kernels = with_kernels["application_bound_with_audited_execution_kernels"]
        self.assertEqual(from_kernels["original_weighted_gap_upper"], nominal["original_weighted_gap_upper"])
        audited_intervals = with_kernels["application_bound_with_audited_execution_kernels_and_host_law_intervals"]
        self.assertEqual(audited_intervals["worst_gap_upper"], "1/2")
        self.assertEqual(audited_intervals["conditional_tape_bound_status"], from_kernels["status"])
        table_path = self.directory / table_pin
        unmodified = table_path.read_bytes()
        try:
            table_path.write_bytes(b"changed protected kernel tables at their signed digest path")
            with self.assertRaisesRegex(ValueError, "execution kernel tables differs from its selected SHA-256"):
                self.replay()
        finally:
            table_path.write_bytes(unmodified)

        bad_tapes = deepcopy(transfer)
        bad_tapes["by_tape"][self.zero] = bad_tapes["by_tape"][self.first]
        bad_fuel = deepcopy(transfer)
        bad_fuel["by_tape"][self.first]["ideal"]["round_mismatch_uppers"].pop()
        bad_probability = deepcopy(transfer)
        bad_probability["by_tape"][self.first]["real"]["initial_mismatch_upper"] = "5/4"
        for document, error in ((bad_tapes, "positive|support"), (bad_fuel, "fuel|round"),
                                (bad_probability, "probability|between")):
            with self.subTest(error=error):
                self.config["execution_law_transfer"] = document
                endorse()
                with self.assertRaisesRegex(ValueError, error):
                    self.replay()

        self.config["execution_law_transfer"] = transfer
        endorse()
        authority = self.directory / transfer["qualification_sha256"]
        original = authority.read_bytes()
        try:
            authority.write_bytes(b"changed schedule correspondence at the selected digest path")
            with self.assertRaisesRegex(ValueError, r"evidence digest mismatch for execution_law_transfer\.qualification_sha256"):
                self.replay()
        finally:
            authority.write_bytes(original)

    def check_signed_execution_kernel_graph(self, endorse, baseline, policy, native_edge):
        graph_field = "application_bound_with_execution_kernel_graph"
        schedule_field = "application_bound_with_execution_law_transfer"
        intervals_field = "application_bound_with_execution_kernel_graph_and_host_law_intervals"
        self.assertNotIn(graph_field, baseline)
        fuel = self.shared["fuel"]
        self.assertEqual(fuel, 3)
        view = policy["initial_public_history_sha256"]
        action = policy["choices"][self.first][view]

        def outcome(label):
            return self.put(f"fixture complete reachable outcome {label}".encode())

        def rows(*weighted_outcomes):
            return [{"joint_outcome_sha256": pin, "weight": mass} for pin, mass in weighted_outcomes]

        def pair(deployed, modeled=None):
            return {"deployed": deployed, "modeled": deployed if modeled is None else modeled}

        def node(stopped, actions):
            return {"public_history_sha256": view, "stopped": stopped, "deployed_stop_vote": False,
                    "modeled_stop_vote": False, "actions": actions}

        def stopped_arm(pin):
            return {"initial": pair(rows((pin, 1))), "levels": [{pin: node(True, {})}, {}, {}, {}]}

        intervals = self.exact_original_host_law_intervals()
        intervals["by_tape"][self.first] = {"lower": "1/2", "upper": "1/2"}
        intervals["other"] = {"lower": "1/4", "upper": "1/4"}
        self.config["host_law_intervals"] = intervals
        reference = {name: value for name, value in self.config.items()
                     if name not in ("qualification_sha256", "execution_law_transfer")}
        graph = {"format": "fv-zdr/padded-v2-execution-kernel-graph/v1",
                 "reference_selection_sha256": check.PRICING.digest(check.PRICING.canonical(reference)),
                 "by_tape": {tape: {arm: stopped_arm(outcome(f"{tape}.{arm}.stop")) for arm in check.ARMS}
                             for tape in (self.first, self.second)}}
        live, early, late = (outcome(label) for label in ("live", "early stop", "late stop"))
        differing = pair(rows((late, 3), (outcome("deployed mismatch"), 1)),
                         rows((late, 3), (outcome("modeled mismatch"), 1)))
        graph["by_tape"][self.first]["real"] = {
            "initial": pair(rows((live, 1), (early, 1))),
            "levels": [{live: node(False, {action: differing}), early: node(True, {})},
                       {late: node(True, {})}, {}, {}],
        }
        authority = self.put(b"fixture exhaustive original execution kernel graph correspondence")

        def select(document, schedule=None):
            pin = self.put(check.PRICING.canonical(document))
            self.config["execution_law_transfer"] = {"qualification_sha256": authority, "kernel_graph_sha256": pin}
            if schedule is not None:
                self.config["execution_law_transfer"]["by_tape"] = schedule
            return pin

        pin = select(graph)
        with self.assertRaisesRegex(ValueError, "different manifest selection"):
            self.replay()
        endorse()
        replayed = self.replay()
        self.assertNotIn(schedule_field, replayed)
        self.assertNotIn("application_bound_with_audited_execution_kernels", replayed)
        self.assertEqual(replayed["all_policy_application_bound"], baseline["all_policy_application_bound"])
        audit = replayed["execution_kernel_graph_audit"]
        self.assertEqual(audit["kernel_graph_sha256"], pin)
        self.assertEqual(audit["by_tape"][self.first]["real"], {
            "mismatch_upper": "1/8", "retained_lower": "7/8", "reachable_nodes_by_level": [2, 1, 0, 0],
        })
        for tape in (self.first, self.second):
            for arm, detail in audit["by_tape"][tape].items():
                self.assertEqual(check.Fraction(detail["mismatch_upper"])+check.Fraction(detail["retained_lower"]), 1)
                if (tape, arm) != (self.first, "real"):
                    self.assertEqual((detail["mismatch_upper"], detail["reachable_nodes_by_level"]), ("0", [1, 0, 0, 0]))
        bound = replayed[graph_field]
        self.assertEqual(bound["status"], "conditional_on_qualified_execution_kernel_graph")
        self.assertEqual(bound["original_weighted_gap_upper"], "11/32")
        self.assertEqual(bound["per_tape"][self.first]["mismatch_upper_by_arm"], {"real": "1/8", "ideal": "0"})
        self.assertEqual(replayed[intervals_field]["worst_gap_upper"], "9/16")
        self.assertEqual(replayed[intervals_field]["conditional_tape_bound_status"], bound["status"])

        # The same qualified local kernel has a worst round mismatch of
        # 1/4. Only half of the matched initial mass reaches that node.
        schedule = {tape: {arm: {"initial_mismatch_upper": "0", "round_mismatch_uppers": ["0"] * fuel}
                          for arm in check.ARMS} for tape in (self.first, self.second)}
        schedule[self.first]["real"]["round_mismatch_uppers"][0] = "1/4"
        select(graph, schedule)
        endorse()
        both = self.replay()
        self.assertEqual(both[graph_field], bound)
        self.assertEqual(both[schedule_field]["original_weighted_gap_upper"], "7/16")
        self.assertEqual(both["application_bound_with_execution_law_transfer_and_host_law_intervals"][
            "worst_gap_upper"], "5/8")

        crossed = {**graph, "reference_selection_sha256": "0" * 64}
        no_action = deepcopy(graph)
        no_action["by_tape"][self.first]["real"]["levels"][0][live]["actions"].clear()
        no_node = deepcopy(graph)
        no_node["by_tape"][self.first]["real"]["levels"][1].clear()
        no_registry = deepcopy(graph)
        no_registry["by_tape"][self.first]["real"]["levels"][0][live]["public_history_sha256"] = self.put(
            b"fixture unregistered public history for a reached execution node")
        for document, error in ((crossed, "different reference selection"),
                                (no_action, "exact registered non-Stop actions"),
                                (no_node, "exact reachable matched outcomes"),
                                (no_registry, "registered|registry|public history")):
            with self.subTest(error=error):
                select(document)
                endorse()
                with self.assertRaisesRegex(ValueError, error):
                    self.replay()
        select(graph)
        endorse()
        path = self.directory / pin
        original = path.read_bytes()
        try:
            path.write_bytes(b"changed protected kernel graph at its signed digest path")
            with self.assertRaisesRegex(ValueError, "execution kernel graph differs from its selected SHA-256"):
                self.replay()
        finally:
            path.write_bytes(original)

        test_pin = policy["terminal_test_sha256"]
        cases = json.loads((self.directory / test_pin).read_bytes())["by_tape"]
        histories = {"format": "fv-zdr/padded-v2-execution-kernel-histories/v1",
                     "terminal_test_sha256": test_pin, "by_tape": {}}
        original_stops = {**graph, "by_tape": {}}
        for tape in (self.first, self.second):
            history, vote = next(iter(cases[tape].items()))
            histories["by_tape"][tape], original_stops["by_tape"][tape] = {}, {}
            for arm in check.ARMS:
                stopped = outcome(f"{tape}.{arm}.history confirmed stop")
                law = stopped_arm(stopped)
                law["levels"][0][stopped].update(deployed_stop_vote=vote, modeled_stop_vote=vote)
                original_stops["by_tape"][tape][arm] = law
                histories["by_tape"][tape][arm] = [{stopped: {
                    "deployed_history_sha256": history, "modeled_history_sha256": history,
                    "arrival": {"kind": "initial"},
                }}, {}, {}, {}]

        def select_with_histories(document):
            graph_pin = select(document)
            witness = self.put(check.PRICING.canonical({**histories, "kernel_graph_sha256": graph_pin}))
            self.config["execution_law_transfer"]["kernel_graph_histories_sha256"] = witness
            endorse()
            return witness

        witness = select_with_histories(original_stops)
        checked = self.replay()
        self.assertEqual(checked["execution_kernel_graph_audit"]["kernel_graph_histories_sha256"], witness)
        self.assertEqual(checked[graph_field]["original_weighted_gap_upper"], "1/4")
        self.assertEqual(checked[intervals_field]["worst_gap_upper"], "1/2")

        sample, initial, full_history, public_history, sign, observer, observer_key = native_edge
        returned = deepcopy(original_stops)
        original = returned["by_tape"][self.first]["real"]
        parent = next(iter(original["levels"][0]))
        child = outcome("qualified original native receive")
        root_vote = cases[self.first][initial]
        original["levels"][0][parent].update(
            stopped=False, actions={action: pair(rows((child, 1)))},
            deployed_stop_vote=root_vote, modeled_stop_vote=root_vote,
        )
        original["levels"][1][child] = {**node(True, {}), "public_history_sha256": public_history}
        reply = sample["done_reply_sha256"]
        first_history = histories["by_tape"][self.first]["real"]
        stopped_history = first_history[0][parent]
        entered_history = {**stopped_history, "deployed_history_sha256": initial, "modeled_history_sha256": initial}
        first_history[0][parent] = entered_history
        child_history = first_history[1][child] = {
            "deployed_history_sha256": full_history, "modeled_history_sha256": full_history,
            "arrival": {"kind": "returned", "deployed_reply_sha256": reply, "modeled_reply_sha256": reply},
        }
        edge = {"tape_sha256": self.first, "depth": 0, "from_outcome_sha256": parent,
                "action_sha256": action, "to_outcome_sha256": child, "sample": sample}

        def select_native(document, *, crossed=False):
            native_history_pin = select_with_histories(document)
            graph_pin = self.config["execution_law_transfer"]["kernel_graph_sha256"]
            statement = {"purpose": "fv-zdr/padded-v2-execution-kernel-native-edge-endorsement/v1", **edge,
                         "kernel_graph_sha256": graph_pin, "kernel_graph_histories_sha256": native_history_pin,
                         "deployed_reply_sha256": reply}
            if crossed:
                statement["to_outcome_sha256"] = late
            raw = check.PRICING.canonical(statement)
            signature = self.directory / "native-graph-edge.sig"
            sign(observer, raw, signature)
            scoped = {**edge, "scope_endorsement": {"observer_key_sha256": self.put(observer_key.read_bytes()),
                      "statement_sha256": self.put(raw), "signature_sha256": self.put(signature.read_bytes())}}
            native_pin = self.put(check.PRICING.canonical({
                "format": "fv-zdr/padded-v2-execution-kernel-native-returns/v1", "kernel_graph_sha256": graph_pin,
                "kernel_graph_histories_sha256": native_history_pin, "edges": [scoped],
            }))
            self.config["execution_law_transfer"]["kernel_graph_native_returns_sha256"] = native_pin
            endorse()
            return native_pin

        selected = select_native(returned)
        native_result = self.replay()
        audit = native_result["execution_kernel_graph_audit"]
        self.assertEqual(audit["kernel_graph_native_returns_sha256"], selected)
        self.assertEqual(audit["native_return_edges"], [{
            **{key: value for key, value in edge.items() if key != "sample"},
            "deployed_reply_sha256": reply, "native_return_sha256": sample["native_return_sha256"],
        }])
        self.assertEqual(native_result[graph_field]["original_weighted_gap_upper"], "1/4")
        select_native(returned, crossed=True)
        with self.assertRaisesRegex(ValueError, "endorsement names a different graph edge"):
            self.replay()
        first_history[0][parent] = stopped_history
        del first_history[1][child]

        # Lower bounds refer to the original marginal mass even when the
        # remaining outcomes have never been recorded.
        partial = deepcopy(original_stops)
        partial["format"] = "fv-zdr/padded-v2-execution-kernel-lower-graph/v1"
        for tape, arms in partial["by_tape"].items():
            for arm, record in arms.items():
                for side in ("deployed", "modeled"):
                    key = record["initial"][side][0]["joint_outcome_sha256"]
                    lower = "2/3" if (tape, arm, side) == (self.first, "real", "deployed") else "1"
                    record["initial"][side] = [{"joint_outcome_sha256": key, "probability_lower": lower}]
        partial_witness = select_with_histories(partial)
        lower_result = self.replay()
        self.assertEqual(lower_result[graph_field]["status"], "conditional_on_qualified_partial_execution_kernels")
        self.assertEqual(lower_result[graph_field]["original_weighted_gap_upper"], "1/2")
        self.assertEqual(lower_result[intervals_field]["worst_gap_upper"], "2/3")
        self.assertEqual(lower_result["partial_execution_kernel_proof_sha256"], self.sha(check.PARTIAL_KERNEL_PROOF))
        graph_pin = self.config["execution_law_transfer"]["kernel_graph_sha256"]
        anchor = {"format": "fv-zdr/padded-v2-execution-kernel-native-returns/v1",
                  "kernel_graph_sha256": graph_pin, "kernel_graph_histories_sha256": partial_witness,
                  "edges": [{"tape_sha256": self.first, "depth": 0, "from_outcome_sha256": early,
                             "action_sha256": action, "to_outcome_sha256": late, "sample": {},
                             "scope_endorsement": {}}]}
        self.config["execution_law_transfer"]["kernel_graph_native_returns_sha256"] = self.put(check.PRICING.canonical(anchor))
        with self.assertRaisesRegex(ValueError, "different manifest selection"):
            self.replay()
        endorse()
        with self.assertRaisesRegex(ValueError, "outside the reached real graph"):
            self.replay()

        bad_vote = deepcopy(original_stops)
        original_vote = next(iter(bad_vote["by_tape"][self.first]["real"]["levels"][0].values()))
        original_vote["deployed_stop_vote"] = not original_vote["deployed_stop_vote"]
        select_with_histories(bad_vote)
        with self.assertRaisesRegex(ValueError, "Stop.*vote|stop.*vote|terminal.*vote|ballot"):
            self.replay()

        # Native authentication does not fill the unknown remainder.
        lower_returns = deepcopy(partial)
        record = lower_returns["by_tape"][self.first]["real"]
        record["levels"] = deepcopy(original["levels"])
        arrival = [{"joint_outcome_sha256": child, "probability_lower": "1/2"}]
        record["levels"][0][parent]["actions"] = {action: pair(arrival)}
        first_history[0][parent] = entered_history
        first_history[1][child] = child_history
        selected = select_native(lower_returns)
        partial_return = self.replay()
        audit = partial_return["execution_kernel_graph_audit"]
        self.assertEqual(audit["kernel_graph_native_returns_sha256"], selected)
        self.assertEqual(audit["by_tape"][self.first]["real"], {
            "mismatch_upper": "2/3", "retained_lower": "1/3", "reachable_nodes_by_level": [1, 1, 0, 0],
        })
        self.assertEqual(partial_return[graph_field]["original_weighted_gap_upper"], "3/4")
        self.assertEqual(partial_return[intervals_field]["worst_gap_upper"], "5/6")

        self.check_signed_kernel_rosters(lower_returns, endorse, graph_field, partial_return[graph_field])

        index_pin = self.config["execution_law_transfer"]["kernel_graph_rosters_sha256"]
        select(graph)
        self.config["execution_law_transfer"]["kernel_graph_rosters_sha256"] = index_pin
        endorse()
        with self.assertRaisesRegex(ValueError, "rosters require a partial graph"):
            self.replay()

    def check_signed_kernel_rosters(self, lower_graph, endorse, graph_field, expected_bound):
        # Supply independent weight sources for every initial and action
        # column, keeping the native return solely as evidence for its edge.
        transfer = self.config["execution_law_transfer"]
        graph_pin = transfer["kernel_graph_sha256"]
        first_law = None
        rosters = []

        def put_document(document):
            return self.put(check.PRICING.canonical(document))

        for tape, arms in lower_graph["by_tape"].items():
            for arm, inventory in arms.items():
                slots = [(0, None, None, inventory["initial"])]
                for depth, level in enumerate(inventory["levels"]):
                    for source, current in level.items():
                        slots.extend((depth, source, act, law) for act, law in current["actions"].items())
                for depth, source, act, law in slots:
                    for side, column in law.items():
                        self.assertEqual(len(column), 1)
                        mass = check.Fraction(column[0]["probability_lower"])
                        context = {"kernel_graph_sha256": graph_pin, "tape_sha256": tape, "arm": arm,
                                   "side": side, "depth": depth, "from_outcome_sha256": source,
                                   "action_sha256": act}
                        known = put_document({"context": context, "occurrence": 0})
                        unknown = put_document({"context": context, "occurrence": 1})
                        source_pin = put_document({
                            "format": "fv-zdr/padded-v2-execution-kernel-original-roster/v1", "context": context,
                            "occurrences": [{"occurrence_sha256": known, "weight": mass.numerator},
                                            {"occurrence_sha256": unknown, "weight": mass.denominator - mass.numerator}],
                        })
                        labels = {"format": "fv-zdr/padded-v2-execution-kernel-roster/v1", "context": context,
                                  "original_law_sha256": source_pin, "labels": [
                                      {"occurrence_sha256": known,
                                       "joint_outcome_sha256": column[0]["joint_outcome_sha256"]}]}
                        rosters.append(put_document(labels))
                        if first_law is None:
                            first_law = labels
        index = {"format": "fv-zdr/padded-v2-execution-kernel-rosters/v1", "kernel_graph_sha256": graph_pin,
                 "rosters": rosters}
        transfer["kernel_graph_rosters_sha256"] = put_document(index)
        with self.assertRaisesRegex(ValueError, "different manifest selection"):
            self.replay()
        endorse()
        roster_result = self.replay()
        self.assertEqual(roster_result[graph_field], expected_bound)
        self.assertEqual(roster_result["kernel_roster_bounds_proof_sha256"], self.sha(check.KERNEL_ROSTER_PROOF))
        audited = roster_result["execution_kernel_graph_audit"]["original_kernel_rosters"]["by_roster"]
        self.assertEqual(set(audited), set(rosters))
        self.assertEqual(sum(row["unclassified_weight"] for row in audited.values()), 3)

        # Removing the only classification keeps the same weight source and
        # original denominator. Re-signing cannot restore the claimed bound.
        no_labels = put_document({**first_law, "labels": []})
        transfer["kernel_graph_rosters_sha256"] = put_document({**index, "rosters": [no_labels, *rosters[1:]]})
        endorse()
        with self.assertRaisesRegex(ValueError, "exceeds its classified original roster weight"):
            self.replay()

    def check_signed_sampling_campaign(self, endorse, sign, positive_row, registry, second_pair):
        keys = {}
        for role in ("rank_source", "classifier"):
            private = self.directory / f"campaign-{role}.key"
            public = self.directory / f"campaign-{role}.pem"
            subprocess.run(["openssl", "genpkey", "-algorithm", "EC", "-pkeyopt",
                            "ec_paramgen_curve:prime256v1", "-out", private], check=True, capture_output=True)
            subprocess.run(["openssl", "pkey", "-in", private, "-pubout", "-out", public],
                           check=True, capture_output=True)
            keys[role] = private, self.put(public.read_bytes())

        selection = self.config["packet_sampling_plan"]
        old_risk = selection["false_approval_risk"]
        selection["false_approval_risk"] = "1/4"
        selection["campaign"] = {
            "campaign_id_sha256": self.put(b"fixture predeclared sampling campaign"),
            "rank_source_key_sha256": keys["rank_source"][1],
            "classifier_key_sha256": keys["classifier"][1],
            "sampling_law_sha256": self.put(b"fixture authority for uniform shrinking ranks without replacement"),
        }
        endorse()
        baseline = self.replay()
        self.assertNotIn("packet_sampling_campaign", baseline)
        second_plan = baseline["fixed_tape_certificates"][self.second]["packet_sampling_plan"]
        self.assertEqual((second_plan["draws"], second_plan["false_approval_upper"]), (2, "0"))
        context = {"manifest_sha256": baseline["manifest_sha256"],
                   "campaign_id_sha256": selection["campaign"]["campaign_id_sha256"],
                   "plan_sha256": baseline["packet_sampling_plan_sha256"]}
        ranks = {"format": "fv-zdr/padded-v2-residual-ranks/v1", **context,
                 "ranks_by_tape": {self.first: [], self.second: [0, 0]}}
        proof = self.put(b"fixture classification authority for these original sampled units")
        classifications = {"format": "fv-zdr/padded-v2-residual-classifications/v1", **context,
                           "classifier_sha256": selection["classifier_sha256"],
                           "results_by_tape": {self.first: [], self.second: [
                               {"residual_unit": unit, "occurrence_index": index, "row_sha256": positive_row,
                                "unit_offset": 0, "outcome": "pass", "evidence_sha256": proof}
                               for unit, index in ((0, 0), (1, 2))
                           ]}}

        def signed_statement(statement, role):
            private, key_pin = keys[role]
            raw = check.PRICING.canonical(statement)
            signature = self.directory / "packet-campaign.sig"
            sign(private, raw, signature)
            return {"observer_key_sha256": key_pin, "statement_sha256": self.put(raw),
                    "signature_sha256": self.put(signature.read_bytes())}

        def replay_campaign(rank_statement=ranks, results=classifications, *, wrong_role=None):
            rank = signed_statement(rank_statement, "classifier" if wrong_role == "rank_source" else "rank_source")
            inputs = {"format": "fv-zdr/padded-v2-residual-campaign/v1", "ranks": rank,
                      "classifications": signed_statement(
                          {"rank_statement_sha256": rank["statement_sha256"], **results},
                          "rank_source" if wrong_role == "classifier" else "classifier")}
            return self.replay(packet_campaign_sha256=self.put(check.PRICING.canonical(inputs)))

        def check_classified_bound(campaign, packet_upper, audited_weighted_upper):
            bound = campaign["application_bound_with_classified_units"]
            audited = campaign["application_bound_with_classified_units_and_audited_exterior"]
            self.assertEqual(bound["status"], "requires_original_classification_soundness_and_independent_semantic_qualification")
            self.assertEqual(bound["per_tape"][self.first]["packet_upper"], "0")
            second = bound["per_tape"][self.second]
            self.assertEqual(second["packet_upper"], packet_upper)
            self.assertEqual(second["packet_basis"], "classified_distinct_original_units")
            self.assertEqual(bound["original_weighted_gap_upper"], "5/8")
            self.assertEqual(audited["per_tape"][self.second]["packet_upper"], packet_upper)
            self.assertEqual(audited["original_weighted_gap_upper"], audited_weighted_upper)
            intervals = campaign["application_bound_with_classified_units_and_host_law_intervals"]
            self.assertEqual(intervals["worst_gap_upper"], audited_weighted_upper)
            self.assertEqual(intervals["conditional_tape_bound_status"], audited["status"])

        result = replay_campaign()
        campaign = result["packet_sampling_campaign"]
        self.assertEqual(campaign["status"], "all_pass")
        self.assertEqual(campaign["counts_by_tape"], {
            self.first: {"pass": 0, "flagged": 0, "unresolved": 0},
            self.second: {"pass": 2, "flagged": 0, "unresolved": 0},
        })
        self.assertEqual(campaign["false_joint_approval_risk_upper"], "0")
        self.assertEqual(campaign["approval_basis"], "original_unit_count")
        self.assertEqual(campaign["conditional_application_projection"], baseline["packet_sampling_application_projection"])
        self.assertEqual(campaign["conditional_application_projection_with_audited_exterior"],
                         baseline["packet_sampling_application_projection_with_audited_exterior"])
        self.assertEqual(campaign["conditional_application_projection_with_audited_exterior"][
            "original_weighted_gap_upper"], "1/8")
        self.assertEqual(campaign["conditional_application_projection_with_host_law_intervals"],
                         baseline["packet_sampling_application_projection_with_host_law_intervals"])
        self.assertEqual(result["all_policy_application_bound"], baseline["all_policy_application_bound"])
        check_classified_bound(campaign, "0", "1/8")

        for outcome in ("flagged", "unresolved"):
            with self.subTest(outcome=outcome):
                changed = deepcopy(classifications)
                changed["results_by_tape"][self.second][1]["outcome"] = outcome
                campaign = replay_campaign(results=changed)["packet_sampling_campaign"]
                self.assertEqual(campaign["status"], "not_all_pass")
                self.assertEqual(campaign["counts_by_tape"][self.second][outcome], 1)
                self.assertNotIn("false_joint_approval_risk_upper", campaign)
                self.assertNotIn("conditional_application_projection", campaign)
                self.assertNotIn("conditional_application_projection_with_audited_exterior", campaign)
                self.assertNotIn("conditional_application_projection_with_host_law_intervals", campaign)
                self.assertNotIn("approval_basis", campaign)
                check_classified_bound(campaign, "1/2", "1/4")

        # The original digest and within-row offset are identical for these
        # two occurrences. Their indices still distinguish the sampled units.
        crossed = deepcopy(classifications)
        crossed["results_by_tape"][self.second][1]["occurrence_index"] = 0
        with self.assertRaisesRegex(ValueError, "occurrence|sampled|rank|original .*unit"):
            replay_campaign(results=crossed)
        for role in keys:
            with self.subTest(wrong_key_for=role), self.assertRaisesRegex(ValueError, "key|authority"):
                replay_campaign(wrong_role=role)
        with self.assertRaisesRegex(ValueError, "scope|manifest"):
            replay_campaign(rank_statement={**ranks, "manifest_sha256": self.zero})
        with self.assertRaisesRegex(ValueError, "scope|plan"):
            replay_campaign(results={**classifications, "plan_sha256": self.zero})
        with self.assertRaisesRegex(ValueError, "scope|rank"):
            replay_campaign(results={**classifications, "rank_statement_sha256": self.zero})
        non_lists = {**ranks, "ranks_by_tape": {**ranks["ranks_by_tape"], self.first: {}}}
        with self.assertRaisesRegex(ValueError, "ordered list of ranks"):
            replay_campaign(rank_statement=non_lists)

        selection["false_approval_risk"] = "1/2"
        endorse()
        one_draw = self.replay()
        one_plan = one_draw["fixed_tape_certificates"][self.second]["packet_sampling_plan"]
        self.assertEqual((one_plan["draws"], one_plan["false_approval_upper"]), (1, "1/2"))
        one_context = {**context, "manifest_sha256": one_draw["manifest_sha256"],
                       "plan_sha256": one_draw["packet_sampling_plan_sha256"]}
        one_rank = {**ranks, **one_context, "ranks_by_tape": {self.first: [], self.second: [0]}}
        one_result = {**classifications, **one_context, "results_by_tape": {
            self.first: [], self.second: classifications["results_by_tape"][self.second][:1],
        }}
        sampled = replay_campaign(rank_statement=one_rank, results=one_result)["packet_sampling_campaign"]
        self.assertEqual(sampled["status"], "all_pass")
        self.assertEqual(sampled["approval_basis"], "qualified_sampling_law")
        self.assertEqual(sampled["false_joint_approval_risk_upper"], "1/2")
        check_classified_bound(sampled, "1/2", "1/4")

        global_budget = selection.pop("charge_budget")
        caps = {self.first: "1/4", self.second: "0"}
        for input_caps in ({self.first: "1/4"}, {**caps, self.zero: "0"}):
            with self.subTest(input_caps=input_caps):
                selection["charge_budget_by_tape"] = input_caps
                endorse()
                with self.assertRaisesRegex(ValueError, "positive.*tape|packet.*budget.*tape"):
                    self.replay()
        selection["charge_budget_by_tape"] = caps
        selection["charge_budget"] = global_budget
        endorse()
        with self.assertRaisesRegex(ValueError, "packet sampling plan|exactly one.*budget"):
            self.replay()
        del selection["charge_budget"]
        with self.assertRaisesRegex(ValueError, "different manifest selection"):
            self.replay()
        endorse()
        per_tape_plan = self.replay()
        self.assertNotEqual(per_tape_plan["packet_sampling_plan_sha256"], one_draw["packet_sampling_plan_sha256"])
        for tape, budget in caps.items():
            self.assertEqual(per_tape_plan["fixed_tape_certificates"][tape]["packet_sampling_plan"]["charge_budget"],
                             budget)
        cap_context = {**one_context, "manifest_sha256": per_tape_plan["manifest_sha256"],
                       "plan_sha256": per_tape_plan["packet_sampling_plan_sha256"]}
        with self.assertRaisesRegex(ValueError, "scope|manifest|plan"):
            replay_campaign(rank_statement=one_rank, results=one_result)
        per_tape_campaign = replay_campaign(rank_statement={**one_rank, **cap_context},
                                            results={**one_result, **cap_context})["packet_sampling_campaign"]
        self.assertEqual(per_tape_campaign["status"], "all_pass")
        self.assertEqual(per_tape_campaign["false_joint_approval_risk_upper"], "1/2")
        self.assertEqual(per_tape_campaign["conditional_application_projection_with_audited_exterior"],
                         per_tape_plan["packet_sampling_application_projection_with_audited_exterior"])

        self.assertEqual(per_tape_plan["fixed_tape_certificates"][self.second]["packet_sampling_plan"]["draws"], 1)
        individual = per_tape_plan["packet_sampling_target_frontier"][self.second]
        self.assertEqual(individual["status"], "infeasible_fixed_costs")
        weighted = per_tape_plan["packet_sampling_original_weighted_target_frontier"]
        self.assertEqual(set(weighted), {self.first, self.second})
        coordinate = weighted[self.second]
        self.assertEqual(coordinate["packet_budget"], "1")
        self.assertEqual(coordinate["maximum_allowed_bad"], 2)
        self.assertEqual(coordinate["draws"], 0)
        self.assertEqual(coordinate["nominal_local_target"], "8/5")
        self.assertEqual(coordinate["projected_weighted_gap_upper"], "1/4")
        selection["charge_budget_by_tape"] = {**caps, self.second: coordinate["packet_budget"]}
        endorse()
        no_draws = self.replay()
        self.assertNotEqual(no_draws["packet_sampling_plan_sha256"], per_tape_plan["packet_sampling_plan_sha256"])
        first = no_draws["fixed_tape_certificates"][self.first]["packet_sampling_plan"]
        self.assertEqual(first["charge_budget"], caps[self.first])
        second = no_draws["fixed_tape_certificates"][self.second]["packet_sampling_plan"]
        self.assertEqual((second["status"], second.get("draws", 0)), ("budget_proven", 0))
        projection = no_draws["packet_sampling_application_projection_with_audited_exterior"]
        self.assertEqual(projection["per_tape"][self.second]["raw_gap_upper"], "3/2")
        self.assertEqual(projection["per_tape"][self.second]["clipped_gap_upper"], "1")
        self.assertEqual(projection["original_weighted_gap_upper"], coordinate["projected_weighted_gap_upper"])
        self.assertTrue(projection["fits_original_weighted_target_conditionally"])
        self.assertFalse(projection["fits_maximum_target_conditionally"])

        joint = per_tape_plan["packet_sampling_original_weighted_plan"]
        self.assertEqual(joint["status"], "feasible")
        self.assertEqual(joint["minimum_packet_cap"], 2)
        self.assertEqual(joint["charge_budget_by_tape"], {self.first: "1", self.second: "1"})
        self.assertEqual(joint["original_weighted_gap_upper"], "1/4")
        selection["charge_budget_by_tape"] = joint["charge_budget_by_tape"]
        endorse()
        jointly_selected = self.replay()
        self.assertNotEqual(jointly_selected["packet_sampling_plan_sha256"], no_draws["packet_sampling_plan_sha256"])
        for tape, cap in joint["charge_budget_by_tape"].items():
            plan = jointly_selected["fixed_tape_certificates"][tape]["packet_sampling_plan"]
            self.assertEqual((plan["charge_budget"], plan.get("draws", 0)), (cap, 0))
        joint_projection = jointly_selected["packet_sampling_application_projection_with_audited_exterior"]
        self.assertEqual(joint_projection["original_weighted_gap_upper"], joint["original_weighted_gap_upper"])
        self.assertTrue(joint_projection["fits_original_weighted_target_conditionally"])
        del selection["charge_budget_by_tape"]
        selection["charge_budget"] = global_budget

        selection["false_approval_risk"] = "1/4"
        selection["campaign"]["rank_encoding"] = "uniform_words"
        endorse()
        words_plan = self.replay()
        words_context = {**context, "manifest_sha256": words_plan["manifest_sha256"],
                         "plan_sha256": words_plan["packet_sampling_plan_sha256"]}
        words = {"format": "fv-zdr/padded-v2-residual-rank-words/v1", **words_context,
                 "word_streams_by_tape": {
                     self.first: self.put(b""),
                     self.second: self.put((1).to_bytes(17, "big")),
                 }}
        # The word selects rank one of two. The singleton needs no second
        # word, so the mapped original occurrences have reverse order.
        word_results = {**classifications, **words_context, "results_by_tape": {
            self.first: [], self.second: list(reversed(classifications["results_by_tape"][self.second])),
        }}
        word_campaign = replay_campaign(rank_statement=words, results=word_results)["packet_sampling_campaign"]
        self.assertEqual(word_campaign["status"], "all_pass")
        self.assertEqual(word_campaign["conditional_application_projection"],
                         words_plan["packet_sampling_application_projection"])
        self.assertEqual(word_campaign["conditional_application_projection_with_audited_exterior"],
                         words_plan["packet_sampling_application_projection_with_audited_exterior"])
        with self.assertRaisesRegex(ValueError, "fields|scope|purpose|encoding"):
            replay_campaign(rank_statement={**ranks, **words_context}, results=word_results)
        stream = self.directory / words["word_streams_by_tape"][self.second]
        original = stream.read_bytes()
        try:
            stream.write_bytes(bytes(17))
            with self.assertRaisesRegex(ValueError, "residual entropy SHA-256 differs"):
                replay_campaign(rank_statement=words, results=word_results)
        finally:
            stream.write_bytes(original)

        def replay_synchronized_campaign():
            selection["campaign"]["synchronization_registry_sha256"] = self.put(check.PRICING.canonical(registry))
            endorse()
            plan = self.replay()
            scope = {"manifest_sha256": plan["manifest_sha256"], "plan_sha256": plan["packet_sampling_plan_sha256"]}
            proof = registry["by_tape"][self.second][positive_row]
            certified = {**word_results, **scope, "results_by_tape": {
                self.first: [], self.second: [
                    {**row, "evidence_sha256": proof} for row in word_results["results_by_tape"][self.second]
                ],
            }}
            return replay_campaign(rank_statement={**words, **scope}, results=certified)

        replayed = replay_synchronized_campaign()
        strong = replayed["packet_sampling_campaign"]
        self.assertEqual(strong["status"], "all_pass")
        self.assertEqual(strong["new_synchronized_weight_by_tape"][self.second], 2)
        self.assertEqual(strong["application_bound_with_replayed_rows"]["per_tape"][self.second]["packet_upper"], "0")
        audited = strong["application_bound_with_replayed_rows_and_audited_exterior"]
        self.assertEqual(audited["per_tape"][self.second]["packet_upper"], "0")
        self.assertEqual(audited["original_weighted_gap_upper"], "1/8")
        interval_rows = strong["application_bound_with_replayed_rows_and_host_law_intervals"]
        self.assertEqual(interval_rows["worst_gap_upper"], "1/8")
        self.assertEqual(interval_rows["conditional_tape_bound_status"], audited["status"])
        self.assertEqual(replayed["all_policy_application_bound"]["per_tape"][self.second]["packet_upper"], "1")

        # The digest and signed outcome agree. The replay must still reject
        # the registered table when its ideal arm omits the allowed action.
        law = json.loads((self.directory / second_pair["ideal_law_sha256"]).read_bytes())
        incomplete = {**second_pair, "ideal_law_sha256": self.put(check.PRICING.canonical({**law, "transitions": []}))}
        registry["by_tape"][self.second][positive_row] = self.put(check.PRICING.canonical(incomplete))
        with self.assertRaisesRegex(ValueError, "synchroniz"):
            replay_synchronized_campaign()

        del selection["campaign"]
        selection["false_approval_risk"] = old_risk

    def test_protected_cli_receipt(self):
        self.manifest.write_bytes(check.PRICING.canonical(self.config))
        output = self.directory / "proof-review.json"
        args = [sys.executable, "-B", str(check.HERE / "check.py"), str(self.manifest),
                "--expected-manifest-sha256", self.sha(self.manifest), "--evidence-directory",
                str(self.directory), "--output", str(output)]
        subprocess.run(args, check=True, capture_output=True)
        self.assertEqual(stat.S_IMODE(output.stat().st_mode), 0o600)
        self.assertEqual(json.loads(output.read_bytes())["weighted_gap_upper"], "29/80")
        self.assertNotEqual(subprocess.run(args, capture_output=True).returncode, 0)

    def test_same_row_charge_keeps_original_duplicate_and_unresolved_weights(self):
        roster = [(self.first, 3), (self.zero, 0), (self.first, 5), (self.second, 7)]
        authority = self.put(b"test paired ballot authority")
        pair = {"real": True, "ideal": False, "authority_sha256": authority}
        report, _ = check.PACKET_BALLOT["charge"]({self.first: pair, self.zero: pair}, roster, check.PRICING)
        self.assertEqual(report, {"qualified_disagreement_weight": 8, "unresolved_weight": 7,
                                  "disagreement_weight_upper": 15})
        with self.assertRaisesRegex(ValueError, "different original roster row"):
            check.PACKET_BALLOT["charge"]({authority: pair}, roster, check.PRICING)

    def test_all_terminal_tests_requires_qualified_signed_inputs(self):
        self.config["all_terminal_tests"] = 1
        with self.assertRaisesRegex(ValueError, "must be a Boolean"):
            self.replay()
        self.config["all_terminal_tests"] = True
        with self.assertRaisesRegex(ValueError, "requires signed release review"):
            self.replay()

    def test_all_terminal_tests_keeps_unknown_tapes_and_both_original_weights(self):
        tapes = [(self.first, 2), (self.zero, 0), (self.second, 1), (self.first, 1)]
        prices = {self.first: {"price": {"packet_upper": "0", "raw_gap_upper": "1/4"},
                               "audited_same_row_ballots": {"selected_policy_any_test_packet_upper": "1/4"}},
                  self.second: {"price": {"packet_upper": "0", "raw_gap_upper": "1/4"}}}
        for row in prices.values():
            row["all_terminal_tests_qualification"] = {"qualification_sha256": self.first}
        report = check.selected_journal_application(tapes, prices, check.Fraction(5, 8), all_tests=True)
        self.assertEqual(report["per_tape"][self.first]["packet_upper"], "1/4")
        self.assertEqual(report["per_tape"][self.second]["packet_upper"], "1")
        self.assertEqual(report["original_weighted_gap_upper"], "5/8")
        self.assertTrue(report["fits_original_weighted_target_conditionally"])

    def test_selected_application_preserves_exterior_costs_and_clips_per_tape(self):
        tapes = [(self.first, 2), (self.zero, 0), (self.second, 1), (self.first, 1)]
        prices = {self.first: {"price": {"packet_upper": "3/4", "raw_gap_upper": "1"},
                               "audited_same_row_ballots": {"selected_policy_any_test_packet_upper": "1/4"}},
                  self.second: {"price": {"packet_upper": "1/2", "raw_gap_upper": "3/2"}}}
        report = check.selected_journal_application(tapes, prices, check.Fraction(5, 8))
        self.assertEqual(report["per_tape"][self.first]["gap_upper"], "1/2")
        self.assertEqual(report["per_tape"][self.second]["gap_upper"], "1")
        self.assertEqual(report["original_weighted_gap_upper"], "5/8")
        self.assertTrue(report["fits_original_weighted_target_conditionally"])

    def test_journal_distance_preserves_row_mass_and_matches_across_indices(self):
        distance = check.PACKET_BALLOT["journal_distance"]
        population = [("a", 2), ("b", 1), ("b", 2), ("c", 1), ("z", 0)]
        real = {"a": "left", "b": "right", "c": "left"}
        ideal = {"a": "right", "b": "left", "c": "right"}
        self.assertEqual(distance(population, {"real": real, "ideal": ideal}),
                         {"original_weight": 6, "real_known_weight": 6, "ideal_known_weight": 6,
                          "overlap_weight_lower": 6, "complete_marginals": True})
        del real["c"]
        del ideal["b"]
        self.assertEqual(distance(population, {"real": real, "ideal": ideal}),
                         {"original_weight": 6, "real_known_weight": 5, "ideal_known_weight": 3,
                          "overlap_weight_lower": 3, "complete_marginals": False})

    def test_same_row_terminal_replay_preserves_a_false_ballot(self):
        packet = check.PACKET_BALLOT
        journals, cases = {}, {}
        for arm, decision in (("real", False), ("ideal", True)):
            history = self.put(f"original qualified {arm} full journal".encode())
            cases[history] = decision
            journals[f"{arm}_journal_sha256"] = self.put(check.PRICING.canonical({
                "format": packet["JOURNAL"], "host_tape_sha256": self.first, "packet_row_sha256": self.second,
                "orientation": arm, "history_sha256": history,
            }))
        test = self.put(check.PRICING.canonical({"format": packet["TEST"], "by_tape": {self.first: cases}}))
        journals["authority_sha256"] = self.put(b"qualified original terminal pair")

        def replay(row, pair, roles):
            return check.replay_terminal_pair(self.directory, self.first, row, pair,
                                              {"terminal_test_sha256": test}, {}, roles)

        report, _ = packet["charge"]({self.second: journals}, [(self.second, 3)], check.PRICING, replay)
        self.assertEqual(report, {"qualified_disagreement_weight": 3, "unresolved_weight": 0,
                                  "disagreement_weight_upper": 3, "terminal_test_replayed_weight": 3})

    def test_terminal_trace_replays_exact_policy_fuel_and_silent_stop(self):
        trace = check.TERMINAL_TRACE
        packet = check.PACKET_BALLOT
        history = self.put(b"original full history at the initial cursor")
        public = self.put(b"original public history at the initial cursor")
        start = {"state_sha256": self.put(b"original initial model state"), "history_sha256": history,
                 "public_history_sha256": public, "remaining_fuel": self.shared["fuel"]}
        action = self.put(b"original selected receive")
        reply = self.put(b"original full authorized receive reply")
        projection = self.put(b"authorized public reply projection")
        wait = self.put(b"original next wait")
        full = self.put(check.PRICING.canonical([check.BRANCH["HISTORY"], history, action, reply]))
        next_public = check.BRANCH["public_history_after"](check.PRICING, public, action, projection)
        policy = {"initial_public_history_sha256": public, "public_replies": {reply: projection},
                  "choices": {self.first: {public: action, next_public: wait}}}
        policy["terminal_test_sha256"] = self.put(check.PRICING.canonical({
            "format": packet["TEST"], "by_tape": {self.first: {full: False}},
        }))
        scope = {"shared": self.shared, "profile_sha256": self.config["profile_sha256"],
                 "price_request_sha256": self.config["price_requests"][self.first]}
        context = {**scope, "host_tape_sha256": self.first, "packet_row_sha256": self.second,
                   "orientation": "real", "terminal_test_sha256": policy["terminal_test_sha256"]}
        after = {"state_sha256": self.put(b"original reached model"), "history_sha256": full,
                 "public_history_sha256": next_public, "remaining_fuel": self.shared["fuel"] - 1}
        authority = self.put(b"qualified original modeled transitions")
        returned = {"from": start, "action_sha256": action, "steps": 1, "kind": "returned",
                    "successor_sha256": after["state_sha256"], "reply_sha256": reply, "authority_sha256": authority}
        stopped = {"from": after, "action_sha256": wait, "steps": 1, "kind": "silent_stop",
                   "successor_sha256": self.put(b"qualified silent terminal state"), "reply_sha256": None,
                   "authority_sha256": authority}

        def ballot(rows, indices, test_policy=policy, journals=None):
            law = {"format": trace["LAW"], "context": context, "initial": start, "transitions": rows}
            path = {"format": trace["FORMAT"], "context": context,
                    "transition_law_sha256": self.put(check.PRICING.canonical(law)), "transition_indices": indices}
            journal = {"format": packet["JOURNAL"], "host_tape_sha256": self.first, "packet_row_sha256": self.second,
                       "orientation": "real", "history_sha256": full,
                       "trace_sha256": self.put(check.PRICING.canonical(path))}
            pair = {"real_journal_sha256": self.put(check.PRICING.canonical(journal)), "ideal_journal_sha256": None}
            return check.replay_terminal_pair(self.directory, self.first, self.second, pair, test_policy, {}, {}, scope,
                                              full_journals=journals)[0]

        journals = {"real": {}, "ideal": {}}
        self.assertIsNone(ballot([returned, stopped], [0], journals=journals))
        self.assertEqual(journals, {"real": {}, "ideal": {}})
        unknown_choice = {**policy, "choices": {self.first: {public: action}}}
        self.assertIsNone(ballot([returned], [0], unknown_choice))
        self.assertIs(ballot([returned, stopped], [0, 1], journals=journals), False)
        self.assertEqual(journals, {"real": {self.second: full}, "ideal": {}})
        explicitly_stopped = {**policy, "choices": {self.first: {public: action, next_public: None}}}
        self.assertIs(ballot([returned], [0], explicitly_stopped), False)
        self.assertIs(ballot([{**returned, "steps": self.shared["fuel"]}], [0]), False)
        with self.assertRaisesRegex(ValueError, "different original public-policy action"):
            ballot([{**returned, "action_sha256": wait}], [0])
        with self.assertRaisesRegex(ValueError, "crosses the original state, history or fuel"):
            ballot([returned, {**stopped, "from": start}], [0, 1])
        with self.assertRaisesRegex(ValueError, "continues outside an original live transition"):
            ballot([returned, stopped], [0, 1, 1])

    def test_synchronized_row_checks_every_action_and_the_full_terminal_test(self):
        trace, packet = check.TERMINAL_TRACE, check.PACKET_BALLOT
        phase = self.put(b"original shared full starting history")
        view = self.put(b"original shared public starting view")
        read = self.put(b"selected original receive")
        wait = self.put(b"another lawful original wait")
        reply = self.put(b"first complete reply")
        other_reply = self.put(b"second complete reply with different private input")
        projected = self.put(b"shared authorized public projection")
        reached = {value: self.put(check.PRICING.canonical([check.BRANCH["HISTORY"], phase, read, value]))
                   for value in (reply, other_reply)}
        authority = self.put(b"qualified transitions of the original singleton row")
        scope = {"shared": self.shared, "price_request_sha256": self.config["price_requests"][self.first]}
        choices = {view: frozenset((read, wait))}

        def charge(*, allowed=choices, right_reply=reply, include_wait=True, other_vote=True, right_wait_return=False):
            test = self.put(check.PRICING.canonical({"format": packet["TEST"], "by_tape": {
                self.first: {reached[reply]: True, reached[other_reply]: other_vote}}}))
            policy = {"initial_public_history_sha256": view, "public_replies": {reply: projected, other_reply: projected},
                      "choices": {self.first: {view: read}}, "terminal_test_sha256": test}
            context = {**scope, "host_tape_sha256": self.first, "packet_row_sha256": self.second,
                       "terminal_test_sha256": test}
            sync = {"format": trace["SYNCHRONIZED"], "context": context}
            for arm in check.ARMS:
                start = {"state_sha256": self.put(f"original {arm} state".encode()), "history_sha256": phase,
                         "public_history_sha256": view, "remaining_fuel": self.shared["fuel"]}
                base = {"from": start, "steps": self.shared["fuel"], "authority_sha256": authority,
                        "successor_sha256": self.put(f"original reached {arm} state".encode())}
                returned = {**base, "action_sha256": read, "kind": "returned",
                            "reply_sha256": reply if arm == "real" else right_reply}
                stopped = {**base, "action_sha256": wait, "kind": "silent_stop", "reply_sha256": None}
                if arm == "ideal" and right_wait_return:
                    stopped.update(kind="returned", reply_sha256=reply)
                transitions = [returned, stopped] if arm == "real" or include_wait else [returned]
                law = {"format": trace["LAW"], "context": {**context, "orientation": arm},
                       "initial": start, "transitions": transitions}
                sync[f"{arm}_law_sha256"] = self.put(check.PRICING.canonical(law))
            pin = self.put(check.PRICING.canonical(sync))

            identical_history_rows = set()

            def replay(row, digest, roles):
                return check.replay_synchronized_pair(self.directory, self.first, row, digest, policy, allowed,
                                                      {}, roles, scope, identical_history_rows=identical_history_rows)

            result, _ = packet["charge"]({self.second: {"synchronization_sha256": pin, "authority_sha256": authority}},
                                         [(self.second, 2), (self.second, 3)], check.PRICING, replay_sync=replay)
            return (result["synchronized_ballot_weight"], result["disagreement_weight_upper"],
                    result["policy_uniform_disagreement_weight_upper"], identical_history_rows)

        self.assertEqual(charge(), (5, 0, 0, {self.second}))
        self.assertEqual(charge(right_reply=other_reply), (5, 0, 0, set()))
        self.assertEqual(charge(right_reply=other_reply, other_vote=False), (0, 5, 5, set()))
        self.assertEqual(charge(include_wait=False), (0, 5, 5, set()))
        self.assertEqual(charge(right_wait_return=True), (0, 5, 5, set()))
        self.assertEqual(charge(allowed={}), (0, 5, 5, set()))
        with self.assertRaisesRegex(ValueError, "outside the synchronized legal action set"):
            charge(allowed={view: frozenset((wait,))})


if __name__ == "__main__":
    unittest.main()
