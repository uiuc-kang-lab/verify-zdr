"""Replay serial installation and stopped endorsements with ephemeral keys."""
import json
import lzma
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import qualify

ARCHIVE = qualify.PROOF / "padded-x86-nitro/native-client-session"


def openssl(*args):
    subprocess.run(["openssl", *args], capture_output=True, check=True)


def key(work, name):
    secret = work / (name + ".key")
    public = work / (name + ".pub")
    openssl("genpkey", "-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:P-256", "-out", secret)
    openssl("pkey", "-in", secret, "-pubout", "-out", public)
    pin, _ = qualify.BASE["witness"].snapshot_public(public, work / (name + ".snapshot"))
    return secret, public, pin


def sign(key_path, data, signature):
    subject = signature.with_suffix(".payload")
    subject.write_bytes(data)
    openssl("dgst", "-sha256", "-sign", key_path, "-out", signature, subject)


class SerialQualification(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls._temp.cleanup)
        root = Path(cls._temp.name)
        cls.operator, operator_pub, operator_pin = key(root, "operator")
        cls.observer, observer_pub, observer_pin = key(root, "observer")
        policy = root / "policy.json"
        policy.write_bytes((ARCHIVE / "policy.json").read_bytes())
        sign(cls.operator, policy.read_bytes(), policy.with_name(policy.name + ".sig"))
        client = root / "x86-client"
        client.write_bytes(lzma.decompress((ARCHIVE.parent / "nitro-client-x86.xz").read_bytes()))
        cls.identities = dict(client=client, policy=policy, operator_key=operator_pub,
                              observer_key=observer_pub, expected_operator_spki=operator_pin,
                              expected_observer_spki=observer_pin, address=19,
                              launch_id="ephemeral-serial-test-enrollment", port=8000)

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)
        self.installation = self.work / "installation.sig"
        self.witness = self.work / "observer.sig"
        sign(self.operator, qualify.installation(**self.identities), self.installation)

    def reached(self, pending=False):
        clock = qualify.STOP["tcp"]
        log = clock.Log()
        transfers = [b"\0\0\0\x20"]
        challenge = None if pending else bytes(range(32)).hex()
        if challenge is not None:
            transfers.append(bytes.fromhex(challenge))
        rows = []
        for ordinal, returned in enumerate(transfers):
            log.returned(clock.CLIENT, "recv", len(returned), returned, ordinal * 2, ordinal * 2 + 1)
            rows.append({"ordinal": ordinal, "leg": clock.CLIENT, "method": "recv", "demand": len(returned),
                         "transferred_hex": returned.hex(), "ending": None})
        sockets = self.work / "sockets.json"
        sockets.write_bytes(qualify.GATE.canonical(log.archive()))
        outstanding = None if not pending else {"ordinal": 1, "leg": clock.CLIENT, "method": "recv", "demand": 32}
        record = {
            "schema": "fv-zdr/native-v2-serial-capture/v1",
            "platform": "linux-x86_64",
            "clock": "original-observer-monotonic-elapsed-ns",
            "address": self.identities["address"],
            "launch_id": self.identities["launch_id"],
            "challenge": challenge,
            "client_sha256": qualify.BASE["launcher"].CLIENT,
            "policy_sha256": qualify.BASE["launcher"].POLICY,
            "profile_sha256": qualify.capture_sources(),
            "socket_returns_sha256": qualify.BASE["sha"](sockets.read_bytes()),
            "stop_before_ns": 10,
            "stop_after_ns": 11,
            "serial": {"epoch": self.identities["launch_id"], "address": self.identities["address"],
                       "returned": rows, "outstanding": outstanding, "ending": "stopped"},
            "observations": [],
            "ownership_checks": [],
            "input_mode": "protected_fd",
            "completed_fixture": False,
        }
        capture = self.work / "serial.json"
        capture.write_bytes(qualify.GATE.canonical(record))
        return dict(self.identities, installation_signature=self.installation,
                    socket_returns=sockets, serial_capture=capture, challenge=challenge), record

    def verify(self, arguments):
        payload = qualify.qualify(**arguments)
        sign(self.observer, payload, self.witness)
        receipt = json.loads(qualify.qualify(observer_signature=self.witness, **arguments))
        self.assertEqual(receipt["operation"], "verified_protected_serial_stop_review")
        self.assertEqual(receipt["statement_sha256"], qualify.BASE["sha"](payload))
        self.assertEqual(receipt["statement"], json.loads(payload))
        return receipt["statement"]["stopped_evidence"]["projection"]

    def test_endorsed_stop_binds_source_profile_and_reached_challenge(self):
        arguments, record = self.reached()
        receipt = self.verify(arguments)
        self.assertEqual(receipt["returned_calls"], 2)
        self.assertEqual(receipt["challenge_bytes_observed"], 32)
        self.assertEqual(receipt["input_mode"], "protected_fd")
        self.assertIsNone(receipt["service_confirmation"])
        record["input_mode"] = "public_fixture"
        arguments["serial_capture"].write_bytes(qualify.GATE.canonical(record))
        with self.assertRaisesRegex(ValueError, "signature does not match"):
            qualify.qualify(observer_signature=self.witness, **arguments)
        record["input_mode"] = "protected_fd"
        record["stop_after_ns"] += 1
        arguments["serial_capture"].write_bytes(qualify.GATE.canonical(record))
        with self.assertRaisesRegex(ValueError, "signature does not match"):
            qualify.qualify(observer_signature=self.witness, **arguments)

    def test_operator_signature_binds_relay_port_and_enrollment(self):
        arguments, _ = self.reached()
        for key_name, replacement in (("port", 8001), ("launch_id", "crossed"), ("address", 20)):
            with self.subTest(key_name):
                with self.assertRaisesRegex(ValueError, "signature does not match"):
                    qualify.qualify(**dict(arguments, **{key_name: replacement}))

    def test_guarded_installation_binds_sampled_prescribed_relay_lifetime(self):
        arguments, record = self.reached()
        inputs = dict(self.identities, relay_pid=449, relay_start_ticks=902)
        installation = qualify.installation(**inputs)
        relay = json.loads(installation)["relay"]
        sign(self.operator, installation, self.installation)
        arguments.update(relay_pid=449, relay_start_ticks=902)
        record["relay_custody"] = {
            "pid": relay["pid"], "start_ticks": relay["start_ticks"], "executable_sha256": relay["executable_sha256"],
            "binding": {"local_fd": 4, "local_identity": [4, 18], "local_address": ["127.0.0.1", 5222],
                        "relay_address": ["127.0.0.1", relay["port"]], "relay_inode": 22, "relay_fds": [7, 8]},
            "enrollment_ns": [0, 0], "checks": [],
        }
        arguments["serial_capture"].write_bytes(qualify.GATE.canonical(record))
        result = self.verify(arguments)
        self.assertEqual(result["relay_custody"], record["relay_custody"])
        for field, value in (("pid", 450), ("start_ticks", 903), ("executable_sha256", "0" * 64)):
            altered = {**record, "relay_custody": {**record["relay_custody"], field: value}}
            arguments["serial_capture"].write_bytes(qualify.GATE.canonical(altered))
            with self.assertRaisesRegex(ValueError, "authorized relay lifetime"):
                qualify.qualify(**arguments)
        with self.assertRaisesRegex(ValueError, "signature does not match"):
            qualify.qualify(**dict(arguments, relay_start_ticks=903))

    def test_vsock_mode_binds_cid_port_and_independent_launch(self):
        arguments, record = self.reached()
        guard = dict(relay_pid=449, relay_start_ticks=902, enclave_cid=34)
        inputs = dict(self.identities, **guard)
        installation = qualify.installation(**inputs)
        relay = json.loads(installation)["relay"]
        self.assertEqual((relay["enclave_cid"], relay["guest_port"]), (34, 5000))
        sign(self.operator, installation, self.installation)
        arguments.update(guard)
        record["relay_custody"] = {
            "pid": relay["pid"], "start_ticks": relay["start_ticks"], "executable_sha256": relay["executable_sha256"],
            "binding": {"local_fd": 4, "local_identity": [4, 18], "local_address": ["127.0.0.1", 5222],
                        "relay_address": ["127.0.0.1", relay["port"]], "relay_inode": 22, "relay_fds": [7, 8]},
            "enrollment_ns": [0, 0], "checks": [], "enclave_cid": 34, "guest_port": 5000,
            "vsock_binding": {"socket": {"identity": [4, 24], "cookie": 30, "local": [3, 7000],
                                         "peer": [34, 5000]}, "relay_fds": [9, 10]},
        }
        path = arguments["serial_capture"]
        path.write_bytes(qualify.GATE.canonical(record))
        self.assertEqual(self.verify(arguments)["relay_custody"], record["relay_custody"])
        with self.assertRaisesRegex(ValueError, "signature does not match"):
            qualify.qualify(**dict(arguments, enclave_cid=35))
        record["relay_custody"]["enclave_cid"] = 35
        record["relay_custody"]["vsock_binding"]["socket"]["peer"][0] = 35
        path.write_bytes(qualify.GATE.canonical(record))
        with self.assertRaisesRegex(ValueError, "protected VSOCK sampling differs"):
            qualify.qualify(**arguments)

        launch = self.work / "launch.json"
        launch.write_text(json.dumps({"EnclaveID": inputs["launch_id"], "EnclaveCID": 35}))
        output = self.work / "capture"
        with self.assertRaisesRegex(ValueError, "different authorized enclave CID"):
            qualify.capture_authorized(installation_signature=self.installation, launch=launch, output=output,
                                       journal=self.work / "protected.json", timeout=3, **inputs)
        self.assertFalse(output.exists())

    def test_operator_signature_binds_the_review_helpers(self):
        arguments, _ = self.reached()
        installation = json.loads(qualify.installation(**self.identities))
        self.assertIn("tee/release/gate.py", installation["review_sources_sha256"])
        installation["review_sources_sha256"]["tee/release/gate.py"] = "0" * 64
        sign(self.operator, qualify.GATE.canonical(installation), self.installation)
        with self.assertRaisesRegex(ValueError, "signature does not match"):
            qualify.qualify(**arguments)

    def test_pending_callback_needs_exact_authority(self):
        arguments, record = self.reached(pending=True)
        with self.assertRaisesRegex(ValueError, "different authorized outstanding"):
            qualify.qualify(**arguments)
        permit = self.work / "pending.json"
        pending = record["serial"]["outstanding"]
        permit.write_bytes(qualify.GATE.canonical(pending))
        result = self.verify(dict(arguments, authorized_pending=permit))
        self.assertEqual(result["admitted_callback"], pending)
        self.assertEqual(result["returned_calls"], 1)
        permit.write_bytes(qualify.GATE.canonical(dict(pending, demand=31)))
        with self.assertRaisesRegex(ValueError, "different authorized outstanding"):
            qualify.qualify(**dict(arguments, authorized_pending=permit))

    def test_capture_refuses_crossed_launch_before_opening_sockets(self):
        metadata = self.work / "launch.json"
        metadata.write_text(json.dumps({"EnclaveID": "crossed"}))
        output = self.work / "release"
        with self.assertRaisesRegex(ValueError, "another authorized serial enrollment"):
            qualify.capture_authorized(installation_signature=self.installation, launch=metadata,
                                       output=output, journal=self.work / "journal.json",
                                       timeout=1, **self.identities)
        self.assertFalse(output.exists())

    def test_signed_return_binds_global_ordinal_and_complete_model_frame(self):
        source_test = qualify.RETURN_PROJECTION.with_name("test_project.py")
        fixture = subprocess.check_output([sys.executable, "-B", "-c", """
import json
import runpy
import sys
source = runpy.run_path(sys.argv[1])
sockets, capture, request = source["fixture"](source["FIRST"])
print(json.dumps([sockets.hex(), capture, request, source["FRAME"].hex()]))
""", str(source_test)])
        sockets, record, request, frame = json.loads(fixture)
        address, launch_id = self.identities["address"], self.identities["launch_id"]
        record.update(address=address, launch_id=launch_id,
                      client_sha256=qualify.BASE["launcher"].CLIENT,
                      policy_sha256=qualify.BASE["launcher"].POLICY,
                      profile_sha256=qualify.capture_sources())
        record["serial"].update(address=address, epoch=launch_id)
        request["address"] = address
        files = {
            "socket_returns": bytes.fromhex(sockets),
            "serial_capture": qualify.GATE.canonical(record),
            "authorized_return": qualify.GATE.canonical(request),
            "response_frame": bytes.fromhex(frame),
        }
        arguments = dict(self.identities, installation_signature=self.installation, challenge=record["challenge"])
        for name, data in files.items():
            arguments[name] = self.work / name
            arguments[name].write_bytes(data)
        payload = qualify.qualify(**arguments)
        sign(self.observer, payload, self.witness)
        result = json.loads(qualify.qualify(observer_signature=self.witness, **arguments))
        evidence = result["statement"]["stopped_evidence"]
        self.assertEqual(evidence["authorized_return_request"], request)
        self.assertEqual(evidence["response_frame_sha256"], qualify.BASE["sha"](files["response_frame"]))
        observed = evidence["returned_response"]["observation"]
        self.assertGreater(observed["ordinal"], 0)
        self.assertEqual(observed["ordinal"], request["ordinal"])
        self.assertEqual(observed["returned"]["bytes"], "0000f01e")
        model = bytearray(files["response_frame"])
        model[-1] ^= 1
        arguments["response_frame"].write_bytes(model)
        with self.assertRaisesRegex(ValueError, "signature does not match"):
            qualify.qualify(observer_signature=self.witness, **arguments)

    def test_authorized_capture_uses_the_verified_inputs(self):
        metadata = self.work / "launch.json"
        metadata.write_text(json.dumps({"EnclaveID": self.identities["launch_id"]}))
        output = self.work / "release"
        journal = self.work / "journal.json"
        observed = []
        nomination = {"address": 19, "ordinal": 15, "leg": "upstream_relay", "method": "recv", "demand": 4}
        register_stop = observed.append
        run_path = qualify.runpy.run_path

        def capture(client, policy, operator, port, address, launch, out, record, timeout, *,
                    register_stop, prompt_input_fd, stop_after_response=None, stop_on_complete_response=False):
            self.assertNotEqual(client, self.identities["client"])
            self.assertEqual(client.read_bytes(), self.identities["client"].read_bytes())
            self.assertEqual(policy.read_bytes(), self.identities["policy"].read_bytes())
            self.assertEqual(operator.name, "operator.pub")
            self.assertEqual(launch.read_bytes(), metadata.read_bytes())
            observed.append((port, address, out, record, timeout, register_stop, prompt_input_fd,
                             stop_after_response, stop_on_complete_response))

        def stage(path):
            source = run_path(path)
            if path == str(qualify.CAPTURE):
                source["collect"] = capture
            return source

        with tempfile.TemporaryFile() as protected_prompt, patch.object(qualify.runpy, "run_path", side_effect=stage):
            qualify.capture_authorized(installation_signature=self.installation, launch=metadata,
                                       output=output, journal=journal, timeout=3,
                                       register_stop=register_stop, prompt_input_fd=protected_prompt.fileno(),
                                       **self.identities)
            qualify.capture_authorized(installation_signature=self.installation, launch=metadata,
                                       output=output, journal=journal, timeout=3, stop_after_response=nomination,
                                       **self.identities)
            qualify.capture_authorized(installation_signature=self.installation, launch=metadata,
                                       output=output, journal=journal, timeout=3, stop_on_complete_response=True,
                                       **self.identities)
            with self.assertRaisesRegex(ValueError, "exact addressed relay response receive"):
                qualify.capture_authorized(installation_signature=self.installation, launch=metadata,
                                           output=output, journal=journal, timeout=3,
                                           stop_after_response={**nomination, "address": 20}, **self.identities)
            with self.assertRaisesRegex(ValueError, "one protected capture stop controller"):
                qualify.capture_authorized(installation_signature=self.installation, launch=metadata,
                                           output=output, journal=journal, timeout=3, register_stop=register_stop,
                                           stop_after_response=nomination, **self.identities)
            with self.assertRaisesRegex(ValueError, "one protected capture stop controller"):
                qualify.capture_authorized(installation_signature=self.installation, launch=metadata,
                                           output=output, journal=journal, timeout=3, stop_after_response=nomination,
                                           stop_on_complete_response=True, **self.identities)
            self.assertEqual(observed, [
                (8000, 19, output, journal, 3, register_stop, protected_prompt.fileno(), None, False),
                (8000, 19, output, journal, 3, None, None, nomination, False),
                (8000, 19, output, journal, 3, None, None, None, True),
            ])

    def test_one_key_cannot_play_both_roles(self):
        same = dict(self.identities, observer_key=self.identities["operator_key"],
                    expected_observer_spki=self.identities["expected_operator_spki"])
        with self.assertRaisesRegex(ValueError, "same signing components"):
            qualify.installation(**same)


if __name__ == "__main__":
    unittest.main()
