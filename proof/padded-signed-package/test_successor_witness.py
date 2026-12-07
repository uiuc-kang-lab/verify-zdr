"""Temporary-key controls for the two successor observer roles and private capture."""
import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import collect_successor_session as collector
import successor_witness as witness


class Witness(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.release_key, release_pub, release_pin = self.key("release")
        observer_key, observer_pub, observer_pin = self.key("observer")
        client, policy = self.root / "client", self.root / "policy"
        client.write_bytes(b"fixture client")
        policy.write_bytes(b"fixture policy")
        record = lambda path: {"bytes": path.stat().st_size, "sha256": witness.sha(path.read_bytes())}
        self.selected = {
            "release_signer_spki_der_sha256": release_pin, "signed_release_sha256": "f" * 64,
            "artifacts": {"client":record(client), "policy":record(policy),
                          "eif":{"bytes":1,"sha256":"1"*64}, "relay":{"bytes":2,"sha256":"2"*64}}}
        self.args = SimpleNamespace(action="capture", service_arch="arm64", observer_key=observer_pub, expected_observer_spki=observer_pin,
            observer_signing_key=observer_key, verification_key=release_pub, expected_signer_spki=release_pin,
            expected_receipt_sha256="f"*64, eif=self.root/"eif", client=client, relay=self.root/"relay",
            policy=policy, receipt=self.root/"release", signature=self.root/"release.sig", session=self.root/"session",
            verifier=self.root/"verifier", expected_verifier_sha256="d"*64, relay_endpoint="test.example:6000",
            witness=self.root/"envelope", timeout=2)
        self.replace(witness.successor_release, "verify", return_value=self.selected)
        self.replace(collector, "collect", side_effect=self.collect)
        self.replace(witness.padded, "check_offer", side_effect=lambda pol, nonce, t, *args: {"at":t, "nonce":nonce.hex()})

    def replace(self, module, name, **kwargs):
        hook = patch.object(module,name,**kwargs)
        self.addCleanup(hook.stop)
        return hook.start()

    def key(self, name):
        private, public = self.root/(name+".key"), self.root/(name+".pub")
        subprocess.run(["openssl","genpkey","-algorithm","EC","-pkeyopt","ec_paramgen_curve:prime256v1",
                        "-out",private],check=True,capture_output=True)
        subprocess.run(["openssl","pkey","-in",private,"-pubout","-out",public],check=True,capture_output=True)
        return private, public, witness.sha(witness.witnessed.public_der(public))

    def collect(self, client, policy, endpoint, output, timeout, service_arch):
        self.assertEqual(service_arch, self.args.service_arch)
        self.assertNotEqual(output, self.args.session)
        self.assertEqual(client.read_bytes(),b"fixture client")
        output.mkdir()
        put = lambda name,val: (output/name).write_bytes(witness.gate.canonical(val))
        (output/"policy.json").write_bytes(policy.read_bytes())
        parts = [b"c"*32, b"o"*177, b"a"*48, b"b"*48, b"q"*16421, b"r"*61470]
        parts.append(bytes.fromhex(witness.sha(parts[-1])))
        wire = b""
        tcp = collector.tcp_returns
        log = tcp.Log()
        for i,payload in enumerate(parts):
            header=len(payload).to_bytes(4,"big")
            src,dst=(tcp.CLIENT,tcp.RELAY) if i%2==0 else (tcp.RELAY,tcp.CLIENT)
            for leg,verb,part in ((src,"recv",header),(src,"recv",payload),(dst,"send",header+payload)):
                n=len(log.rows)
                log.returned(leg,verb,len(part),part,n,n+1)
            wire += header+payload
        n=len(log.rows)
        log.returned(tcp.CLIENT,"recv",1,b"",n,n+1)
        (output/"public-frames.bin").write_bytes(wire)
        put("socket-returns.json",log.archive())
        put("summary.json",{"purpose":"trusted-host TCP collection","client_sha256":witness.sha(client.read_bytes()),
            "policy_sha256":witness.sha(policy.read_bytes()),"observed_payload_bytes":dict(zip(witness.padded.NAMES,map(len,parts))),
            "offer_observed_at":1,"first_flight_observed_at":2,"completed":True,"stage":"complete","client_exit":0,
            "reference_answer_matches":True,"receipt_matches_observed_response":True})
        put("time-window.json",{"start":"1970-01-01T00:00:00+00:00","end":"1970-01-01T00:00:03+00:00"})
        sha_file = lambda name: witness.sha((output/name).read_bytes())
        put("collection.json",{"format":collector.FORMAT,"relay_endpoint":endpoint,"public_case":dict(witness.observer.PUBLIC_CASE),
            "client_sha256":witness.sha(client.read_bytes()),"policy_sha256":sha_file("policy.json"),
            "public_frames_sha256":sha_file("public-frames.bin"),"summary_sha256":sha_file("summary.json"),
            "time_window_sha256":sha_file("time-window.json"),"socket_returns_sha256":sha_file("socket-returns.json"),
            "helper_sources_sha256":collector.helper_sources_sha256(),"collector_sha256":witness.gate.digest(Path(collector.__file__))})

    def acquired(self):
        r=json.loads(witness.qualify(self.args))
        self.args.action="verify-capture"
        self.args.expected_witness_sha256=r["witness_sha256"]

    def test_fresh_endpoint_signature_and_all_clock_seconds(self):
        self.acquired()
        r=json.loads(witness.qualify(self.args))
        self.assertEqual(r["statement"]["purpose"],witness.LIVE)
        self.assertEqual(r["statement"]["session_review"]["checked_clock_seconds"],2)
        self.assertEqual(r["statement"]["session_review"]["total_calls"],22)
        self.assertEqual([c.args[2] for c in witness.padded.check_offer.call_args_list],[1,2,1,2])
        self.args.relay_endpoint="other.example:6000"
        with self.assertRaisesRegex(ValueError,"endpoint"):witness.qualify(self.args)

    def test_x86_archive_requires_exact_parent_capture_and_release(self):
        import x86_inputs
        directory = self.root / "parent-archive"
        witness.snapshot(x86_inputs.X86 / "session", directory, x86_archive=True)
        report = x86_inputs.evidence("session-evidence.json")
        image = x86_inputs.evidence("image-evidence.json")
        policy = (directory / "policy.json").read_bytes()
        assets = {"eif": {"bytes": image["image_bytes"], "sha256": image["image_sha256"]},
                  "client": x86_inputs.common.reference(x86_inputs.common.CLIENT)["client"],
                  "policy": {"bytes": len(policy), "sha256": witness.sha(policy)}}
        pin = report["approval"]["verifier_sha256"]
        self.replace(witness.padded, "check_offer", return_value=report["approval"])
        def review():
            return witness.x86_archive_review(directory, {"artifacts": assets}, self.args.verifier, pin)
        self.assertEqual(review()["signed_module_id"], report["module_id"])
        with patch.dict(assets, eif={"sha256": "0" * 64}):
            with self.assertRaisesRegex(ValueError, "selected release"):
                review()
        (directory / "launch.json").write_bytes(b"{}")
        with self.assertRaisesRegex(ValueError, "witnessed x86 archive"):
            review()

    def test_x86_service_profile_reaches_release_verifier_and_collector(self):
        self.args.service_arch = "x86_64"
        self.acquired()
        witness.qualify(self.args)
        self.assertEqual(witness.successor_release.verify.call_args.args[-1], "x86_64")
        self.assertEqual(collector.collect.call_args.args[-1], "x86_64")

    def test_separate_key_and_pins(self):
        self.args.observer_key=self.args.verification_key
        with self.assertRaisesRegex(ValueError,"SPKI"):witness.qualify(self.args)
        self.args.expected_observer_spki=self.args.expected_signer_spki
        with self.assertRaisesRegex(ValueError,"same signing components"):witness.qualify(self.args)

    def test_no_endorsement_after_bad_offer_or_existing_archive(self):
        witness.padded.check_offer.side_effect=ValueError("rejected offer")
        with self.assertRaisesRegex(ValueError,"rejected offer"):witness.qualify(self.args)
        self.assertFalse(self.args.session.exists())
        self.assertFalse(self.args.witness.exists())
        self.args.session.mkdir()
        with self.assertRaisesRegex(ValueError,"new session directory"):witness.qualify(self.args)

    def test_review_cannot_be_passed_off_as_a_collector_witness(self):
        self.acquired()
        env=json.loads(self.args.witness.read_bytes())
        env["statement"]["purpose"]=witness.PURPOSE
        self.args.witness.write_bytes(witness.gate.canonical(env))
        self.args.expected_witness_sha256=witness.sha(self.args.witness.read_bytes())
        with self.assertRaisesRegex(ValueError,"differs from the replayed"):witness.qualify(self.args)

    def test_rejected_signature_and_changed_cuts(self):
        self.acquired()
        env=json.loads(self.args.witness.read_bytes())
        env["signature_hex"]="00"*16
        self.args.witness.write_bytes(witness.gate.canonical(env))
        self.args.expected_witness_sha256=witness.sha(self.args.witness.read_bytes())
        with self.assertRaises((ValueError,subprocess.CalledProcessError)):witness.qualify(self.args)
        path=self.args.session/"socket-returns.json"
        path.write_bytes(path.read_bytes()+b" ")
        with self.assertRaisesRegex(ValueError,"trace"):witness.qualify(self.args)


if __name__=="__main__":
    unittest.main()
