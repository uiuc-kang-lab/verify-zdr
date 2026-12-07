"""Check the public completion binding and independent PCRs for the two guest roles."""
import copy
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from check_recipient_pair import check,check_pair,distinct_runs,epoch

FIXTURE=Path(__file__).resolve().with_name("recipient-pair-fixture")


def check_rejections(verifier,host,enrollment,document,transcript=()):
    r=json.loads(host.read_bytes())
    quote=document.read_bytes()
    pcr=[enrollment["pcrs"][f"PCR{i}"] for i in range(3)]
    args=[str(verifier),*pcr,r["public_challenge"],str(r["selector"]),str(r["completion_observed_at"])]
    ok=subprocess.run([*args,*transcript],input=quote,capture_output=True,check=True)
    if epoch(json.loads(ok.stdout)["signed_module_id"])!=epoch(r["recipient"]["EnclaveID"]):
        raise ValueError("baseline signed recipient mismatch")
    wrong=[]
    for i in (1,2,3,4):
        modified=copy.copy(args)
        digits=bytearray.fromhex(modified[i])
        digits[0]^=1
        modified[i]=digits.hex()
        wrong.append((modified,quote))
    wrong.extend([(args[:5]+[str(1-r["selector"]),args[-1]],quote),
                  (args[:-1]+[str(r["completion_observed_at"]+86400)],quote),
                  (args,quote[:-1]),(args,quote[:-1]+bytes([quote[-1]^1]))])
    for cmd,data in wrong:
        if subprocess.run([*cmd,*transcript],input=data,capture_output=True).returncode==0:
            raise AssertionError("accepted altered completion proof")
    return len(wrong)


class RecipientPairTest(unittest.TestCase):
    def test_stack_wire_requires_its_own_enrollment(self):
        from recipient_pair_host import receipt_version
        historical=json.loads(FIXTURE.with_name("recipient-pair-v2-fixture").joinpath("guest-image.json").read_bytes())
        candidate=json.loads(FIXTURE.with_name("recipient-pair-stack-wire").joinpath("guest-image.json").read_bytes())
        self.assertEqual(receipt_version(candidate,stack_response_wire=True),2)
        for image,selected in ((historical,True),(candidate,False)):
            with self.assertRaisesRegex(ValueError,"project-enrolled"):
                receipt_version(image,stack_response_wire=selected)
        changed=copy.deepcopy(candidate)
        changed["components"]["/opt/v3/nitro-framed-client"]=historical["components"]["/opt/v3/nitro-framed-client"]
        with self.assertRaisesRegex(ValueError,"project-enrolled"):
            receipt_version(changed,stack_response_wire=True)

    def test_host_cannot_choose_new_recipient_measurements(self):
        from recipient_pair_host import enrolled_guest
        identity=json.loads((FIXTURE/"guest-image.json").read_bytes())
        self.assertEqual(enrolled_guest(identity),identity)
        changed=copy.deepcopy(identity)
        changed["pcrs"]["PCR0"]="00"*48
        with self.assertRaisesRegex(ValueError,"project-enrolled"):
            enrolled_guest(changed)

    def test_lifecycle_challenge_is_opt_in_and_exact(self):
        from recipient_pair_host import collect
        enrollment=json.loads((FIXTURE/"guest-image.json").read_bytes())
        key="V3_HOST_LIFECYCLE_CHALLENGE"
        for challenge in (None,"a5"*32,"A5"*32,"aa"*31,"aa "*32,""):
            with self.subTest(challenge=challenge), tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ):
                out=Path(tmp)/"capture"
                if challenge is None:
                    os.environ.pop(key,None)
                else:
                    os.environ[key]=challenge
                with patch("recipient_pair_host.socket.socket"), patch("recipient_pair_host.pair",
                        side_effect=RuntimeError("stop before launch")), patch("os.urandom",return_value=bytes(32)):
                    if challenge in (None,"a5"*32):
                        with self.assertRaisesRegex(RuntimeError,"stop before launch"):
                            collect(None,None,enrollment,set(),512,0,out)
                        host=json.loads((out/"host.json").read_bytes())
                        self.assertEqual(host["public_challenge"],challenge or "00"*32)
                        if challenge is None:
                            self.assertNotIn("host_lifecycle_root_tid",host)
                        else:
                            self.assertEqual(host["host_lifecycle_root_tid"],os.getpid())
                    else:
                        with self.assertRaisesRegex(ValueError,"invalid public lifecycle challenge"):
                            collect(None,None,enrollment,set(),512,0,out)
                        self.assertFalse(out.exists())

    def test_caller_nonce_enters_capture_and_conflicts_fail_before_launch(self):
        from recipient_pair_host import collect
        enrollment=json.loads((FIXTURE/"guest-image.json").read_bytes())
        nonce=bytes(range(32))
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ), patch("recipient_pair_host.socket.socket"), patch("recipient_pair_host.pair",side_effect=RuntimeError("stop before launch")):
            key="V3_HOST_LIFECYCLE_CHALLENGE"
            os.environ.pop(key,None)
            out=Path(tmp)/"capture"
            with self.assertRaisesRegex(RuntimeError,"stop before launch"):
                collect(None,None,enrollment,set(),512,1,out,caller_challenge=nonce)
            report=json.loads((out/"host.json").read_bytes())
            self.assertEqual(report["public_challenge"],nonce.hex())
            self.assertNotIn("host_lifecycle_root_tid",report)
            os.environ[key]="ff"*32
            with self.assertRaisesRegex(ValueError,"challenges differ"):
                collect(None,None,enrollment,set(),512,1,out,caller_challenge=nonce)

    @unittest.skipUnless(os.environ.get("V3_RECIPIENT_VERIFIER"),"build verify-recipient-completion to validate NSM signatures")
    def test_signed_completion_mutations(self):
        identity=json.loads((FIXTURE/"guest-image.json").read_bytes())
        for name in ("admitted","refused"):
            arm=FIXTURE/name
            with self.subTest(name=name):
                self.assertEqual(check_rejections(Path(os.environ["V3_RECIPIENT_VERIFIER"]),arm/"host.json",
                                                  identity,arm/"completion.cose"),8)

    @unittest.skipUnless(os.environ.get("V3_RECIPIENT_VERIFIER") and os.environ.get("V3_OFFER_VERIFIER"),
                         "set both verifiers for full two-enclave replay")
    def test_joined_service_and_recipient(self):
        arms=check_pair(FIXTURE,FIXTURE/"guest-image.json",Path(os.environ["V3_RECIPIENT_VERIFIER"]),
                        Path(os.environ["V3_OFFER_VERIFIER"]))
        for sel,name in enumerate(("admitted","refused")):
            with self.subTest(name=name):
                self.assertEqual(arms[name],json.loads((FIXTURE/name/"replay.json").read_bytes()))
                self.assertEqual(arms[name]["selector"],sel)
        for field in ("public_challenge","service_challenge","recipient_epoch","service_epoch"):
            swapped=dict(arms["refused"])
            swapped[field]=arms["admitted"][field]
            with self.subTest(field=field), self.assertRaises(ValueError):
                distinct_runs(arms["admitted"],swapped)


class ServiceBoundRecipientTest(unittest.TestCase):
    fixture=FIXTURE.with_name("recipient-pair-v2-fixture")

    @unittest.skipUnless(os.environ.get("V3_BOUND_RECIPIENT_VERIFIER") and os.environ.get("V3_OFFER_VERIFIER"),
                         "set the service-bound recipient verifier and offer verifier")
    def test_signed_pair_and_service_transcript_substitutions(self):
        verifier=Path(os.environ["V3_BOUND_RECIPIENT_VERIFIER"])
        identity=self.fixture/"guest-image.json"
        enrollment=json.loads(identity.read_bytes())
        arms=check_pair(self.fixture,identity,verifier,Path(os.environ["V3_OFFER_VERIFIER"]))
        for name,other in (("admitted","refused"),("refused","admitted")):
            arm=self.fixture/name
            peer=self.fixture/other
            got=arms[name]
            self.assertEqual(got,json.loads((arm/"replay.json").read_bytes()))
            self.assertEqual(got["service_epoch_association"],"signed-service-challenge-and-offer")
            requested=(bytes.fromhex(got["public_challenge"]),got["selector"])
            inputs=(arm,identity,verifier,Path(os.environ["V3_OFFER_VERIFIER"]))
            self.assertEqual(check(*inputs,expected_request=requested),got)
            for wrong in ((bytes.fromhex(arms[other]["public_challenge"]),requested[1]),
                          (requested[0],1-requested[1])):
                with self.assertRaisesRegex(ValueError,"caller challenge or selector"):
                    check(*inputs,expected_request=wrong)
            challenge=got["service_challenge"]
            offer=arm/"service-offer.bin"
            quote=(arm/"completion.cose").read_bytes()
            self.assertEqual(check_rejections(verifier,arm/"host.json",enrollment,arm/"completion.cose",
                                             (challenge,offer)),8)
            pcrs=[enrollment["pcrs"][f"PCR{i}"] for i in range(3)]
            common=[verifier,*pcrs,got["public_challenge"],str(got["selector"]),str(got["completion_observed_at"])]
            # Both service offers have independent successful signature checks above.
            rejected=[(),(arms[other]["service_challenge"],offer),
                      (challenge,peer/"service-offer.bin"),(arms[other]["service_challenge"],peer/"service-offer.bin")]
            with tempfile.TemporaryDirectory() as tmp:
                truncated=Path(tmp)/"truncated-offer.bin"
                truncated.write_bytes(offer.read_bytes()[:-1])
                rejected.append((challenge,truncated))
                for args in rejected:
                    with self.subTest(name=name,args=args):
                        self.assertNotEqual(subprocess.run([*common,*args],input=quote,capture_output=True).returncode,0)


if __name__=="__main__":
    unittest.main()
