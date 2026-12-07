"""Exercise raw capture integrity and completion of the reserved caller's two registered trials."""
from hashlib import sha256
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from blind_opening_trials import RESERVED_ARCHIVE, reserved_campaign, verify
from check_reserved_caller import CALLER
from private_completion_hardware import cooperative_pin


class ReservedCampaign(unittest.TestCase):
    def test_failed_trial_keeps_ordinal_identity_resources_and_raw_record(self):
        self.assertNotEqual(cooperative_pin(False),cooperative_pin(True))
        self.assertEqual(cooperative_pin(True),CALLER)
        rows=[dict(id="01",qualification="strict lifecycle or launcher failure"),
              dict(id="02",qualification="passed")]
        records=[dict(format="example",trace={"task":i},groups=[]) for i in range(2)]
        with TemporaryDirectory() as d:
            root=Path(d)
            (root/"campaign.json").write_bytes((RESERVED_ARCHIVE/"campaign.json").read_bytes())
            host=dict(caller_sha256=CALLER,remaining_enclaves=[])
            for key,value in (("cpu_pool","1,33"),("online","0,2-32,34-63"),("small_hugepages",0)):
                host["initial_"+key]=host["final_"+key]=value
            pins={}
            for row,record in zip(rows,records):
                folder=root/row["id"]
                folder.mkdir()
                (folder/"host.json").write_text(json.dumps(host))
                pins[row["id"]]=sha256((json.dumps(record,indent=2)+"\n").encode()).hexdigest()
            (root/"capture-integrity.json").write_text(json.dumps(pins))
            reserved_campaign(root,rows,records)
            with self.assertRaisesRegex(ValueError,"preregistered"):
                reserved_campaign(root,rows[1:],records[1:])
            with self.assertRaisesRegex(ValueError,"archived"):
                reserved_campaign(root,rows,records[::-1])
            for delta in (dict(final_cpu_pool="1"),dict(caller_sha256=cooperative_pin(False)),
                          dict(remaining_enclaves=["unrecovered"])):
                (root/"01/host.json").write_text(json.dumps(dict(host,**delta)))
                with self.assertRaisesRegex(ValueError,"caller or unrecovered"):
                    reserved_campaign(root,rows,records)

    def test_committed_capture_digests_and_preregistration(self):
        root=RESERVED_ARCHIVE
        saved=json.loads((root/"verified.json").read_bytes())
        records=[]
        for row in saved["trials"]:
            folder=root/row["id"]
            records.append(dict(format="linux-ptrace-thread-group-witness-v1",
                                trace=json.loads((folder/"host-lifecycle.json").read_bytes()),
                                groups=json.loads((folder/"task-groups.json").read_bytes())))
        reserved_campaign(root,saved["trials"],records)

    @unittest.skipUnless(all(os.getenv(k) for k in ("V3_PRIVATE_COMPLETION_OFFER_VERIFIER",
        "V3_PRIVATE_COMPLETION_SERVICE_VERIFIER","V3_PRIVATE_COMPLETION_VERIFIER")),
        "set the origin, service and completion verifiers for signed campaign replay")
    def test_signed_registered_trials(self):
        verifiers=[Path(os.environ[k]) for k in ("V3_PRIVATE_COMPLETION_OFFER_VERIFIER",
            "V3_PRIVATE_COMPLETION_SERVICE_VERIFIER","V3_PRIVATE_COMPLETION_VERIFIER")]
        checked=verify(RESERVED_ARCHIVE,*verifiers,reserved_caller=True,caller_ready=True,
                       prepared_records=True,preloaded_selector=True)
        self.assertEqual(checked["qualified"]+checked["failed"],2)
