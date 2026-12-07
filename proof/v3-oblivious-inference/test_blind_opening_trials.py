import copy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from blind_opening_trials import distinct_actions, enroll, verify
from late_input_pair import ARCHIVE
from random_opening_fixture import SELECTION


class BlindEnrollment(unittest.TestCase):
    def test_report_fields_and_preconnected_service_identity(self):
        host=json.loads((ARCHIVE/"admitted/host.json").read_bytes())
        host.update(public_fixture_selection=SELECTION,service_connect_profile="before-proxy-birth-v1",
                    service_connection_before_proxy=dict(cid=host["service"]["EnclaveCID"],port=5000,
                                                         pid=host["host_lifecycle_root_tid"]))
        enroll(host)
        with self.assertRaisesRegex(ValueError,"named fixture"):
            enroll(host,named_fixture="refused")
        named=dict(host,public_synthetic_fixture="refused")
        del named["public_fixture_selection"]
        enroll(named,named_fixture="refused")
        for wrong in (dict(named,public_synthetic_fixture="admitted"),
                      dict(named,public_fixture_draw_preparation="loaded-before-provision-v1")):
            with self.assertRaisesRegex(ValueError,"named fixture"):
                enroll(wrong,named_fixture="refused")
        with self.assertRaisesRegex(ValueError,"before provisioning"):
            enroll(host,preloaded_selector=True)
        enroll(dict(host,public_fixture_draw_preparation="loaded-before-provision-v1"),preloaded_selector=True)
        from prepared_fixture_records import PIN, PROFILE
        prepared=dict(host,public_fixture_draw_preparation="loaded-before-provision-v1",
                      public_fixture_record_preparation=PROFILE, public_fixture_selector_sha256=PIN)
        enroll(prepared,prepared_records=True)
        for bad in (host,dict(prepared,public_fixture_selector_sha256="wrong")):
            with self.assertRaisesRegex(ValueError,"record selector enrollment"):
                enroll(bad,prepared_records=True)
        for key,value in (("cid",host["recipient"]["EnclaveCID"]),("port",5110),
                          ("pid",host["input_proxy_tid"])):
            bad=copy.deepcopy(host)
            bad["service_connection_before_proxy"][key]=value
            with self.assertRaisesRegex(ValueError,"different connected"):
                enroll(bad)
        for field in ("public_fixture_selection","service_connect_profile"):
            bad=copy.deepcopy(host)
            del bad[field]
            with self.assertRaisesRegex(ValueError,"different late draw"):
                enroll(bad)

    def test_repeated_draws_require_distinct_signed_lifetimes_and_actions(self):
        rows=[dict(public_fixture="admitted",signed_action=dict(origin_module=f"origin-{i}",
                   service_module=f"service-{i}",completion=dict(challenge=f"challenge-{i}",epoch=f"epoch-{i}")))
              for i in range(2)]
        distinct_actions(rows)
        for key in ("service_module","origin_module","epoch","challenge"):
            bad=copy.deepcopy(rows)
            a,b=(r["signed_action"] for r in bad)
            if key in ("epoch","challenge"):
                a,b=a["completion"],b["completion"]
            b[key]=a[key]
            with self.assertRaisesRegex(ValueError,"reused signed"):
                distinct_actions(bad)

    def test_neutral_numbered_manifest(self):
        with TemporaryDirectory() as d:
            root=Path(d)
            for entries in ([],[dict(id="01",path="admitted")],[dict(id="02",path="02")]):
                (root/"attempts.json").write_text(json.dumps(entries))
                with self.assertRaises(ValueError):
                    verify(root,None,None,None)
