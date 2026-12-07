import copy
import json
from pathlib import Path
import runpy
import tarfile
import unittest
from unittest.mock import patch

import check_service_host_join as join
from relay_extent import BASE


class ServiceHostJoin(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        fixture = Path(__file__).with_name("framed-recipient-fixture")/"postfork-admitted/genuine.tar.gz"
        with tarfile.open(fixture) as archive:
            cls.report = json.load(archive.extractfile("genuine/result.json"))
            cls.launch = json.load(archive.extractfile("genuine/launch.json"))
        cls.pcrs = cls.report["running"][0]["Measurements"].copy()
        del cls.pcrs["HashAlgorithm"]
        cls.launch_key = staticmethod(runpy.run_path(str(BASE/"replay_session.py"))["modules"].launch_key)
        instance, enclave = cls.launch_key(cls.launch["EnclaveID"], False)
        cls.module = f"{instance}-enc{enclave:016x}"

    def verify(self, run, launch=None, module=None):
        return join.check_host_launch(run, self.launch if launch is None else launch,
                                      self.module if module is None else module, self.pcrs, self.launch_key)

    def test_host_timestamps_cannot_establish_or_prevent_identity_join(self):
        expected = self.verify(self.report)
        for stamp in ("1900-01-01", "2200-01-01", None):
            run = dict(self.report, started_utc=stamp, finished_utc=stamp)
            self.assertEqual(self.verify(run), expected)
        self.assertEqual(expected["signed_module_id"], self.module)

    def test_identical_pcrs_other_enclave_or_other_instance(self):
        for module in (self.module[:-1]+"0", "i-11111111111111111"+self.module[19:]):
            with self.subTest(module=module), self.assertRaises(ValueError):
                self.verify(self.report, module=module)

    def test_approved_inventory_and_allocation(self):
        for field, wrong in (("State","TERMINATING"),("Flags","DEBUG_MODE"),
                             ("EnclaveCID",42),("Measurements",dict(self.pcrs,PCR2="0"*96))):
            run = copy.deepcopy(self.report)
            run["running"][0][field] = wrong
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.verify(run)
        for field, wrong in (("requested_mib",4619),("remaining_enclaves",[self.launch]),
                             ("relay_exit",False),("passed",False)):
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.verify(dict(self.report, **{field:wrong}))

    def test_inconsistent_launch_and_incomplete_host_identity(self):
        with self.assertRaises(ValueError):
            self.verify(self.report, dict(self.launch, ProcessID=self.launch["ProcessID"]+1))
        for key in ("ProcessID", "EnclaveCID"):
            launch = self.launch.copy()
            del launch[key]
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.verify(dict(self.report, launch=launch), launch)

    def test_requires_explicit_standalone_observer(self):
        with patch.object(join, "check_client", return_value={}), self.assertRaisesRegex(ValueError,"upstream"):
            join.check(None, None, None, None, None)


if __name__ == "__main__":
    unittest.main()
