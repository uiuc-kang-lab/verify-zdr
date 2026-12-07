"""Compare the writer projection with kernel traces and nonuniform short writes."""
import json
from pathlib import Path
import tarfile
import unittest

from genuine_writer_cost import check


class WriterCostTest(unittest.TestCase):
    def test_kernel_fixtures(self):
        for directory, ready in (("request-release-samples-fixture",True),("both-receipt-wait-refused-fixture",False)):
            with tarfile.open(Path(__file__).with_name(directory)/"genuine.tar.gz") as trace:
                summary = json.load(trace.extractfile("genuine/session/summary.json"))
                pid = summary["readiness"]["sender_pid"]
                rows = trace.extractfile(f"genuine/checkpoint.timer.{pid}").read().decode().splitlines()
            # The kernel projection can be tested with historical captures.
            # Reporting native costs in canonical replay requires the new pin.
            out = check(rows,ready,len(summary["answer"].encode()))
            self.assertEqual(out["stdout_duplicated"],ready)
            if ready:
                self.assertEqual((out["direct_instructions"],out["including_data_write_callees"]),(48,[110,141]))
            else:
                self.assertEqual(out["stderr_bytes"],29)
                with self.assertRaises(ValueError):
                    check(["fcntl(1, F_DUPFD_CLOEXEC, 3) = 6",*rows],False,0)

    def test_cursor_and_bound(self):
        begin="fcntl(1, F_DUPFD_CLOEXEC, 3) = 6"
        end=["close(6) = 0","exit_group(0) = ?"]
        writes=["write(0x6, 0x120, 0x5) = 0x2","write(0x6, 0x122, 0x3) = 0x3"]
        result=check([begin,*writes,*end],True,5)
        self.assertEqual(result["write_returns"],[2,3])
        self.assertEqual(result["including_data_write_callees"],[184,246])
        self.assertEqual(check([begin,*end],True,0)["including_data_write_callees"],[32,32])
        for changed in (writes[:1], writes[::-1], [writes[0],writes[1].replace("0x122","0x120")],
                        [writes[0],writes[1].replace("0x6","0x1")], [writes[0],writes[1].replace("0x3)","0x5)")],
                        [*writes,"write(0x6, 0x125, 0) = 0"], [writes[0],"write(0x6, 0x122, 0x3) = -1 EINTR"]):
            with self.assertRaises(ValueError):
                check([begin,*changed,*end],True,5)
