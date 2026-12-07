"""Exercise the two public receipt landmarks using a host-only Linux process tree."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import unittest

from host_task_lifecycle import capture
from private_completion_counts import exchange
from private_ingress_hardware import receipt_cut


def control(path,serial=False,byte_cuts=False,late=False,native_markers=False):
    from public_marker import load, PIN, PROFILE as NATIVE_PROFILE
    native=load() if native_markers else None
    host=dict(public_challenge=os.environ["V3_HOST_LIFECYCLE_CHALLENGE"],
              host_lifecycle_root_tid=os.getpid(),caller_launch_profile="prepared-detached-v1",
              input_boundary="service-proxy-birth-v1",receipt_sweeps="outer-request-response-v1")
    if native is not None:
        host.update(public_marker_profile=NATIVE_PROFILE,public_marker_sha256=PIN)
    if byte_cuts:
        host["receipt_sweeps"]="outer-request-response-bytes-v2"
    if serial:
        from serial_service_proxy import PROFILE
        host["service_relay_profile"]=PROFILE
    with subprocess.Popen(["true"]) as cli:
        host["caller_prepare_cli_pid"]=cli.pid
    with subprocess.Popen(["cat"],stdin=subprocess.PIPE) as service, subprocess.Popen(["cat"],stdin=subprocess.PIPE) as recipient:
        host.update(service=dict(ProcessID=service.pid),recipient=dict(ProcessID=recipient.pid))
        finish=threading.Event()
        ready=threading.Event()
        def serve():
            copies=[threading.Thread(target=finish.wait) for _ in range(0 if serial else 2)]
            for worker in copies:
                worker.start()
            ready.set()
            for worker in copies:
                worker.join()
        proxy=threading.Thread(target=serve)
        proxy.start()
        ready.wait()
        host["input_proxy_tid"]=proxy.native_id
        if late:
            from late_input_control import PROFILE, MARKER
            host["input_boundary"]=PROFILE
            receipt_cut(host,MARKER,native)
        receipt_cut(host,"before_request_tid",native)
        if byte_cuts:
            receipt_cut(host,"before_last_request_byte_tid",native)
            receipt_cut(host,"response_first_byte_tid",native)
        sum(range(10000))
        receipt_cut(host,"response_received_tid",native)
        finish.set()
        proxy.join()
        with subprocess.Popen(["true"]) as teardown:
            host["recipient_teardown_cli_pid"]=teardown.pid
        service.stdin.close()
        recipient.stdin.close()
    path.write_text(json.dumps(host))


@unittest.skipUnless(os.getenv("V3_TEST_RECEIPT_PMU")=="1","requires pinned Linux user-instruction PMUs")
class HostReceiptSweeps(unittest.TestCase):
    def test_observed_lifetimes_and_swapped_cuts(self):
        for mode in ("control","serial","bytes","late","pthread"):
            with self.subTest(mode=mode):
                self.check_mode(mode)

    def test_native_marker_costs_and_lifetimes(self):
        from public_marker_counts import collect, compare
        prices=compare(collect())
        python=prices["late"]
        native=prices["pthread"]
        self.assertLess(max(native["child_lifetimes"]),min(python["child_lifetimes"]))
        self.assertLess(native["parent_first_to_fourth_birth"],python["parent_first_to_fourth_birth"])

    def check_mode(self,mode):
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/"host.json"
            record,status=capture([sys.executable,"-B",__file__,mode,str(path)],True,birth_sweeps=True)
            self.assertEqual(status,0)
            host=json.loads(path.read_bytes())
            report,_=exchange(record,host,host["public_challenge"])
            marked=report["host_at_signed_receipt_from_proxy"]
            self.assertGreater(marked["bounds"][0],0)
            self.assertGreater(marked["after_response"][0],marked["before_request"][1])
            self.assertEqual(marked["bounds"],[marked["before_request"][0],marked["after_response"][1]])
            if mode in ("bytes","late"):
                self.assertTrue(marked["bounds"][0]<marked["byte_bounds"][0]<=marked["byte_bounds"][1]<marked["bounds"][1])
            self.assertEqual(report["exchange_host_by_role"]["caller_cli"],[0,0])
            with self.assertRaisesRegex(ValueError,"identities differ"):
                exchange(record,dict(host,before_request_tid=host["response_received_tid"]),host["public_challenge"])


if __name__=="__main__":
    if len(sys.argv)==3 and sys.argv[1] in ("control","serial","bytes","late","pthread"):
        control(Path(sys.argv[2]),sys.argv[1]!="control",sys.argv[1] in ("bytes","late","pthread"),sys.argv[1] in ("late","pthread"),sys.argv[1]=="pthread")
    else:
        unittest.main()
