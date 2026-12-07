import json
from pathlib import Path
import socket
import subprocess
import sys
from tempfile import TemporaryDirectory
import threading
import unittest
from unittest.mock import MagicMock

from canonical_candidate_profile import ENCLAVE_NAME
from standalone_service import endpoint, service_source, validate_launch, wait_relay, write_result


class ServiceLifecycle(unittest.TestCase):
    def exercise(self, failure=None):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            pool = directory/"pool"
            pool.mkdir()
            pages = pool/"nr_hugepages"
            pages.write_text("2000")
            (pool/"free_hugepages").write_text("1000")
            pcrs = {f"PCR{i}":str(i)*96 for i in range(3)}
            record = dict(EnclaveID="test", EnclaveName=ENCLAVE_NAME, ProcessID=3,
                          EnclaveCID=19, NumberOfCPUs=2, CPUIDs=[2,3], MemoryMiB=4620)
            live = dict(record, Flags="NONE", State="RUNNING", Measurements=pcrs)
            if failure == "pcr":
                live["Measurements"] = dict(pcrs,PCR0="f"*96)
            inventory = [live] if failure == "occupied" else []
            stops = []

            def command(args, **kwargs):
                rc = 0
                if args[:3] == ["sudo","-n","tee"]:
                    self.assertEqual(Path(args[-1]),pages)
                    pages.write_text(kwargs["input"])
                    data = None
                elif args[3] == "describe-enclaves":
                    data = inventory
                elif args[3] == "run-enclave":
                    self.assertEqual(args[4:],["--cpu-count","2","--memory","4620","--eif-path",
                                               "/fixture/service.eif","--enclave-name",ENCLAVE_NAME])
                    inventory.append(live)
                    data = record
                    if failure == "launch":
                        rc, data = 1, None
                elif args[3] == "terminate-enclave":
                    self.assertEqual(args[4:],["--enclave-id","test"])
                    stops.append("test")
                    if failure == "cleanup":
                        rc = 1
                    else:
                        inventory.clear()
                    data = None
                else:
                    self.fail(str(args))
                return subprocess.CompletedProcess(args,rc,json.dumps(data),"")

            system = MagicMock()
            system.run.side_effect = command
            system.TimeoutExpired = subprocess.TimeoutExpired
            launch_relay = MagicMock()
            process = launch_relay.return_value.__enter__.return_value
            process.poll.return_value = None if failure == "timeout" else 0
            wait = MagicMock(return_value=1 if failure=="relay" else 0)
            if failure == "timeout":
                wait.side_effect = subprocess.TimeoutExpired("relay",1)
                process.wait.side_effect = [subprocess.TimeoutExpired("relay",5),-9]
            env = dict(pool=pool, subprocess=system, json=json,sys=sys,out=directory,
                       eif=Path("/fixture/service.eif"),relay=Path("/fixture/relay"),
                       addr="127.0.0.1:7777",host="127.0.0.1",port=7777,timeout=1,wait_relay=wait,
                       pcrs=pcrs,enclave_name=ENCLAVE_NAME,run_relay=launch_relay,
                       write_result=write_result,validate_launch=validate_launch)
            exec(compile(service_source(),"<test-service>","exec"),env)
            report = json.loads((directory/"result.json").read_bytes())
            self.assertIs(report["passed"],failure is None,report)
            self.assertEqual(int(pages.read_text()),2262 if failure=="cleanup" else 2000)
            self.assertEqual(stops,[] if failure=="occupied" else ["test"])
            self.assertEqual(launch_relay.call_count,int(failure not in ("occupied","launch","pcr")))
            if failure == "timeout":
                process.terminate.assert_called_once()
                process.kill.assert_called_once()
            if failure is None:
                self.assertEqual(set(report),{"requested_mib","vcpus","initial_small_hugepages","passed",
                                             "initial_enclaves","allocated_small_hugepages","launch","running",
                                             "relay_exit","remaining_enclaves","final_small_hugepages"})
                self.assertEqual(json.loads((directory/"launch.json").read_bytes()),record)

    def test_complete_and_cleanup_paths(self):
        for error in (None,"occupied","launch","pcr","timeout","relay","cleanup"):
            with self.subTest(error=error):
                self.exercise(error)

    def test_bind_endpoints(self):
        self.assertEqual(endpoint("fd12::1",65535),"[fd12::1]:65535")
        self.assertEqual(endpoint("192.168.1.2",1),"192.168.1.2:1")
        for host,port in (("localhost",5),("0.0.0.0",7),("::",8),("8.8.8.8",80),
                          ("127.0.0.1",0),("127.0.0.1",65536),("127.0.0.1",True)):
            with self.assertRaises(ValueError):
                endpoint(host,port)

    def test_ready_does_not_consume_connection(self):
        # Passing a loopback listener to a child makes the selected port unique.
        with socket.socket() as listener:
            listener.bind(("127.0.0.1",0))
            port = listener.getsockname()[1]
            listener.listen(1)
            program = ("import socket,sys; s=socket.socket(fileno=int(sys.argv[1]));"
                       "c,_=s.accept(); c.sendall(c.recv(1)); c.close()")
            with subprocess.Popen([sys.executable,"-c",program,str(listener.fileno())],
                                  pass_fds=[listener.fileno()]) as child:
                listener.close()
                try:
                    ready = threading.Event()
                    stderr = MagicMock()
                    stderr.write.side_effect = lambda msg: ready.set() if "Relay listening" in msg else None
                    result = []
                    def run():
                        result.append(wait_relay(child,"127.0.0.1",port,4))
                    from unittest.mock import patch
                    with patch("standalone_service.sys.stderr",stderr):
                        thread = threading.Thread(target=run)
                        thread.start()
                        try:
                            self.assertTrue(ready.wait(2))
                            with socket.create_connection(("127.0.0.1",port),timeout=1) as local:
                                local.sendall(b"X")
                                self.assertEqual(local.recv(1),b"X")
                        finally:
                            if not ready.is_set():
                                child.kill()
                            thread.join(5)
                    self.assertEqual(result,[0])
                finally:
                    if child.poll() is None:
                        child.kill()


if __name__ == "__main__":
    unittest.main()
