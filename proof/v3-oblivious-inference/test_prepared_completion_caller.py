import os
from pathlib import Path
import socket
import tempfile
import unittest
from unittest.mock import patch

from prepared_completion_caller import MAX_EVIDENCE, PROFILE, PreparedCaller, prepared


class PreparedResult(unittest.TestCase):
    def test_evidence_validation_and_fixed_width(self):
        evidence = bytes(range(100))
        for flag, size, pad, extra in ((1,100,0,b""),(1,0,0,b""),(1,100,1,b""),
                                       (0,100,0,b""),(1,100,0,b"!")):
            with self.subTest(flag=flag,size=size,pad=pad,extra=extra):
                with tempfile.TemporaryDirectory() as tmp:
                    first, second = socket.socketpair(type=socket.SOCK_SEQPACKET)
                    with first, second:
                        target = Path(tmp)/"evidence"
                        reply = bytes([flag])+size.to_bytes(2,"big")+evidence
                        second.sendall(reply + bytes([pad])*(MAX_EVIDENCE-100)+extra)
                        second.shutdown(socket.SHUT_WR)
                        if (flag,size,pad,extra)==(1,100,0,b""):
                            PreparedCaller(first).finish(target)
                            self.assertEqual(target.read_bytes(),evidence)
                        else:
                            with self.assertRaises(ValueError):
                                PreparedCaller(first).finish(target)
                            self.assertFalse(target.exists())

    def test_archive_rejects_attached_launcher_and_nonzero_cli_work(self):
        import json
        from private_ingress_hardware import IMAGE
        from private_prepared_completion_pair import PREPARE_SHA256, verify
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            meta = dict(caller_launch_profile=PROFILE,caller_prepare_image=IMAGE,
                        caller_prepare_wrapper_sha256=PREPARE_SHA256)
            for arm in ("admitted","refused"):
                (root/arm).mkdir()
                (root/arm/"host.json").write_text(json.dumps(meta))
            report = {"arms":{"admitted":{"host_lifetime_summary":{
                "exchange_host_by_role":{"caller_cli":[0,1]}}}}}
            with patch("private_prepared_completion_pair.fixed_pair",return_value=report):
                with self.assertRaisesRegex(ValueError,"overlaps"):
                    verify(root,None,None,None)
                (root/"refused"/"host.json").write_text(json.dumps(dict(meta,caller_launch_profile="attached")))
                with self.assertRaisesRegex(ValueError,"enrollment"):
                    verify(root,None,None,None)

    def test_prepare_precedes_fixture_read_and_provisioning(self):
        from contextlib import contextmanager
        from hashlib import sha256
        from private_ingress_hardware import CLIENT, collect_profile
        events = []
        @contextmanager
        def prepare(image,client,args,report):
            events.append("prepared")
            yield None
            events.append("released")
        def provision(*args):
            events.append("provision")
        original = Path.read_bytes
        def read(path):
            if path.name == "private.record":
                events.append("fixture")
            return original(path)
        identity = dict(components={"/usr/bin/v3-recipient-origin":{"sha256":"origin"},
                                    "/opt/v3/nitro-framed-client":{"sha256":CLIENT}},
                        pcrs={"PCR0":"0","PCR1":"1","PCR2":"2"})
        with tempfile.TemporaryDirectory() as directory, patch.object(Path,"read_bytes",read), \
                patch("private_ingress_hardware.run_exchange",provision), \
                patch("prepared_completion_caller.prepared",prepare):
            client = Path(directory)/"caller"
            client.write_bytes(b"caller")
            collect_profile(None,None,client,[], "admitted",Path(directory),identity,
                            sha256(b"caller").hexdigest(),"origin",[],export=True,prepared_caller=True)
        self.assertEqual(events,["prepared","fixture","provision","released"])

    def test_deferred_input_requires_proxy_and_reads_once_before_submit(self):
        from contextlib import contextmanager
        from hashlib import sha256
        from private_ingress_hardware import CLIENT, collect_profile
        class Submitted(Exception):
            pass
        events=[]
        class Caller:
            def submit(self,data):
                events.append(("submit",len(data)))
                raise Submitted()
        @contextmanager
        def prepare(*args):
            events.append("ready")
            yield Caller()
        def provision(*args):
            report,exchange=args[-3],args[-1]
            self.assertEqual(report["input_boundary"],"service-proxy-birth-v1")
            events.append("provision")
            with self.assertRaisesRegex(ValueError,"not signaled"):
                exchange(None,None,report)
            self.assertNotIn("fixture",events)
            report["input_proxy_tid"]=102
            events.append("proxy")
            exchange(None,None,report)
        original=Path.read_bytes
        def read(path):
            if path.name=="private.record":
                events.append("fixture")
            return original(path)
        identity=dict(components={"/usr/bin/v3-recipient-origin":{"sha256":"origin"},
                                  "/opt/v3/nitro-framed-client":{"sha256":CLIENT}},
                      pcrs={"PCR0":"0","PCR1":"1","PCR2":"2"})
        for arm in ("admitted","refused"):
            events.clear()
            with tempfile.TemporaryDirectory() as directory, patch.object(Path,"read_bytes",read), \
                    patch("private_ingress_hardware.run_exchange",provision), \
                    patch("prepared_completion_caller.prepared",prepare):
                client=Path(directory)/"caller"
                client.write_bytes(b"caller")
                with self.assertRaises(Submitted):
                    collect_profile(None,None,client,[],arm,Path(directory),identity,
                                    sha256(b"caller").hexdigest(),"origin",[],export=True,
                                    prepared_caller=True,input_at_proxy=True)
            self.assertEqual(events,["ready","provision","proxy","fixture",("submit",65)])

    def test_truncation_and_submit_width(self):
        first, second = socket.socketpair(type=socket.SOCK_SEQPACKET)
        with first, second:
            caller = PreparedCaller(first)
            with self.assertRaises(ValueError):
                caller.submit(bytes(64))
            caller.submit(bytes(range(65)))
            self.assertEqual(second.recv(200),b"S")
            self.assertEqual(second.recv(200),bytes(range(65)))
            self.assertEqual(second.recv(1),b"")
            second.shutdown(socket.SHUT_WR)
            with self.assertRaisesRegex(ValueError,"truncated"):
                caller.finish(None)


@unittest.skipUnless(os.getenv("V3_TEST_PREPARED_CALLER_DOCKER")=="1","requires the local enrolled Docker image")
class DockerCaller(unittest.TestCase):
    def test_detached_cli_exits_before_fixture_and_caller_success(self):
        import subprocess
        from private_ingress_hardware import IMAGE
        commands = []
        popen = subprocess.Popen
        def track(args, *rest, **kwargs):
            commands.append(args[:2])
            return popen(args, *rest, **kwargs)
        with tempfile.TemporaryDirectory() as tmp, patch("subprocess.Popen",side_effect=track):
            client = Path(tmp)/"client"
            client.write_text("#!/usr/bin/python3\nimport os,sys\n"
                              "record=sys.stdin.buffer.read()\n"
                              "if record!=bytes(range(65)) or os.getuid()==0: sys.exit(1)\n"
                              "sys.stdout.buffer.write(b'q'*100)\n")
            client.chmod(0o755)
            for ok in (True,False):
                report = {}
                target = Path(tmp)/"evidence"
                commands.clear()
                with prepared(IMAGE,client,[],report) as caller:
                    self.assertEqual(commands,[["docker","run"]])
                    self.assertEqual(report["caller_launch_profile"],PROFILE)
                    with self.assertRaises(ProcessLookupError):
                        os.kill(report["caller_prepare_cli_pid"],0)
                    caller.submit(bytes(range(65)) if ok else bytes(65))
                    if ok:
                        caller.finish(target)
                        self.assertEqual(target.read_bytes(),b"q"*100)
                        target.unlink()
                    else:
                        with self.assertRaises(ValueError):
                            caller.finish(target)
                        self.assertFalse(target.exists())
                    self.assertEqual(commands,[["docker","run"]])
                self.assertEqual(commands,[["docker","run"],["docker","rm"]])


if __name__=="__main__":
    unittest.main()
