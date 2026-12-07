"""Exercise the production forwarding worker with local socket peers and Linux task events."""
import copy
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

from host_task_lifecycle import COUNTED, VERSION, compare_counted, member, replay, summarize
import recipient_pair_host as adapter

HERE=Path(__file__).resolve().parent


def proxy_fixture():
    origin,downstream=socket.socketpair()
    upstream,service=socket.socketpair()
    challenge=bytes(range(32))
    offer=bytes(177)
    def run_child(fn,keep,close):
        pid=os.fork()
        if pid==0:
            try:
                for sock in close:
                    sock.close()
                with keep:
                    fn(keep)
            except BaseException:
                os._exit(1)
            os._exit(0)
        return pid
    def origin_side(sock):
        sock.sendall((32).to_bytes(4,"big")+challenge)
        assert adapter.frame(sock,177,177)==offer
        sock.sendall(b"a")
        assert adapter.exact(sock,1)==b"b"
        sock.shutdown(socket.SHUT_WR)
    def service_side(sock):
        assert adapter.frame(sock,32,32)==challenge
        sock.sendall((177).to_bytes(4,"big")+offer)
        assert adapter.exact(sock,1)==b"a"
        sock.sendall(b"b")
        assert sock.recv(1)==b""
        sock.shutdown(socket.SHUT_WR)
    a=run_child(origin_side,origin,[upstream,downstream,service])
    b=run_child(service_side,service,[origin,upstream,downstream])
    origin.close()
    service.close()
    class LocalListener:
        def accept(self):
            return downstream,(9,5110)
    with tempfile.TemporaryDirectory() as temp, patch.object(adapter,"connect",return_value=upstream):
        adapter.proxy(LocalListener(),8,9,time.monotonic()+10,Path(temp),{})
    for pid in (a,b):
        assert os.waitpid(pid,0)==(pid,0)
    subprocess.run([sys.executable,"-c","pass"],check=True)


class HostTaskLifecycle(unittest.TestCase):
    def test_real_proxy_process_tree(self):
        with tempfile.TemporaryDirectory() as temp:
            record=Path(temp)/"trace.json"
            subprocess.run([sys.executable,"-B",str(HERE/"host_task_lifecycle.py"),"capture",
                            "--challenge","f5"*32,str(record),"--",sys.executable,"-B",__file__,"proxy"],timeout=20,check=True)
            events=json.loads(record.read_bytes())
            from hashlib import sha256
            self.assertEqual(events["challenge_sha256"],sha256(bytes.fromhex("f5"*32)).hexdigest())
            tree=replay(events)
            self.assertGreaterEqual(sum(x["kind"]=="clone" for x in tree.values()),2)
            self.assertGreaterEqual(sum(x["kind"]=="fork" for x in tree.values()),2)
            # The process running this test is alive outside the collection
            # root. It must not be marked a member or assumed background.
            self.assertIsNone(member(tree,os.getpid(),1))
            self.assertTrue(all(member(tree,t["tid"],i) for i,t in tree.items()))
            self.assertTrue(any(x[0]=="exec" and x[2]!=1 for x in events["events"]))
            self.assertEqual(summarize(events)["nonzero_exits"],0)
            for bad in ([["exit",tree[1]["tid"],1,0]],
                        [["root",tree[1]["tid"]+1,len(tree)+1,0,tree[1]["ticks"]]],
                        [["fork",tree[1]["tid"]+1,len(tree)+1,1,tree[1]["ticks"]]]):
                altered=copy.deepcopy(events)
                altered["events"].extend(bad)
                with self.assertRaises(ValueError):
                    replay(altered)

    def test_archived_terminal_subtotals(self):
        archive=HERE/"recipient-pair-v2-fixture"
        for arm,expected in (("counted-admitted",94_751_230_944),("counted-refused",94_747_553_278)):
            record=json.loads((archive/arm/"host-lifecycle.json").read_bytes())
            launch=json.loads((archive/arm/"host.json").read_bytes())
            terminal=summarize(record,launch)
            self.assertEqual(terminal["host_tree_user_instructions"],expected)
            self.assertEqual(terminal["counted_lifetimes"],28)
            self.assertEqual(terminal["nonzero_exits"],0)
        admitted=json.loads((archive/"counted-admitted"/"host-lifecycle.json").read_bytes())
        refused=json.loads((archive/"counted-refused"/"host.json").read_bytes())
        with self.assertRaises(ValueError):
            summarize(admitted,refused)

    def test_paired_host_domain_and_epochs(self):
        admitted=dict(boot_id="a",pid_namespace=1,challenge_sha256="a"*64,service_epoch="i-ab-enc01",
                      recipient_epoch="i-ab-enc02",host_tree_user_instructions=1200,root_user_instructions=900)
        refused=dict(admitted,challenge_sha256="b"*64,service_epoch="i-ab-enc03",recipient_epoch="i-ab-enc04",
                     host_tree_user_instructions=1000,root_user_instructions=750)
        result=compare_counted(admitted,refused)
        self.assertEqual(result["refused_minus_admitted_host_instructions"],-200)
        self.assertEqual(result["refused_minus_admitted_root_instructions"],-150)
        self.assertEqual(result["refused_minus_admitted_nonroot_instructions"],-50)
        for override in ({"boot_id":"b"},{"pid_namespace":2},{"challenge_sha256":admitted["challenge_sha256"]},
                         {"service_epoch":"i-ab-enc1"},{"recipient_epoch":refused["service_epoch"]},
                         {"service_epoch":"i-bc-enc03","recipient_epoch":"i-bc-enc04"}):
            with self.assertRaises(ValueError):
                compare_counted(admitted,dict(refused,**override))

    def test_counter_coverage_controls(self):
        rows=[["root",10,1,0,2],["counter_start",10,1],["exec",10,1],
              ["counter_stop",10,1,17,23,23],["ending",10,1,0],["exit",10,1,0]]
        record=dict(format=COUNTED,boot_id="00000000-0000-0000-0000-000000000001",pid_namespace=1,
                    challenge_sha256="aa"*32,events=rows)
        self.assertEqual(summarize(record)["host_tree_user_instructions"],17)
        mutations=[rows[:1]+rows[2:], rows[:3]+rows[4:], rows[:3]+[rows[1]]+rows[3:],
                   rows[:4]+[rows[2]]+rows[4:], rows[:3]+[["counter_stop",10,1,17,23,22]]+rows[4:],
                   rows[:3]+[["counter_stop",10,1,17,0,0]]+rows[4:],
                   rows[:3]+[["counter_stop",10,1,2**64,23,23]]+rows[4:]]
        for mutated in mutations:
            with self.assertRaises(ValueError):
                replay(dict(record,events=mutated))

    @unittest.skipUnless(os.environ.get("V3_HOST_INSTRUCTION_PMU")=="1", "needs a Linux x86 hardware instruction PMU")
    def test_real_pinned_task_counters(self):
        with tempfile.TemporaryDirectory() as temp:
            path=Path(temp)/"counts.json"
            subprocess.run([sys.executable,"-B",str(HERE/"host_task_lifecycle.py"),"capture","--count-user",
                            str(path),"--",sys.executable,"-B",__file__,"proxy"],timeout=20,check=True)
            record=json.loads(path.read_bytes())
            tasks=replay(record)
            self.assertGreaterEqual(len(tasks),6)
            self.assertTrue(all(task["instructions"]>0 and task["enabled_ns"]==task["running_ns"] for task in tasks.values()))
            self.assertEqual(summarize(record)["host_tree_user_instructions"],sum(t["instructions"] for t in tasks.values()))

    def test_reuse_and_unresolved_membership(self):
        events=[["root",10,1,0,2],["exec",10,1],["clone",20,2,1,5],["ending",20,2,0],["exit",20,2,0],
                ["fork",20,3,1,5],["ending",10,1,0],["exit",10,1,0],["ending",20,3,0],["exit",20,3,0]]
        record=dict(format=VERSION,boot_id="00000000-0000-0000-0000-000000000001",pid_namespace=1,
                    challenge_sha256="aa"*32,events=events)
        self.assertEqual(summarize(record)["reused_tids"],1)
        for ix,changes in [(0,{2:2}),(1,{1:99}),(5,{1:10}),(5,{2:2}),(5,{3:2}),
                        (5,{4:1}),(8,{2:2}),(9,{3:1})]:
            bad=copy.deepcopy(record)
            for key,value in changes.items():
                bad["events"][ix][key]=value
            with self.assertRaises(ValueError):
                replay(bad)
        with self.assertRaises(ValueError):
            replay(dict(record,events=events[:-1]))
        with self.assertRaises(ValueError):
            summarize(record,{"public_challenge":"11"*32,"host_lifecycle_root_tid":10})


if __name__=="__main__":
    if sys.argv[1:]==["proxy"]:
        proxy_fixture()
    else:
        unittest.main()
