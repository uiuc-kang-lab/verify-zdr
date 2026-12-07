import os
from pathlib import Path
import socket
import subprocess
from tempfile import TemporaryDirectory
import unittest

# Count at least 100,000,000 user instructions in an inherited grandchild.
# The child remains live and blocked when the harness reads the intermediate PMU.
PROGRAM=r"""
#include <arpa/inet.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <unistd.h>
int main(int argc, char **argv) {
    uint8_t in[65], evidence[100]={0}, one=0;
    if(argc!=2 || read(0,in,sizeof in)!=sizeof in) return 1;
    int sock=socket(AF_INET,SOCK_STREAM,0);
    struct sockaddr_in a={.sin_family=AF_INET,.sin_port=htons(atoi(argv[1]))};
    if(inet_pton(AF_INET,"127.0.0.1",&a.sin_addr)!=1 || connect(sock,(void*)&a,sizeof a)) return 2;
    pid_t kid=fork();
    if(kid<0) return 3;
    if(kid==0) {
        unsigned n=50000000;
        __asm__ volatile("1: dec %0; jnz 1b": "+r"(n)::"cc");
        if(write(sock,"R",1)!=1 || read(sock,&one,1)!=1) _exit(4);
        _exit(0);
    }
    int status;
    if(waitpid(kid,&status,0)!=kid || status!=0) return 5;
    return write(1,evidence,sizeof evidence)==sizeof evidence?0:6;
}
"""


@unittest.skipUnless(os.getenv("V3_TEST_DETACHED_CALLER_PMU")=="1",
                     "requires the enrolled local Docker image and task PMU permission")
class DetachedHardware(unittest.TestCase):
    def test_live_descendant_and_terminal(self):
        from detached_caller_pmu import CallerCounter
        import prepared_completion_caller as wrapper
        from private_ingress_hardware import IMAGE
        with TemporaryDirectory() as tmp,socket.socket() as listener:
            d=Path(tmp)
            client=d/"fixture"
            subprocess.run(["cc","-O2","-x","c","-","-o",client],input=PROGRAM,text=True,check=True)
            listener.bind(("127.0.0.1",0))
            listener.listen()
            listener.settimeout(30)
            args=[str(listener.getsockname()[1])]
            report={}
            with wrapper.prepared(IMAGE,client,args,report) as caller:
                # A regular file with identical contents is still the wrong binding.
                copy=d/"other"
                copy.write_bytes(client.read_bytes())
                with self.assertRaisesRegex(ValueError,"enrolled bind mount"):
                    with CallerCounter(caller.control,copy,Path(wrapper.__file__),args):
                        self.fail("unrelated caller accepted")
                with CallerCounter(caller.control,client,Path(wrapper.__file__),args) as pmu:
                    pmu.sample("before_provision")
                    pmu.sample("before_submit")
                    caller.submit(bytes(65))
                    conn,_=listener.accept()
                    with conn:
                        conn.settimeout(30)
                        self.assertEqual(conn.recv(1),b"R")
                        pmu.sample("live_grandchild")
                        conn.sendall(b"C")
                    caller.finish(d/"result")
                    result=pmu.finish()
                self.assertEqual((d/"result").read_bytes(),bytes(100))
                begin=result["samples"]["before_submit"][0]
                live=result["samples"]["live_grandchild"][0]
                self.assertGreaterEqual(live-begin,100_000_000)
                self.assertGreater(result["terminal"][0],live)
                self.assertEqual(result["terminal"][1],result["terminal"][2])
                print(f"live forked child {live:,}, through wrapper exit {result['terminal'][0]:,}")

    def test_collector_samples_its_actual_ready_peer(self):
        self.collect_peer(False)

    def test_collector_withholds_input_until_public_handshake(self):
        self.collect_peer(True)

    def test_collector_draws_public_arm_at_the_opening(self):
        from hashlib import sha256
        from unittest.mock import patch
        from random_opening_fixture import ARMS,SELECTION
        for bit,arm in enumerate(ARMS):
            with self.subTest(arm=arm),patch("random_opening_fixture.randbits",return_value=bit) as coin:
                host=self.collect_peer(True,random_fixture=True)
                coin.assert_called_once_with(1)
                self.assertEqual(host["public_fixture_selection"],SELECTION)
                self.assertEqual(host["public_synthetic_fixture"],arm)
                path=Path(__file__).with_name("native-gate-fixture")/arm/"private.record"
                self.assertEqual(host["public_input_sha256"],sha256(path.read_bytes()).hexdigest())

    def collect_peer(self, late, random_fixture=False, native_outer=False):
        from hashlib import sha256
        from unittest.mock import patch
        import threading
        from private_ingress_hardware import CLIENT,collect_profile
        from private_completion_hardware import FIELDS
        with TemporaryDirectory() as tmp:
            work=Path(tmp)
            cli=work/"caller"
            cli.write_text("""#!/usr/bin/python3
import socket,sys
assert len(sys.stdin.buffer.read())==65
host,port=sys.argv[1].split(":")
with socket.create_connection((host,int(port))) as peer:
    for i,n in enumerate((32,177,48,48,154,16445,32)):
        frame=n.to_bytes(4,'big')+bytes([i])*n
        if i%2==0:
            peer.sendall(frame)
        else:
            incoming=bytearray()
            while len(incoming)<len(frame):
                chunk=peer.recv(len(frame)-len(incoming))
                assert chunk
                incoming.extend(chunk)
            assert incoming==frame
    peer.shutdown(socket.SHUT_WR)
sys.stdout.buffer.write(b'V'*100)
""")
            if late:
                script=cli.read_text().replace("assert len(sys.stdin.buffer.read())==65", "import select")
                script=script.replace("        if i%2==0:", """        if i<3:
            assert not select.select([sys.stdin],[],[],0)[0]
        if i==4:
            assert len(sys.stdin.buffer.read())==65
        if i%2==0:""")
                cli.write_text(script)
            cli.chmod(0o755)
            host={}
            def provision(service,guest,image,cpus,mib,out,timeout,report,port,exchange):
                if random_fixture:
                    from public_marker import check_enrollment
                    check_enrollment(report,required=True)
                    self.assertEqual(report["public_fixture_draw_preparation"],"loaded-before-provision-v1")
                    self.assertNotIn("public_synthetic_fixture",report)
                    self.assertNotIn("public_input_sha256",report)
                report["input_proxy_tid"]=threading.get_native_id()
                with _guest_socket() as stream:
                    exchange(stream,out,report)
                host.update(report)
            from contextlib import contextmanager
            @contextmanager
            def _guest_socket():
                a,b=socket.socketpair()
                if native_outer:
                    a.settimeout(30)
                def serve():
                    with b:
                        for i,(_,_,n,_) in enumerate(FIELDS):
                            frame=n.to_bytes(4,"big")+bytes([i])*n
                            if i%2:
                                b.sendall(frame)
                            else:
                                actual=b.recv(len(frame),socket.MSG_WAITALL)
                                assert actual==frame
                        b.shutdown(socket.SHUT_WR)
                thread=threading.Thread(target=serve)
                thread.start()
                try:
                    with a:
                        yield a
                finally:
                    thread.join(3)
                self.assertFalse(thread.is_alive())
            identity=dict(components={"/usr/bin/v3-recipient-origin":{"sha256":"origin"},
                                      "/opt/v3/nitro-framed-client":{"sha256":CLIENT}},
                          pcrs={f"PCR{i}":"public" for i in range(3)})
            from private_ingress_hardware import receipt_cut
            def check_cut(report,field,native=None):
                self.assertEqual(native is not None,random_fixture)
                if random_fixture:
                    from prepared_fixture_records import REPORT_PROFILE
                    self.assertEqual(report["public_fixture_reporting"],REPORT_PROFILE)
                    for key in ("public_fixture_selection","public_synthetic_fixture","public_input_sha256"):
                        self.assertNotIn(key,report,field)
                receipt_cut(report,field,native)
            with patch("private_ingress_hardware.run_exchange",provision),patch("private_ingress_hardware.receipt_cut",check_cut):
                collect_profile(None,None,cli,[],None if random_fixture else "admitted",work,identity,sha256(cli.read_bytes()).hexdigest(),
                                "origin",FIELDS,export=True,prepared_caller=True,input_at_proxy=True,
                                receipt_cuts=True,response_prefix_cut=True,fixed_relay=True,count_detached=True,input_after_handshake=late,
                                random_fixture_at_opening=random_fixture,native_outer=native_outer)
            measured=host["detached_caller_counter"]
            self.assertEqual(measured["challenge"],host["public_challenge"])
            opening=["before_input_marker","after_input_marker"] if late else []
            if late:
                self.assertIn("input_opening_tid",host)
                self.assertEqual(host["public_opening_flights_sha256"],sha256(b"".join(
                    n.to_bytes(4,"big")+bytes([i])*n for i,(_,_,n,_) in enumerate(FIELDS[:4]))).hexdigest())
            self.assertEqual(list(measured["samples"]),["before_provision","before_submit",*opening,"before_request_tid",
                             "before_last_request_byte_tid","response_first_byte_tid","response_received_tid"])
            self.assertLess(measured["samples"]["response_received_tid"][0],measured["terminal"][0])
            self.assertTrue(measured["empty_at_peer_exit"])
            return host


class ArchivedCaller(unittest.TestCase):
    def setUp(self):
        import json
        from private_detached_completion_pair import ARCHIVE
        if not (ARCHIVE/"verified.json").is_file():
            self.skipTest("requires the signed caller counter archive")
        self.host=json.loads((ARCHIVE/"admitted/host.json").read_bytes())
        self.tree=json.loads((ARCHIVE/"admitted/host-lifecycle.json").read_bytes())
        verified=json.loads((ARCHIVE/"verified.json").read_bytes())
        self.action=verified["arms"]["admitted"]["signed_action"]
        self.expected=verified["detached_caller"]["admitted"]

    def test_actual_signed_landmarks(self):
        from detached_caller_pmu import evidence
        output=evidence(self.host,self.tree,self.action)
        self.assertEqual(output,{k:v for k,v in self.expected.items() if k!="launcher_plus_caller_at_receipt"})

    def test_reject_altered_identity_counts_and_missing_landmarks(self):
        from copy import deepcopy
        from detached_caller_pmu import evidence
        from host_task_lifecycle import replay
        for field in ("challenge","trace_challenge","peer_hash","already_counted","running","backwards","missing","empty"):
            with self.subTest(field=field):
                host=deepcopy(self.host)
                tree=self.tree.copy()
                record=host["detached_caller_counter"]
                peer=record["peer"]
                if field=="challenge":
                    record["challenge"]="00"*32
                elif field=="trace_challenge":
                    tree["challenge_sha256"]="00"*32
                elif field=="peer_hash":
                    peer["argv_sha256"]="00"*32
                elif field=="already_counted":
                    task=next(iter(replay(self.tree).values()))
                    peer.update(pid=task["tid"],start_ticks=task["ticks"])
                elif field=="running":
                    record["terminal"][1]+=1
                elif field=="backwards":
                    record["terminal"][0]=0
                elif field=="missing":
                    del record["samples"]["before_last_request_byte_tid"]
                elif field=="empty":
                    record["empty_at_peer_exit"]=False
                with self.assertRaises(ValueError):
                    evidence(host,tree,self.action)


if __name__=="__main__":
    unittest.main()
