import os
from pathlib import Path
import socket
import subprocess
from tempfile import TemporaryDirectory
from threading import Thread
import unittest

from caller_ready_control import FLIGHTS, ReadyInput, enrollment, verify


class Readiness(unittest.TestCase):
    def exchange(self, mode):
        report = dict(public_challenge="ab"*32,caller_sha256=enrollment()["caller_sha256"],
                      input_boundary="input-after-outer-handshake-v1")
        host,peer = socket.socketpair(socket.AF_UNIX,socket.SOCK_SEQPACKET)
        with host,peer,TemporaryDirectory() as tmp:
            run = Path(tmp)
            sender = ReadyInput(host,report)
            host.settimeout(2)
            peer.settimeout(2)
            sender.activate()
            self.assertEqual(peer.recv(1), b"S")
            for flight in FLIGHTS:
                (run/(flight+".bin")).write_bytes(flight.encode())
            events = []
            def mark(digest):
                events.append("mark")
                report["public_opening_flights_sha256"] = digest
            def fixture():
                events.append("fixture")
                return bytes(range(65))
            def flight(name):
                sender.forwarded(name,name.encode(),mark,fixture)
            with self.assertRaisesRegex(ValueError,"order"):
                flight("second")
            for name in FLIGHTS[:-1]:
                flight(name)
            self.assertEqual(events,[])
            if mode == "early":
                peer.sendall(b"Y"+bytes(32))
                with self.assertRaisesRegex(ValueError,"unsolicited"):
                    flight(FLIGHTS[-1])
                self.assertEqual(events,[])
                return
            def respond():
                challenge=peer.recv(100)
                if len(challenge)!=33 or challenge[:1]!=b"Q":
                    return
                answer=b"Y"+challenge[1:]
                if mode=="wrong":
                    answer=b"N"+challenge[1:]
                if mode=="stale":
                    answer=b"Y"+bytes(32)
                if mode=="long":
                    answer+=b"x"
                peer.sendall(answer)
            t=Thread(target=respond)
            t.start()
            try:
                if mode == "success":
                    flight(FLIGHTS[-1])
                    self.assertEqual(events,["mark","fixture"])
                    self.assertEqual(peer.recv(8192),bytes(range(65)))
                    self.assertEqual(peer.recv(8192),b"")
                    verify(report,run,report["caller_sha256"])
                    for key,value in (("public_challenge","cd"*32),("public_opening_flights_sha256","ef"*32),
                                      ("caller_sha256","01"*32)):
                        with self.assertRaises(ValueError):
                            verify(dict(report,**{key:value}),run,enrollment()["caller_sha256"])
                    report["caller_readiness"]["nonce"]="00"*32
                    with self.assertRaises(ValueError):
                        verify(report,run,report["caller_sha256"])
                else:
                    with self.assertRaisesRegex(ValueError,"incorrect"):
                        flight(FLIGHTS[-1])
                    self.assertEqual(events,[])
            finally:
                t.join(3)
                self.assertFalse(t.is_alive())

    def test_ack_before_opening(self):
        for mode in ("success","early","wrong","stale","long"):
            with self.subTest(mode=mode):
                self.exchange(mode)

    @unittest.skipUnless(os.getenv("V3_READY_CALLER_PROBE"),"set the compiled public Rust readiness probe")
    def test_compiled_confirm_on_inherited_socket(self):
        for packet,ok in ((b"Q"+bytes(range(32)),True),(b"Q",False),(b"Q"+bytes(33),False),
                          (b"Y"+bytes(32),False),(b"",False)):
            with self.subTest(packet=packet):
                host,peer=socket.socketpair(socket.AF_UNIX,socket.SOCK_SEQPACKET)
                with host,peer:
                    if packet:
                        host.sendall(packet)
                    host.shutdown(socket.SHUT_WR)
                    p=subprocess.run([os.environ["V3_READY_CALLER_PROBE"]],stdin=peer,timeout=5)
                    self.assertEqual(p.returncode,0 if ok else 1)
                    peer.close()
                    self.assertEqual(host.recv(100),b"Y"+packet[1:] if ok else b"")


if __name__ == "__main__":
    unittest.main()
