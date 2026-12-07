from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import socket
import unittest

from recipient_pair_host import frame
from serial_service_proxy import BODY_WIDTHS,complete


def wire(data):
    return len(data).to_bytes(4,"big")+data


class SerialServiceProxy(unittest.TestCase):
    def test_widths_match_formal_inner_protocol(self):
        suffix=",".join(str(n+4) for n in BODY_WIDTHS)
        proof=Path(__file__).with_name("serial_service_proxy.rs").read_text()
        self.assertIn("seq![36nat,4+offer,"+suffix+"]",proof)

    def test_order_bytes_and_bidirectional_eof(self):
        from contextlib import ExitStack
        from native_serial_bytes import read_frame,write_frame
        for marker,io in ((0,()),(255,()),(0,(read_frame,write_frame)),(255,(read_frame,write_frame))):
            data=[bytes((i+marker+j)%256 for j in range(n)) for i,n in enumerate(BODY_WIDTHS)]
            with ExitStack() as stack:
                client,peer=socket.socketpair()
                upstream,server=socket.socketpair()
                for sock in (client,peer,upstream,server):
                    stack.enter_context(sock)
                    sock.settimeout(5)
                def reply():
                    for i in (0,2,4):
                        self.assertEqual(frame(server,len(data[i]),len(data[i])),data[i])
                        if i<4:
                            server.sendall(wire(data[i+1]))
                    self.assertEqual(server.recv(1),b"")
                    server.shutdown(socket.SHUT_WR)
                with ThreadPoolExecutor(max_workers=2) as pool:
                    proxy=pool.submit(complete,peer,upstream,*io)
                    service=pool.submit(reply)
                    for i in (0,2,4):
                        packet=wire(data[i])
                        client.sendall(packet[:3])
                        client.sendall(packet[3:])
                        if i<4:
                            self.assertEqual(frame(client,len(data[i+1]),len(data[i+1])),data[i+1])
                    client.shutdown(socket.SHUT_WR)
                    self.assertEqual(client.recv(1),b"")
                    proxy.result(timeout=5)
                    service.result(timeout=5)

    def test_wrong_handshake_width(self):
        client,peer=socket.socketpair()
        upstream,server=socket.socketpair()
        with client,peer,upstream,server:
            client.sendall(wire(bytes(47)))
            with self.assertRaisesRegex(ValueError,"outside"):
                complete(peer,upstream)
