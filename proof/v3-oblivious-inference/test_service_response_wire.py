import os
from pathlib import Path
import unittest


@unittest.skipUnless(os.getenv("V3_SERVICE_ELF"), "set V3_SERVICE_ELF to the enrolled service")
class ServiceResponseWire(unittest.TestCase):
    def test_service_id_and_selected_body(self):
        from check_service_response_wire import vector
        service = Path(os.environ["V3_SERVICE_ELF"])
        for ident in (bytes(8), b"publicID"):
            wires = []
            for admitted in (False, True):
                key, record, wire = vector(service, admitted, ident)
                self.assertEqual(len(key), 32)
                self.assertEqual(record[:10], b"\x02" + ident + b"\x00")
                self.assertEqual(record[10:26], bytes.fromhex("56334131000000020000001300000014")
                                 if admitted else bytes(16))
                self.assertEqual(wire[:4], bytes.fromhex("0000002e"))
                self.assertEqual(len(wire), 50)
                wires.append(wire)
            self.assertNotEqual(*wires)

    def test_native_request_handoff(self):
        from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
        from check_service_response_wire import transcript, vector
        service = Path(os.environ["V3_SERVICE_ELF"])
        outgoing, _ = transcript()[-2:]
        ident = b"publicID"
        request = b"\x01" + ident + bytes(i % 251 for i in range(1052))
        ciphertext = ChaCha20Poly1305(outgoing).encrypt(bytes(12), len(request).to_bytes(4, "big") + request, b"")
        wire = len(ciphertext).to_bytes(4, "big") + ciphertext
        self.assertEqual(vector(service, True, ident, request_wire=wire), vector(service, True, ident))
        opened = []
        def select(_base, payload):
            opened.append(payload)
            return payload[-16:]
        _, selected, _ = vector(service, True, ident, request_wire=wire, select=select)
        self.assertEqual(selected[10:], request[-16:])
        self.assertEqual(opened, [request[9:]])
        for bad_id, bad_wire in ((ident, wire[:-1] + bytes([wire[-1] ^ 1])), (bytes(8), wire)):
            with self.assertRaisesRegex(ValueError, "different authenticated request"):
                vector(service, True, bad_id, request_wire=bad_wire, select=select)
        self.assertEqual(opened, [request[9:]])
