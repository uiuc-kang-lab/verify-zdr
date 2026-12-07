import errno
from hashlib import sha256
from pathlib import Path
import re
import socket
import subprocess
from tempfile import TemporaryDirectory
import unittest

import native_serial_bytes as native


class LinkedRelay(unittest.TestCase):
    def test_build_and_price(self):
        with TemporaryDirectory() as tmp:
            obj = Path(tmp)/"relay.o"
            binary = Path(tmp)/"relay.so"
            subprocess.run(["as", "--64", native.IMAGE.with_name("native_serial_bytes.S"), "-o", obj], check=True)
            subprocess.run(["ld", "-shared", "--build-id=none", "-s", obj, "-o", binary], check=True)
            self.assertEqual(binary.read_bytes(), native.IMAGE.read_bytes())
            self.assertEqual(sha256(binary.read_bytes()).hexdigest(), native.PIN)
            dis = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", binary], text=True)
        ins = {int(pc, 16): asm for pc, asm in re.findall(r"^\s*([0-9a-f]+):\s+(.+)$", dis, re.M)}
        # Every jump through the successful RET is either width-controlled or
        # checks the public return value of poll or the byte transfer.
        self.assertEqual([(pc, asm.split()[0], int(asm.split()[1], 16))
                          for pc, asm in ins.items() if pc < 0x1096 and asm.startswith("j")],
                         [(0x1045, "je", 0x1086), (0x105d, "jne", 0x1096),
                          (0x107c, "jne", 0x10a2), (0x1084, "jne", 0x1047)])
        self.assertEqual([pc for pc in ins if ins[pc] == "syscall"], [0x1057, 0x1076])
        self.assertEqual(ins[0x1095], "ret")
        self.assertEqual([sum(lo <= pc < hi for pc in ins) for lo, hi in
                          [(0x1000, 0x1047), (0x1047, 0x1086), (0x1086, 0x1096)]], [22, 20, 8])

        proof = native.IMAGE.with_name("serial_service_proxy.rs").read_text()
        for name, lo, hi in (("entry", 0x1000, 0x1047), ("byte", 0x1047, 0x1086),
                             ("leave", 0x1086, 0x1096)):
            body, = re.findall(name+r"_pcs\(\)->Seq<nat> \{\s+seq!\[([^\]]+)\]", proof)
            self.assertEqual([int(x.removesuffix("nat"), 16) for x in body.split(",")],
                             [pc for pc in ins if lo <= pc < hi])
        # The two error branches share the successful epilogue after its xor.
        for pcs in ((0x1096,0x1099),(0x109b,0x10a0),(0x10a2,0x10a5),(0x10a7,0x10ac)):
            self.assertIn("seq!["+",".join(hex(x)+"nat" for x in pcs)+"]",proof)
            self.assertTrue(all(pc in ins for pc in pcs))

    def test_native_cuts_split_on_the_actual_wire_byte(self):
        a,b = socket.socketpair()
        with a,b:
            a.settimeout(2)
            b.settimeout(2)
            data = bytes(range(154))
            from concurrent.futures import ThreadPoolExecutor
            from select import select
            expected=len(data).to_bytes(4,"big")+data[:-1]
            def receive_prefix():
                result=bytearray()
                while len(result)<len(expected):
                    chunk=b.recv(len(expected)-len(result))
                    self.assertTrue(chunk)
                    result.extend(chunk)
                return result
            with ThreadPoolExecutor(max_workers=1) as pool:
                prefix=pool.submit(receive_prefix)
                def before_last():
                    self.assertEqual(prefix.result(timeout=2),expected)
                    self.assertFalse(select([b],[],[],0)[0])
                native.write_request_with_last_cut(a,data,before_last)
            self.assertEqual(b.recv(1),data[-1:])
            a.sendall(b"\0")
            def after_first():
                a.sendall(b"\0\0\x05hello")
            self.assertEqual(native.read_frame_after_first(b,5,5,after_first),b"hello")

    def test_enrollment_binds_the_live_text_and_launcher(self):
        row=native.enrollment()
        native.check_enrollment(row,row["launcher_tid"])
        for key,value in (("launcher_tid",-1),("code_sha256","0"*64),("seals",0),("entry_offset",0)):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError,"different native"):
                native.check_enrollment(dict(row,**{key:value}),row["launcher_tid"])

    def test_bytes_timeout_and_short_input(self):
        a,b = socket.socketpair()
        with a,b:
            a.settimeout(.25)
            b.settimeout(.25)
            for data in (bytes(64), bytes(range(64)), bytes([255])*64, b""):
                native.write_frame(a, data)
                self.assertEqual(native.read_frame(b, 0, 64), data)
            with self.assertRaises(TimeoutError):
                native.read_frame(b, 0, 64)
            a.sendall(bytes.fromhex("00000005ffee"))
            a.shutdown(socket.SHUT_WR)
            with self.assertRaises(OSError) as caught:
                native.read_frame(b, 5, 5)
            self.assertEqual(caught.exception.errno, errno.EPIPE)
