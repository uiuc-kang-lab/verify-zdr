import copy
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from private_ingress_hardware import receipt_cut
from public_marker import check_enrollment, IMAGE, PIN
from public_marker_counts import ARCHIVE, compare, read


class PublicMarker(unittest.TestCase):
    def test_archive_and_negative_controls(self):
        records = read(ARCHIVE)
        prices = compare(records)
        self.assertEqual(prices["pthread"], dict(child_lifetimes=[325, 324, 324, 324, 324],
                                               parent_first_to_fourth_birth=12340))
        self.assertEqual(prices["late"], dict(child_lifetimes=[39346, 38851, 38359, 38491, 38361],
                                             parent_first_to_fourth_birth=249520))
        changed = copy.deepcopy(records)
        changed["pthread"]["host"]["public_marker_sha256"] = "00" * 32
        with self.assertRaisesRegex(ValueError, "marker enrollment"):
            compare(changed)
        swapped = copy.deepcopy(records)
        host = swapped["pthread"]["host"]
        host["before_request_tid"] = host["input_opening_tid"]
        with self.assertRaisesRegex(ValueError, "identities differ"):
            compare(swapped)
        check_enrollment({})
        with self.assertRaisesRegex(ValueError, "marker enrollment"):
            check_enrollment({}, required=True)

    def test_failed_marker_produces_no_milestone(self):
        report = {}
        with self.assertRaises(OSError):
            receipt_cut(report, "before_request_tid", lambda: -11)
        self.assertEqual(report, {})

    def test_enrolled_callback_and_rebuild(self):
        self.assertEqual(sha256(IMAGE.read_bytes()).hexdigest(), PIN)
        code = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", "--start-address=0x1040",
                                        "--stop-address=0x1050", IMAGE], text=True)
        instructions = [" ".join(line.split()) for line in re.findall(r"^\s*[0-9a-f]+:\s+(.+)$", code, re.M)]
        self.assertEqual(instructions, ["sub $0x8,%rsp", "call 1020 <gettid@plt>", "add $0x8,%rsp",
                                        "cltq", "ret"])
        with tempfile.TemporaryDirectory() as dirname:
            obj = Path(dirname) / "marker.o"
            binary = Path(dirname) / "marker.so"
            subprocess.run(["cc", "-std=c11", "-O2", "-fPIC", "-fno-asynchronous-unwind-tables",
                            "-fno-stack-protector", "-fno-ident", "-pthread", "-c",
                            IMAGE.with_name("public_marker.c"), "-o", obj], check=True)
            subprocess.run(["ld", "-shared", "-s", "--build-id=none", "-z", "now", "-z", "noexecstack",
                            "-soname", "v3-public-marker.so", "-o", binary, obj], check=True)
            # Reproduction is specific to the release compiler and linker.
            version = subprocess.check_output(["cc", "--version"], text=True).splitlines()[0]
            linker = subprocess.check_output(["ld", "--version"], text=True).splitlines()[0]
            if version == "cc (GCC) 11.5.0 20240719 (Red Hat 11.5.0-5)" and linker == "GNU ld version 2.41-50.amzn2023.0.5":
                self.assertEqual(binary.read_bytes(), IMAGE.read_bytes())
