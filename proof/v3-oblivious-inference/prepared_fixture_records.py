"""Preload both public qualification records before the input-opening marker."""
import ctypes
from contextlib import contextmanager
from hashlib import sha256
from pathlib import Path

from mailbox_placement import sealed_image
from random_opening_fixture import ARMS, SELECTION, draw_bit

IMAGE = Path(__file__).with_name("fixture-select-x86_64.elf")
PIN = "2b1708c636556efbd11f8fb662e80bd8962891cde2a7a837b3b95de1eb8d20cf"
REPORT_PROFILE = "arm-and-digest-after-exchange-v1"
PROFILE = "both-records-and-digests-before-provision-v1"
TEXT = bytes.fromhex("f7df4531c0420fb60406460fb60c024131c14121f94431c84288040141ffc04183f86175e0c3")
Payload = ctypes.c_ubyte * 97


class PreparedFixtures:
    def __init__(self, root):
        records = []
        for arm in ARMS:
            record = (root / arm / "private.record").read_bytes()
            if len(record) != 65:
                raise ValueError("invalid public fixture")
            records.append(Payload.from_buffer_copy(record + sha256(record).digest()))
        self.admitted, self.refused = records
        self.output = Payload()
        self.bit = None
        self.selected = False
        with sealed_image(IMAGE, 12952, PIN, "v3-fixture-select") as fd:
            lib = ctypes.CDLL(f"/proc/self/fd/{fd}")
            self.select = lib.select_fixture
            if ctypes.string_at(self.select, len(TEXT)) != TEXT:
                raise ValueError("unexpected fixture selector instructions")
        self.select.argtypes = [ctypes.c_uint, ctypes.POINTER(ctypes.c_ubyte),
                                ctypes.POINTER(ctypes.c_ubyte), ctypes.POINTER(ctypes.c_ubyte)]
        self.select.restype = None

    def open(self, report):
        if self.bit is not None:
            raise ValueError("public fixture already selected")
        self.bit = draw_bit(report)
        self.select(self.bit, self.admitted, self.refused, self.output)
        self.selected = True
        return ctypes.string_at(self.output, 65)

    @contextmanager
    def report_after(self, report):
        try:
            yield
        finally:
            if self.bit is not None:
                report.update(public_fixture_selection=SELECTION,
                              public_synthetic_fixture=ARMS[self.bit])
                if self.selected:
                    report["public_input_sha256"] = ctypes.string_at(ctypes.byref(self.output, 65), 32).hex()
