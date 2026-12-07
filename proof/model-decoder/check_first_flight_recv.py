#!/usr/bin/env python3
"""Replay the two service socket readers with bounded syscall returns and Linux errno."""
import argparse
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import sys

from first_flight_recv import ERRORS, SITES, step
from test_binding import file_offset

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
IMAGES = {"original": "dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d",
          "framed": "d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded"}
CONTROLS = {
    "different_syscall": (0xB89B34, "e01980d2", "c01980d2", "positive", "Linux recvfrom"),
    "nonzero_address": (0xB89AFC, "050080d2", "250080d2", "zero", "original recvfrom arguments"),
    "normalize_eintr_as_zero": (0x203543, "04", "00", "eintr", "wrong linked Linux errno normalization"),
    "different_interrupted_kind": (0x2035CB, "23", "2b", "eintr", "wrong linked Interrupted error kind"),
    "lose_count": (0xB0F418, "e10740f9", "e1031faa", "positive", "frame reader Linux byte count"),
    "retry_other_error": (0xB13930, "40008052", "20008052", "ordinal", "frame reader result class"),
    "unknown_errno_becomes_eintr": (0xB0F618, "e0031f2a", "80008052", "default", "normalized errno"),
}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def verify(path, name):
    image = path.read_bytes()
    if sha(image) != IMAGES[name]:
        raise ValueError(f"wrong {name} service")
    cases = {}
    for part in SITES:
        for mode in ("direct", "checked"):
            for event in ("positive", "zero", *ERRORS):
                for reinstall in ((False, True) if event in ERRORS else (False,)):
                    label = "/".join((part, mode, event, "reinstall" if reinstall else "installed"))
                    cases[label] = step(image, part, event, mode, reinstall)
    controls = {}
    for label, (pc, old, new, event, error) in CONTROLS.items():
        off = file_offset(image, pc)
        src, dst = bytes.fromhex(old), bytes.fromhex(new)
        if image[off:off + len(src)] != src or len(src) != len(dst):
            raise ValueError(f"unexpected control instruction/data for {label}")
        mutant = image[:off] + dst + image[off + len(src):]
        try:
            step(mutant, "body", event, "checked", True)
        except ValueError as ex:
            if error not in str(ex):
                raise ValueError(f"wrong control failure for {label}: {ex}") from ex
        else:
            raise ValueError(f"control survived: {label}")
        controls[label] = {"address": hex(pc), "required_failure": error}
    return {"elf_sha256": sha(image), "classified_return": {key: hex(end) for key, (_, end) in SITES.items()},
            "syscall": 207, "raw_errno_inclusive": [1, 4095], "interrupted_errno": 4,
            "cases": cases, "rejected_controls": controls}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("original", type=Path)
    p.add_argument("framed", type=Path)
    args = p.parse_args()
    reports = {name: verify(getattr(args, name), name) for name in IMAGES}
    sources = {Path(m.__file__).resolve() for m in sys.modules.values()
               if getattr(m, "__file__", None) and Path(m.__file__).suffix == ".py"
               and Path(m.__file__).resolve().is_relative_to(ROOT)}
    sources.add(HERE.parent / "offer-wire/machine.py")  # loaded by file path
    print(json.dumps({"images": reports, "triton": version("triton-library"),
                      "source_sha256": {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in sorted(sources)}},
                     indent=2, sort_keys=True))
