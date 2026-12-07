"""Load the pinned predecessor caller with the extra native validation symbols."""

import importlib.util
import inspect
from pathlib import Path
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
sys.path[:0] = [
    str(PROOF / n) for n in ("client-p384-key-copy", "client-p384", "client-p384-order")
]
spec = importlib.util.spec_from_file_location(
    "key_copy_parent", PROOF / "client-p384-key-copy/check.py"
)
parent = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parent)
from join import EXTRA, TABLE
from dispatch import GROUP_METHOD


def load(elf):
    names = tuple(
        dict.fromkeys(
            [
                *parent.NAMES,
                *EXTRA,
                "ossl_ec_key_private_check",
                "ossl_ec_key_pairwise_check",
                "EC_KEY_free",
                "EC_KEY_get0_private_key",
                "EC_POINT_point2oct",
                "EC_POINT_oct2point",
                "BN_CTX_new",
                "BN_bn2binpad",
                "write",
                "read",
                "__libc_start_main",
                "EC_GROUP_new_by_curve_name",
                "BN_free",
            ]
        )
    )
    with patch.object(parent, "NAMES", names):
        sym, code, tables = parent.load(elf)
    group = next(data for pc, data in tables if pc == GROUP_METHOD)
    for off, name in TABLE.items():
        if int.from_bytes(group[off : off + 8], "little") != sym[name][0]:
            raise ValueError("different selected method " + name)
    if int.from_bytes(group[4:8], "little") != 406:
        raise ValueError("different selected field type")
    return sym, code, tables
