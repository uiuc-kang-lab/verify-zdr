"""Replay the extracted field comparison against the stock curve predicate."""

import hashlib
import importlib.util
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "point_double_article", HERE.parent / "client-p384-point-double/algebra.py"
)
replay = importlib.util.module_from_spec(spec)
spec.loader.exec_module(replay)


def prove(args, trace):
    src = (args.hol / "EC/weierstrass.ml").read_text()
    [curve] = re.findall(r"^let weierstrass_curve = .*?;;", src, re.M | re.S)
    lines = ["let setter_gate = new_definition", "`setter_gate (f:A ring) a b x y <=>"]
    available = {"x", "y", "a", "b"}
    for i, (op, left, right) in enumerate(trace["steps"]):
        if op not in ("add", "mul") or left not in available or right not in available:
            raise ValueError("unknown field operation")
        lines.append(f"    let v{i} = ring_{op} f {left} {right} in")
        available.add(f"v{i}")
    left, right = trace["compare"]
    if left not in available or right not in available:
        raise ValueError("unbound comparison operand")
    lines.append(f"    {left} = {right}`;;")
    body = "\n".join([curve, *lines, (HERE / "oncurve.ml").read_text()])
    count = replay.execute_article(args, body, "P384_SETTER_CURVE_CLOSED")
    return {
        "article_sha256": hashlib.sha256(body.encode()).hexdigest(),
        "source_files": count,
        "closed": [
            "SETTER_DECODED_GATE",
            "SETTER_UNIT_PROJECTION",
            "SETTER_ENCODED_EQUALITY",
            "SETTER_MONT_ADD",
            "SETTER_SELECTED_P384",
        ],
    }
