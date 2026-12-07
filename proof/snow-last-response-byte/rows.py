"""Portable reconstruction of the measured finite domain. No native trace or backend needed."""

import hashlib
import json


def canonical(value):
    return json.dumps(
        value, sort_keys=True, separators=(",", ":"), ensure_ascii=True
    ).encode()


def row_hash(value):
    return hashlib.sha256(canonical(value)).hexdigest()


def expand(receipt):
    """List ordered by octet 0..255, followed by EOF. Counters are cumulative."""
    codes = receipt["verdict_codes"]
    if (
        len(codes) != 257
        or set(codes) != {"A", "R", "E"}
        or codes[-1] != "E"
        or codes.count("E") != 1
    ):
        raise ValueError("invalid 257-choice domain")
    names = {"A": "accept", "R": "reject", "E": "eof"}
    prefix = receipt["response_ciphertext_prefix_hex"]
    if len(bytes.fromhex(prefix)) != 31:
        raise ValueError("incomplete common record")
    rows = []
    for i, code in enumerate(codes):
        byte = i if i < 256 else None
        row = {
            **receipt["class_rows"][names[code]],
            "last_byte": byte,
            "receive_operand_hex": None if byte is None else prefix + f"{byte:02x}",
        }
        rows.append(row)
    if row_hash(rows) != receipt["expanded_rows_sha256"]:
        raise ValueError("expanded rows differ from frozen per-worker outputs")
    return rows
