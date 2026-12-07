"""Expand the finite public observation table without any proof or tool dependencies."""

import hashlib
import json


def digest(value):
    return hashlib.sha256(
        json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()


def reconstruct(profile, prefix):
    codes = profile["verdict_codes"]
    if (
        len(codes) != 257
        or set(codes[:256]) != {"A", "R"}
        or codes[256] != "E"
        or len(bytes.fromhex(prefix)) != 31
    ):
        raise ValueError("invalid native final-byte domain")
    names = {"A": "accept", "R": "reject", "E": "eof"}
    return [
        {
            **profile["class_rows"][names[code]],
            "last_byte": i if i < 256 else None,
            "receive_operand_hex": prefix + f"{i:02x}" if i < 256 else None,
        }
        for i, code in enumerate(codes)
    ]


def expand(receipt, cpu):
    profile = receipt["profiles"][cpu]
    rows = reconstruct(profile, receipt["response_ciphertext_prefix_hex"])
    if digest(rows) != profile["expanded_rows_sha256"]:
        raise ValueError("expanded native rows differ from the frozen receipt")
    return rows
