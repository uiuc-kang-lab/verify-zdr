"""Recover one addressed phase-four receive lane from a verified stopped cursor."""
import json
from pathlib import Path
import runpy

PROOF = Path(__file__).resolve().parents[1]
TYPED = runpy.run_path(str(PROOF / "padded-native-typed-stop-rows/project.py"))
STOP = TYPED["STOP"]
RESPONSE_BYTES = STOP["WIDTHS"][TYPED["RESPONSE"]][0]
HEADER = 4


def project(socket_bytes, journal_bytes, *, frame, address, launch_id, challenge, request, licensed):
    observation = TYPED["project"](socket_bytes, journal_bytes, address=address, launch_id=launch_id,
                                   challenge=challenge, request=request, licensed=licensed)
    if observation is None or (request.leg, request.method) != (STOP["tcp"].RELAY, "recv"):
        return None
    if len(frame) != HEADER + RESPONSE_BYTES or int.from_bytes(frame[:HEADER], "big") != RESPONSE_BYTES:
        return None
    calls = json.loads(socket_bytes)["calls"]
    parts = json.loads(journal_bytes)["returned_parts"]
    cursor = STOP["Cursor"](bytes.fromhex(challenge) if challenge is not None else None)
    for row, part in zip(calls[:request.ordinal], parts[:request.ordinal], strict=True):
        leg, method, demand, _, entry, _ = row
        cursor.returned(leg, method, demand, bytes.fromhex(part), entry)
    offset, budget = (0, HEADER) if cursor.size is None else (HEADER, RESPONSE_BYTES)
    have = len(cursor.header if offset == 0 else cursor.body)
    if cursor.sent != 0 or not frame.startswith(bytes(cursor.header + cursor.body)) or budget - have != request.demand:
        return None
    record = observation["returned"]
    part = None if record is None else bytes.fromhex(record["bytes"])
    result = "pending"
    after = have
    if part is not None:
        if part != frame[offset + have:offset + have + len(part)]:
            return None
        cursor.returned(request.leg, request.method, request.demand, part, observation["entry_ns"])
        result = "bytes" if part else "eof"
        after = len(cursor.header if offset == 0 else cursor.body)
        if after != have + len(part) or cursor.closed != (not part):
            return None
    next_expected = cursor.expected()
    return {
        "ticket": {"socket": address, "phase": 4, "offset": offset, "budget": budget},
        "before_have": have, "after_have": after, "closed": cursor.closed,
        "cut": offset + have, "demand": request.demand, "result": result,
        "returned_count": None if part is None else len(part),
        "returned_hex": None if part is None else part.hex(),
        "forwarded": cursor.sent, "next_call": next_expected,
        "entry_ns": observation["entry_ns"], "stop_ns": observation["sample_ns"],
        "after_ns": None if record is None else record["after_ns"],
    }
