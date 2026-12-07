"""Extract a nominated public response socket observation from a verified stop."""
from dataclasses import dataclass
import json
from pathlib import Path
import runpy

PROOF = Path(__file__).resolve().parents[1]
STOP = runpy.run_path(str(PROOF / "padded-native-v2-stop-capture/verify.py"))
RESPONSE = STOP["NAMES"].index("response")


@dataclass(frozen=True)
class Request:
    address: int
    ordinal: int
    leg: str
    method: str
    demand: int


def project(socket_bytes, journal_bytes, *, address, launch_id, challenge, request, licensed):
    """Return the exact reached public observation, or None for an unavailable cut."""
    STOP["verify"](socket_bytes, journal_bytes, address=address, launch_id=launch_id, challenge=challenge)
    if (licensed is not True or not STOP["uint64"](request.address)
            or not STOP["uint64"](request.ordinal) or not STOP["uint64"](request.demand)
            or request.address != address):
        return None
    raw = json.loads(socket_bytes)
    journal = json.loads(journal_bytes)
    calls = raw["calls"]
    parts = journal["returned_parts"]
    pending = journal["pending_call"]
    if pending is None and not calls:
        return None
    ordinal = len(calls) if pending is not None else len(calls) - 1
    if request.ordinal != ordinal:
        return None
    cursor = STOP["Cursor"](bytes.fromhex(challenge) if challenge is not None else None)
    for row, part in zip(calls[:ordinal], parts[:ordinal], strict=True):
        leg, method, demand, _, entry, _ = row
        cursor.returned(leg, method, demand, bytes.fromhex(part), entry)
    if cursor.phase != RESPONSE or cursor.expected() != (request.leg, request.method, request.demand):
        return None
    if pending is not None:
        entry = pending["entered_ns"]
        returned = None
    else:
        _, _, _, _, entry, after = calls[ordinal]
        returned = {"after_ns": after, "bytes": parts[ordinal]}
    return {"address": address, "ordinal": ordinal, "leg": request.leg, "method": request.method,
            "demand": request.demand, "entry_ns": entry, "sample_ns": journal["stop_ns"], "returned": returned}
