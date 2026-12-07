"""Project one nominated committed serial response receive with its original samples."""
from pathlib import Path
import runpy

PROOF = Path(__file__).resolve().parent.parent
SERIAL = runpy.run_path(str(PROOF / "padded-native-v2-serial-stop-projection/verify.py"))
ORIGINAL = SERIAL["ORIGINAL"]
TCP = SERIAL["TCP"]
RESPONSE = ORIGINAL["NAMES"].index("response")
RESPONSE_BYTES = ORIGINAL["WIDTHS"][RESPONSE][0]
HEADER = 4
NOMINATION_FIELDS = SERIAL["REQUEST_FIELDS"] | {"address"}


def nomination_fields(request, address):
    if (type(request) is not dict or request.keys() != NOMINATION_FIELDS
            or not SERIAL["uint64"](request["address"]) or request["address"] != address
            or request["leg"] != TCP.RELAY or request["method"] != "recv"):
        return None
    operation = {key: request[key] for key in SERIAL["REQUEST_FIELDS"]}
    SERIAL["verify_request"](operation, operation["ordinal"], SERIAL["REQUEST_FIELDS"])
    return operation


def project(socket_bytes, capture_bytes, *, frame, request, authorized_request, address, launch_id,
            challenge, client_sha256, policy_sha256, profile_sha256, platform="linux-x86_64"):
    """Return a qualified shape for exactly the last committed response receive."""
    qualified = SERIAL["verify"](
        socket_bytes, capture_bytes, address=address, launch_id=launch_id, challenge=challenge,
        client_sha256=client_sha256, policy_sha256=policy_sha256, profile_sha256=profile_sha256,
        platform=platform,
    )
    selected = nomination_fields(request, address)
    authorized = nomination_fields(authorized_request, address)
    if (selected is None or selected != authorized or not qualified["enrolled"]
            or qualified["ending"] != "stopped" or qualified["terminal_callback"] is not None
            or selected["ordinal"] != qualified["returned_calls"] - 1):
        return None
    if (type(frame) is not bytes or len(frame) != HEADER + RESPONSE_BYTES
            or int.from_bytes(frame[:HEADER], "big") != RESPONSE_BYTES):
        return None

    raw = SERIAL["decode"](socket_bytes, SERIAL["MAX_SOCKET_BYTES"])
    capture = SERIAL["decode"](capture_bytes, SERIAL["MAX_CAPTURE_BYTES"])
    calls = raw["calls"]
    returns = capture["serial"]["returned"]
    ordinal = selected["ordinal"]
    committed = returns[ordinal]
    if any(committed[key] != value for key, value in selected.items()):
        return None
    cursor = ORIGINAL["Cursor"](None if challenge is None else bytes.fromhex(challenge))
    for call, recorded in zip(calls[:ordinal], returns[:ordinal], strict=True):
        leg, method, demand, _, before, _ = call
        cursor.returned(leg, method, demand, bytes.fromhex(recorded["transferred_hex"]), before)
    if cursor.phase != RESPONSE or cursor.expected() != SERIAL["operation"](selected) or cursor.sent != 0:
        return None
    offset, budget = (0, HEADER) if cursor.size is None else (HEADER, RESPONSE_BYTES)
    have = len(cursor.header if offset == 0 else cursor.body)
    position = offset + have
    if not frame.startswith(bytes(cursor.header + cursor.body)) or budget - have != selected["demand"]:
        return None
    part = bytes.fromhex(committed["transferred_hex"])
    if part != frame[position:position + len(part)]:
        return None
    leg, method, demand, _, before, after = calls[ordinal]
    cursor.returned(leg, method, demand, part, before)
    updated = len(cursor.header if offset == 0 else cursor.body)
    if updated != have + len(part) or cursor.closed != (not part):
        return None

    return {
        "status": "qualified_serial_return_shape",
        "observation": {
            **request,
            "entry_ns": before,
            "sample_ns": capture["stop_before_ns"],
            "returned": {"after_ns": after, "bytes": committed["transferred_hex"]},
        },
        "sample_origin": "recorded_wrapper_bracket_and_sealing_lower_sample",
        "stop_bracket_ns": qualified["stop_bracket_ns"],
        "geometry": {
            "ticket": {"socket": address, "phase": 4, "offset": offset, "budget": budget},
            "cut": position, "demand": demand,
            "before_have": have, "after_have": updated, "closed": cursor.closed,
            "result": "bytes" if part else "eof",
            "returned_count": len(part), "forwarded": cursor.sent, "next_call": cursor.expected(),
        },
    }
