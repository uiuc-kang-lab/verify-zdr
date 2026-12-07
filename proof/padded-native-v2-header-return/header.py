"""Replay a signed stop and bind its final committed response-header receive to a raw lane."""
import argparse
import json
from pathlib import Path
import runpy
import subprocess

PROOF = Path(__file__).resolve().parents[1]
QUALIFIER = runpy.run_path(str(PROOF / "padded-native-v2-serial-qualification/qualify.py"))
SOURCE = runpy.run_path(str(QUALIFIER["RETURN_PROJECTION"]))
HEADER = SOURCE["RESPONSE_BYTES"].to_bytes(4, "big")


def verified_header(*, current_request, current_lane, observer_signature, **inputs):
    if observer_signature is None:
        raise ValueError("missing stopped observer signature")
    receipt = json.loads(QUALIFIER["qualify"](observer_signature=observer_signature, **inputs))
    evidence = receipt["statement"]["stopped_evidence"]
    view = evidence["projection"]
    address = inputs["address"]
    selected = SOURCE["nomination_fields"](current_request, address)
    if (selected is None or not view["enrolled"] or view["ending"] != "stopped"
            or view["admitted_callback"] is not None or view["terminal_callback"] is not None
            or selected["ordinal"] != view["returned_calls"] - 1):
        raise ValueError("selection is not the final committed receive at this stop")
    base = QUALIFIER["BASE"]
    data = {}
    for argument, limit, pin in (("socket_returns", QUALIFIER["OLD"]["SOCKET_LIMIT"], "socket_returns_sha256"),
                                 ("serial_capture", QUALIFIER["SERIAL_LIMIT"], "capture_sha256")):
        raw = base["read_bounded"](inputs[argument], limit)
        if base["sha"](raw) != evidence[pin]:
            raise ValueError(f"{argument} differs from the signed stop")
        data[argument] = json.loads(raw, object_pairs_hook=QUALIFIER["STOP"]["object_fields"])
    calls = data["socket_returns"]["calls"]
    rows = data["serial_capture"]["serial"]["returned"]
    cursor = SOURCE["ORIGINAL"]["Cursor"](bytes.fromhex(evidence["challenge"]) if evidence["challenge"] else None)
    for call, row in zip(calls[:-1], rows[:-1], strict=True):
        cursor.returned(*call[:3], bytes.fromhex(row["transferred_hex"]), call[4])
    if (cursor.phase != SOURCE["RESPONSE"] or cursor.size is not None or cursor.closed
            or cursor.expected() != SOURCE["SERIAL"]["operation"](selected)
            or any(rows[-1][k] != v for k, v in selected.items())):
        raise ValueError("signed return is outside the response header lane")
    have = len(cursor.header)
    ticket = {"socket": address, "phase": 4, "offset": 0, "budget": len(HEADER)}
    before = {"ticket": ticket, "have": have, "closed": False}
    if QUALIFIER["GATE"].canonical(current_lane) != QUALIFIER["GATE"].canonical(before):
        raise ValueError("current lane differs from the signed cursor")
    part = bytes.fromhex(rows[-1]["transferred_hex"])
    end = have + len(part)
    if bytes(cursor.header) != HEADER[:have] or end > len(HEADER) or part != HEADER[have:end]:
        raise ValueError("signed bytes differ from the public padded response header")
    return {"format": "fv-zdr/padded-v2-public-header-return/v1",
            "statement_sha256": receipt["statement_sha256"], "observer_signature_sha256": receipt["observer_signature_sha256"],
            "enrollment": receipt["statement"]["authorized_installation"]["enrollment"],
            "request": current_request, "before": before, "after": {"ticket": ticket, "have": end, "closed": not part},
            "returned_hex": part.hex(), "wrapper_before_ns": calls[-1][4], "wrapper_after_ns": calls[-1][5],
            "stop_bracket_ns": view["stop_bracket_ns"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("client", "policy", "operator-key", "observer-key", "installation-signature",
                  "observer-signature", "socket-returns", "serial-capture", "current-request",
                  "current-lane", "output"):
        parser.add_argument("--" + field, type=Path, required=True)
    for field in ("expected-operator-spki", "expected-observer-spki", "launch-id", "challenge"):
        parser.add_argument("--" + field, required=True)
    for field in ("port", "address", "relay-pid", "relay-start-ticks", "enclave-cid"):
        parser.add_argument("--" + field, type=int, required=True)
    args = vars(parser.parse_args())
    output = args.pop("output")
    try:
        for name in ("current_request", "current_lane"):
            raw = QUALIFIER["BASE"]["read_bounded"](args[name], 512)
            args[name] = json.loads(raw, object_pairs_hook=QUALIFIER["STOP"]["object_fields"])
        record = verified_header(**args)
        QUALIFIER["OLD"]["write_protected"](output, QUALIFIER["GATE"].canonical(record))
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as exc:
        parser.exit(1, str(exc) + "\n")
