"""Verify the two candidate offers and locate the parent VSOCK response in each trace."""
import argparse
from decimal import Decimal
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import native_client_session as native
import replay_session as session

VERIFIER = "314c39036023a8f351f291633ee08af6a11b6129a2b86a81c96355086f4bf25a"


def trace_times(folder, summary_path=None, *, receipt_forwarded=True):
    launch = json.loads((folder / "launch.json").read_bytes())
    sizes = json.loads((summary_path or folder / "summary.json").read_bytes())["observed_payload_bytes"]
    traces = [path.read_text() for path in folder.glob("relay.trace.*")]
    connections = re.findall(r"connect\(\d+<socket:\[(\d+)\]>, \{sa_family=AF_VSOCK, "
                             r"svm_cid=(0x[0-9a-f]+), svm_port=(0x[0-9a-f]+),.*?\) = 0 <", "\n".join(traces))
    (inode, cid, port), = connections
    if int(cid, 16) != launch["EnclaveCID"] or int(port, 16) != 5000:
        raise ValueError("different VSOCK endpoint")
    call = re.compile(r"^(\d+\.\d+) (recvfrom|sendto)\(\d+<socket:\[" + inode
                      + r"\]>, .* = (\d+) <(\d+\.\d+)>$", re.M)
    lanes = {"sendto": [], "recvfrom": []}
    for text in traces:
        for start, op, length, elapsed in call.findall(text):
            if int(length):
                lanes[op].append((Decimal(start), Decimal(elapsed), int(length)))

    def locate(op, phases, offset):
        rows = sorted(lanes[op])
        if sum(item[2] for item in rows) != sum(4 + sizes[phase] for phase in phases):
            raise ValueError("relay stream length differs from verified transcript")
        cursor = 0
        for start, elapsed, length in rows:
            if cursor <= offset < cursor + length:
                return start, start + elapsed, length
            cursor += length
        raise ValueError("missing response cut")

    request_end = sum(4 + sizes[k] for k in ("challenge", "first", "request"))
    response_start = sum(4 + sizes[k] for k in ("offer", "second"))
    upstream = ("challenge", "first", "request") + (("receipt",) if receipt_forwarded else ())
    sent, _, _ = locate("sendto", upstream, request_end - 1)
    _, received, n = locate("recvfrom", ("offer", "second", "response"), response_start)
    return {"final_request_send_entry_to_first_response_return_us": int((received-sent)*1_000_000),
            "first_response_receive_bytes": n}


def replay(client, verifier, folders):
    expected = (HERE / "policy.json").read_bytes()
    if any((folder / "policy.json").read_bytes() != expected for folder in folders):
        raise ValueError("different candidate policy")
    original = session.HERE
    try:
        session.HERE = HERE  # Select this independently measured image for the existing attestation replay.
        checked = native.replay(verifier, VERIFIER, client, *folders)
    finally:
        session.HERE = original
    return {"image_sha256": checked["runs"][0]["image_sha256"], "client_sha256": checked["native_client_sha256"],
            "swapped_challenges_rejected": checked["crossed_challenges_rejected"],
            "trials": [{**trace_times(folder), "signed_module_id": run["module_id"],
                        "archive_sha256": run["archive_sha256"]} for folder, run in zip(folders, checked["runs"], strict=True)]}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ("client", "verifier", "trial1", "trial2"):
        cli.add_argument(arg, type=Path)
    args = cli.parse_args()
    print(json.dumps(replay(args.client.resolve(), args.verifier.resolve(),
                            [args.trial1.resolve(), args.trial2.resolve()]), indent=2, sort_keys=True))
