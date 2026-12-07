"""Check handshake records on the six retained development relay journals."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CAPTURE = HERE.parent / "padded-successor-nitro"
sys.path.insert(0, str(CAPTURE))
import audit_interruptions as audit


def replay():
    receipts = json.loads((CAPTURE / "interruption-audit.json").read_bytes())
    records = []
    for pair in receipts["pairs"]:
        for role, reference in enumerate(pair["workers"]):
            cut = pair["cut"]
            victim = pair["interrupted_role"]
            directory = CAPTURE / "interrupted-sessions" / str(cut) / f"worker-{role}"
            data = audit.load(directory)
            result = audit.check_worker(data, role, victim, cut)
            if result["files_sha256"] != reference["files_sha256"]:
                raise ValueError("worker journal differs from audited capture")
            frames = audit.parse_stream(data["public-frames.bin"], role != victim)[:4]
            for frame, phase in zip(frames, result["phase_returns"][:4]):
                if (sum(phase["recv_header_counts"]) + sum(phase["recv_payload_counts"]) != len(frame)
                        or sum(phase["send_counts"]) != len(frame)):
                    raise ValueError("partial handshake frame")
            records.append((cut, role, result["cid"], tuple(frame[4:] for frame in frames)))
    rows = []
    for cut, role, cid, witness in records:
        matches = [(c, r) for c, r, _, other in records if witness == other]
        key_matches = [(c, r) for c, r, _, other in records if witness[1][4:36] == other[1][4:36]]
        if matches != [(cut, role)] or key_matches != matches:
            raise ValueError("ambiguous recorded responder")
        rows.append({"cut":cut, "role":role, "journal_cid":cid,
                     "matching_journals":matches, "matching_public_keys":len(key_matches)})
    return rows


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
