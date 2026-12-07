"""Verify deadline feasibility and replay the original six ARM64 relay journals."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CAPTURE = HERE.parent / "padded-successor-nitro"
sys.path.insert(0, str(CAPTURE))
import audit_interruptions as audit


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def qualify(work):
    verifier = Path(os.environ["ZDR_VERUS"])
    source = HERE / "deadlines.rs"
    flags = [verifier, "--crate-type", "lib", "--crate-name", "deadline", "--triggers-mode", "silent", "--no-cheating"]
    good = subprocess.check_output([*flags, "--compile", source], cwd=work, text=True)
    count = int(re.search(r"(\d+) verified, 0 errors", good)[1])
    rustc = subprocess.check_output(["rustup", "which", "rustc"], text=True).strip()
    binary = work / "replay"
    subprocess.run([rustc, "--edition=2021", "--extern", f"deadline={work}/libdeadline.rlib",
                    "-L", f"dependency={verifier.parent}", HERE / "replay.rs", "-o", binary], check=True)
    controls = []
    for label, old, new in [
        ("discard_timing_loss", "let d=mass(rows,|p:Pair<V>|p.lk!=p.rk);", "let d=0nat;"),
        ("exclude_equal_deadline", "if cuts[mid]<time", "if cuts[mid]<=time"),
        ("allow_completion_at_excluded_cut", "else {cuts[k-1]+1}", "else {cuts[k-1]}"),
        ("combine_incompatible_brackets", "legal(a,cuts,k) && legal(b,cuts,k)", "legal(a,cuts,k) || legal(b,cuts,k)"),
    ]:
        text = source.read_text()
        if text.count(old) != 1:
            raise ValueError(label)
        changed = work / "changed.rs"
        changed.write_text(text.replace(old, new))
        bad = subprocess.run([*flags, changed], cwd=work, text=True, capture_output=True)
        if bad.returncode != 1 or not re.search(r"error: (postcondition not satisfied|invariant not satisfied|assertion failed)", bad.stderr):
            raise ValueError(label + bad.stderr)
        controls.append(label)
    return binary, count, controls


def worker(directory, role, victim, cut, archived):
    data = audit.load(directory)
    report = audit.check_worker(data, role, victim, cut)
    if report["files_sha256"] != archived["files_sha256"]:
        raise ValueError("worker journal differs from archived audit")
    origin = json.loads(data["summary.json"])["socket_clock_origin_ns"]
    calls = json.loads(data["socket-returns.json"])["calls"]
    tags = []
    for phase, record in enumerate(report["phase_returns"]):
        for key in ("recv_header_counts", "recv_payload_counts", "send_counts"):
            tags.extend([phase] * len(record[key]))
    tags.append(7)
    rows = [(phase, verb, n, origin + start, origin + end)
            for phase, (_, verb, _, n, start, end) in zip(tags, calls, strict=True)]
    if any(x[4] > y[3] for x, y in zip(rows, rows[1:])):
        raise ValueError("overlapping calls on one worker")
    return rows


def replay(binary, reference):
    pairs = []
    for pair in reference["pairs"]:
        cut, victim = pair["cut"], pair["interrupted_role"]
        directory = CAPTURE / "interrupted-sessions" / str(cut)
        meta = directory / "pair.json"
        if sha(meta) != pair["pair_sha256"]:
            raise ValueError("different gate journal")
        marks = json.loads(meta.read_bytes())
        audit.gates(marks, cut, victim)
        workers = [worker(directory / f"worker-{i}", i, victim, cut, ref) for i, ref in enumerate(pair["workers"])]
        gates = [event["monotonic_ns"] for event in marks["events"]]
        # Cover every change of either worker's feasible range, including the
        # closed endpoint itself and the preceding integer nanosecond.
        cuts = sorted(set(gates) | {d for rows in workers for *_, start, end in rows for d in (start-1, start, end-1, end)})
        rows = [row for lane in workers for row in lane]
        text = " ".join(map(str, cuts)) + "\n" + "".join(f"{r[3]} {r[4]}\n" for r in rows)
        out = subprocess.check_output([binary], input=text, text=True)
        ranges = [tuple(map(int, line.split())) for line in out.splitlines()]
        if len(ranges) != len(rows):
            raise ValueError("missing deadline classification")
        snapshots = []
        ambiguous = both = 0
        for j, at in enumerate(cuts):
            groups = []
            start = 0
            for lane in workers:
                part = ranges[start:start+len(lane)]
                start += len(lane)
                lo = sum(last <= j for _, last in part)
                hi = sum(first <= j for first, _ in part)
                if (lo, hi) != (sum(r[4] <= at for r in lane), sum(r[3] <= at for r in lane)):
                    raise ValueError("disagrees with direct integer-time oracle")
                def totals(n):
                    return [sum(row[2] for row in lane[:n] if row[:2]==tag)
                            for tag in ((5,"recv"),(5,"send"),(6,"recv"))]
                groups.append({"completed_calls":[lo,hi], "minimum_bytes":totals(lo), "maximum_bytes":totals(hi)})
            uncertain = sum(g["completed_calls"][0] != g["completed_calls"][1] for g in groups)
            ambiguous += uncertain > 0
            both += uncertain == 2
            if at in gates:
                snapshots.append({"event":marks["events"][gates.index(at)]["event"], "at_ns":at, "workers":groups})
        pairs.append({"cut":cut, "calls":len(rows), "distinct_cuts":len(cuts), "ambiguous_cuts":ambiguous,
                      "both_workers_ambiguous":both, "gate_snapshots":snapshots})
    return pairs


if __name__ == "__main__":
    audit_path = CAPTURE / "interruption-audit.json"
    reference = json.loads(audit_path.read_bytes())
    for name, pin in reference["inputs_sha256"].items():
        if sha(HERE.parents[1] / name) != pin:
            raise ValueError(name)
    with tempfile.TemporaryDirectory() as tmp:
        binary, count, controls = qualify(Path(tmp))
        result = replay(binary, reference)
    inputs = [Path(__file__).resolve(), HERE/"deadlines.rs", HERE/"replay.rs", audit_path]
    print(json.dumps(dict(verified=count, rejected=controls, pairs=result,
                          inputs_sha256={str(p.relative_to(HERE.parents[1])):sha(p) for p in inputs}), indent=2))
