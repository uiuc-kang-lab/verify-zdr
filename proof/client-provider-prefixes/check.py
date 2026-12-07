#!/usr/bin/env python3
"""Replay native control extraction, the invariant certificate and the prefix accounting theorem."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import capstone
import control
from control import PHASES, ROOT, require, sites

HERE = Path(__file__).resolve().parent
PARENT = "proof/native-client-record-sites/evidence.json"
PARENT_HASH = "4d1a75f82a5382a0e58687e545e4d79b5d31b206e8a3d1011f3132d5608de387"
CLAIMS = ("prefix_balance", "account", "certify")
CHECKED_TOOLS = ROOT / "proof/packet-schedule-resources/evidence.json"
TOOL_RECEIPT = "f2974010dea5d7cc624f474fe8049308ac7521707b442c38eae26e086bc5a468"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def native_traces(edges, executions):
    # Epsilon closure between consecutive observed guest PCs. Keep every branch
    # and stop on the first watched instruction, including a repeated watched PC.
    outgoing = {}
    for a, b, _ in edges:
        outgoing.setdefault(a, set()).add(b)
    names = {label: pc for pc, label in sites.SITES.items()}
    next_sites = {}
    for pc in names.values():
        stack = list(outgoing.get(pc, ()))
        seen, cuts = set(), set()
        while stack:
            node = stack.pop()
            if node in seen:
                continue
            seen.add(node)
            if node in sites.SITES:
                cuts.add(node)
            else:
                stack.extend(outgoing.get(node, ()))
        next_sites[pc] = cuts
    for cases in executions.values():
        for run in cases.values():
            rows = [names[v] for v in run["ordered_sites"]]
            require(rows and rows[0] == sites.REQUEST and all(b in next_sites[a] for a, b in zip(rows, rows[1:])),
                    "native trace failed graph projection")
    return sum(map(len, executions.values()))


def serialized(start, masks, edges):
    fields = [start, len(masks), *(sum(1 << i for i, bit in enumerate(row) if bit) for row in masks),
              len(edges), *(v for edge in edges for v in edge)]
    return " ".join(map(str, fields))


def run(args, **kwargs):
    return subprocess.run(args, text=True, capture_output=True, timeout=240, **kwargs)


def verified(verus, work, source):
    path, exe = work / "main.rs", work / "prefix-check"
    path.write_text(source + "\n" + (HERE / "driver.rs").read_text())
    checked = run([verus, "--no-cheating", "--num-threads", "1", "--triggers-mode", "silent",
                   "--compile", "-o", exe, path], cwd=work)
    log = checked.stdout + checked.stderr
    match = re.search(r"^verification results:: (\d+) verified, 0 errors$", log, re.M)
    require(checked.returncode == 0 and match and "partial verification" not in log, log)
    return exe, int(match[1])


def check_certificate(exe, packet, wanted=True):
    result = run([exe], input=packet)
    if wanted:
        require(result.returncode == 0 and result.stdout.strip() == "certificate accepted", result.stderr)
    else:
        require(result.returncode == 1 and result.stderr.strip() == "certificate rejected",
                "unexpected certificate control result")


def controls(exe, start, masks, indexed, edges, verus, work, source):
    n = {name: PHASES.index(name) for name in PHASES}
    def recode(site, new):
        xs = list(indexed)
        rows = [i for i in range(len(xs)) if edges[i][0] == site]
        require(len(rows) == 1, "changed single transfer control")
        i, = rows
        xs[i] = (*xs[i][:2], new)
        return xs
    substitutions = {
        "charge Snow encrypt on wrapper entry": recode(sites.SEAL_CALL, n["encrypt_issue"]),
        "omit decrypt entry for a suspended primitive": recode(0x513844, 0),
        "treat encrypt return as adapter retirement": recode(0x514D70, n["seal_clear"]),
        "publish wrapper completion immediately after decrypt": recode(0x514984, n["open_return"]),
    }
    for changed in substitutions.values():
        check_certificate(exe, serialized(start, masks, changed), False)
    # A short counterexample can end immediately after issue. A returned-only
    # bound would lose that invocation without the outstanding term.
    wrong = "issues(es,xs,returned)+pending(z,issue,returned)"
    require(source.count(wrong) == 1, "changed balance mutation")
    path = work / "wrong.rs"
    path.write_text(source.replace(wrong, "issues(es,xs,returned)"))
    proc = run([verus, "--crate-type", "lib", "--no-cheating", "--num-threads", "1",
                "--triggers-mode", "silent", path], cwd=work)
    log = proc.stdout + proc.stderr
    require(proc.returncode and "postcondition not satisfied" in log and "1 errors" in log,
            "missing semantic rejection of returned-only accounting: " + log)
    return [*substitutions, "omit outstanding callers from prefix balance"]


def evidence(client, verus, work):
    require(sha(ROOT / PARENT) == PARENT_HASH and sha(CHECKED_TOOLS) == TOOL_RECEIPT, "changed parent receipt")
    parent = json.loads((ROOT / PARENT).read_bytes())
    for path, pin in (parent["parents_sha256"] | parent["inputs_sha256"]).items():
        require(sha(ROOT / path) == pin, "changed native input " + path)
    tool_pins = json.loads(CHECKED_TOOLS.read_bytes())["tools_sha256"]
    for name, pin in tool_pins.items():
        require(sha(verus.parent / name) == pin, "different verifier " + name)
    records = [json.loads((ROOT / "proof/model-decoder" / (name + "_evidence.json")).read_bytes())
               for name in ("client_request_seal", "client_response_open")]
    edges, instructions, original = control.native_edges(client.read_bytes(), *records)
    require(original == parent["control_flow"] and capstone.__version__ == parent["capstone"], "different caller graph")
    start, masks, indexed, code_hash, reach = control.certificate(edges)
    native = native_traces(edges, parent["executions"])
    kernel = (HERE / "prefix.rs").read_text()
    exe, count = verified(verus, work, kernel)
    certificate = serialized(start, masks, indexed)
    check_certificate(exe, certificate)
    tests = controls(exe, start, masks, indexed, edges, verus, work, kernel)
    cuts = {hex(a): [PHASES[v] for v in sorted(reach[a])] for a in (
        sites.SEAL, control.ENCRYPT, 0x51393C, 0x513954, sites.SEAL_RETURN,
        sites.OPEN, control.DECRYPT, 0x513848, 0x513858, sites.OPEN_RETURN)}
    files = [p for p in HERE.iterdir() if p.suffix in (".rs", ".py", ".md")]
    return {"schema": 1, "selected_client_sha256": sites.CLIENT, "strict_verus_obligations": count,
            "theorems": list(CLAIMS), "decoded_instructions": instructions, "cfg_vertices": len(masks),
            "cfg_edges": len(edges), "reachable_vertex_phase_pairs": sum(map(sum, masks)),
            "cfg_sha256": code_hash, "certificate_sha256": hashlib.sha256(certificate.encode()).hexdigest(),
            "selected_phases": cuts, "parent_native_traces_admitted": native, "semantic_controls": tests,
            "scope": {"finite_prefix": True, "interleaved_invocations": True, "requires_faithful_owner_and_edges": True,
                      "ordinary_helper_call_discipline": True, "detects_divergence": False,
                      "deployment_law_established": False},
            "tools_sha256": tool_pins, "capstone": capstone.__version__,
            "parents_sha256": {PARENT: PARENT_HASH, str(CHECKED_TOOLS.relative_to(ROOT)): TOOL_RECEIPT},
            "inputs_sha256": {str(p.relative_to(ROOT)): sha(p) for p in [*files, ROOT / "proof/native-client-record-sites/sites.py"]}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("--verus", type=Path, default=os.getenv("ZDR_VERUS"))
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="client-provider-prefix-") as tmp:
        result = evidence(args.client, args.verus.resolve(), Path(tmp))
    encoded = json.dumps(result, sort_keys=True, indent=2) + "\n"
    if args.check:
        require(encoded == (HERE / "evidence.json").read_text(), "different prefix evidence")
        print("Matched native client provider prefix evidence")
    else:
        print(encoded, end="")
