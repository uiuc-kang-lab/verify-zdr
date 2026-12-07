#!/usr/bin/env python3
"""Replay the augmented monitor, native graph and the blocked two-client executions."""
import argparse
from collections import defaultdict, deque
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BODY = 0x38432C
NATIVE = "proof/blocked-client-continuations/evidence.json"
MONITOR = "proof/client-access-monitor/evidence.json"
IO = "proof/model-decoder/client_transport_handoff_evidence.json"
PINS = {NATIVE: "c6a40d8eaa65814c7a1e601c185dea5ab050c0c290f15b91064b7b7899e810d6",
        MONITOR: "8fc599cab1fc8b5120f77cb21cfe16b547df7b37fc4c50305caff5acbc65e5b1",
        IO: "1f55bf4ac42b560198ce3973db94894b55b53d363f3caa9394830194d4d8c6dd"}


def require(test, why):
    if not test:
        raise ValueError(why)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def compile_checker(root, work, verus):
    shutil.copyfile(root / "proof/client-provider-prefixes/prefix.rs", work / "graph.rs")
    shutil.copyfile(root / "proof/client-access-monitor/monitor.rs", work / "monitor.rs")
    shutil.copyfile(HERE / "stop.rs", work / "stop.rs")
    shutil.copyfile(HERE / "driver.rs", work / "driver.rs")
    flags = [verus, "--num-threads", "1", "--triggers-mode", "silent", "--no-cheating"]
    def verify(*extra):
        return subprocess.run([*flags, *extra, work / "driver.rs"], text=True,
                              capture_output=True, cwd=work, timeout=180)
    exe = work / "observer"
    checked = verify("--compile", "-o", exe)
    log = checked.stdout + checked.stderr
    count = re.search(r"^verification results:: (\d+) verified, 0 errors$", log, re.M)
    require(checked.returncode == 0 and count and "partial verification" not in log, log)
    path = work / "stop.rs"
    source = path.read_text()
    controls = {}
    for label, method, anchor, replacement in (
        ("emit before the response-body stop", "feed", "pc == BODY && i < m.slots.len()",
         "pc != BODY && i < m.slots.len()"),
        ("report a body failure at every other destination", "exact", "pcs[es[s.edge as int].dst as int] == BODY)",
         "pcs[es[s.edge as int].dst as int] != BODY)"),
        ("claim every owner's later edges are quiet", "later", "==> quiet_for(who,es,pcs,xs)",
         "==> quiet_for(0,es,pcs,xs)"),
    ):
        require(source.count(anchor) == 1, "ambiguous mutation")
        path.write_text(source.replace(anchor, replacement))
        try:
            failed = verify()
        finally:
            path.write_text(source)
        diag = failed.stdout + failed.stderr
        require(failed.returncode and "postcondition not satisfied" in diag and
                "stop.rs:" in diag and re.search(r"\d+ verified, [1-9]\d* errors?", diag) and
                not re.search(r"resource limit|timeout|internal error|error\[E", diag, re.I), diag)
        controls[label] = method
    return exe, int(count[1]), controls


def certificate(mon, exe, args, graph, parent):
    _, start, masks, pcs, edges, targets = mon.native_graph(args.client, graph)
    original = mon.serialize(start, masks, pcs, edges)
    require(hashlib.sha256(original.encode()).hexdigest() == parent["certificate_sha256"],
            "different native graph or phase certificate")
    require(pcs.count(BODY) == 1 and BODY not in targets and BODY == mon.sites.BODY_EOF,
            "different native body stop")
    data = args.client.read_bytes()
    require(mon.sites.code(data, BODY, 4).hex() == "68008052", "different body error status")
    node = pcs.index(BODY)
    successors = defaultdict(set)
    for src, dst, _ in edges:
        successors[src].add(dst)
    reachable = {node}
    todo = deque([node])
    while todo:
        for nxt in successors[todo.popleft()]:
            if nxt not in reachable:
                reachable.add(nxt)
                todo.append(nxt)
    def packet(after, pcs):
        rows = [value for i, (pc, phases) in enumerate(zip(pcs, masks, strict=True))
                for value in (pc, sum(1 << p for p, b in enumerate(phases) if b), int(i in after))]
        return mon.encode(["certify", start, len(pcs), *rows, len(edges), *(x for e in edges for x in e)])
    payload = packet(reachable, pcs)
    require(mon.checked_input(exe, payload) == ["certificate accepted"], "extended graph rejected")
    mon.checked_input(exe, packet(reachable - {node}, pcs), "incorrect body-stop certificate")
    mon.checked_input(exe, packet(reachable | {pcs.index(mon.control.ENCRYPT)}, pcs),
                      "incorrect body-stop certificate")
    alternate = pcs.copy()
    alternate[pcs.index(mon.control.DECRYPT)] = BODY
    mon.checked_input(exe, packet(reachable, alternate), "incorrect body-stop certificate")
    return set(targets) | {mon.sites.REQUEST, BODY}, {
        "native_edges": len(edges), "nodes_at_or_after_failure": len(reachable),
        "antecedent_pcs": sorted(hex(pcs[s]) for s, d, _ in edges if d == node),
        "certificate_sha256": hashlib.sha256(payload.encode()).hexdigest()}


def replay(args, work):
    root = args.sources.resolve()
    records = {}
    for key, digest in PINS.items():
        require(sha(root / key) == digest, "changed parent " + key)
        record = json.loads((root / key).read_bytes())
        for group in ("inputs_sha256", "parents_sha256"):
            for path, pin in record.get(group, {}).items():
                require(sha(root / path) == pin, "changed source " + path)
        records[key] = record
    base = load(root / "proof/blocked-client-continuations/check.py", "blocked_native")
    paired = load(root / "proof/two-client-access-observation/check.py", "paired_native")
    docs = paired.pins(root)
    parent = records[MONITOR]
    held = load(root / "proof/paused-native-client/check.py", "held_native")
    vectors = load(root / paired.VECTORS, "paired_inputs")
    sys.path.insert(0, str(root / "proof/client-access-monitor"))
    mon = load(root / "proof/client-access-monitor/check.py", "public_monitor")
    import observe
    sys.path.insert(0, str(root / "proof/nsm-issuer"))
    from wire_vectors import Guest
    native_tools = {name: sha(getattr(args, name)) for name in ("clang", "lld", "qemu")}
    held.checked_inputs(root, native_tools)
    require(native_tools == parent["native_tools_sha256"] and sha(args.client) == parent["client_sha256"],
            "different native tool or client")
    for path, digest in parent["tools_sha256"].items():
        require(sha(args.verus.parent / path) == digest, "different verifier")
    exe, count, mutants = compile_checker(root, work, args.verus)
    watched, proof = certificate(mon, exe, args, docs["proof/client-provider-prefixes/evidence.json"], parent)
    guest, _ = observe.build(args.client, work, args.clang, args.lld, root)
    require(sha(guest) == records[NATIVE]["runner_sha256"], "different blocked client fixture")
    profiles = {}
    for cpu, prior in records[NATIVE]["profiles"].items():
        trials = {}
        fixtures = [paired.synthetic_session(slot, cpu, docs[paired.ARCHIVE], vectors, held)
                    for slot in (0, 1)]
        for case, suffix in prior["continuations"].items():
            cut, new = base.capture(cpu, case, work, args, guest, fixtures, watched, paired, held, Guest)
            require(json.loads(json.dumps(cut)) == prior["cut"], "different common native cut")
            old_word = prior["cut"]["watched_word"] + suffix["watched_suffix"]
            word = cut["watched_word"] + new["watched_suffix"]
            erased = [list(row) for row in word if row != (1, BODY)]
            require(erased == old_word and new["result"] == suffix["result"] and
                    new["peer_continuation"] == suffix["peer_continuation"], "old native observation changed")
            marks = mon.monitor(exe, 2, word)
            hits = [i for i, m in enumerate(marks) if m == 13]
            expect = [len(word)-1] if case == "close" else []
            require(hits == expect and [list(word[i]) for i in hits] == [[1,BODY]] * len(expect),
                    "different response-body stop")
            require(marks[:len(cut["watched_word"])] == prior["emissions_through_cut"],
                    "attributed other client's acceptance to blocked slot")
            trials[case] = {"watched_suffix": new["watched_suffix"], "mark_suffix": marks[len(cut["watched_word"]):],
                            "body_stop_positions_zero_based": hits, "old_word_length": len(erased)}
            if hits:
                before = word[:-1]
                require(list(map(list, before)) == erased and before[-1] == (0,0)
                        and mon.monitor(exe,2,before) == marks[:-1], "missing equal old projections")
        profiles[cpu] = trials
    require(profiles["max"] == profiles["cortex-a53"], "different native runs")
    return {"parents_sha256": PINS, "client_sha256": sha(args.client), "runner_sha256": sha(guest),
            "earlier_certificate_sha256": parent["certificate_sha256"], "native_tools_sha256": native_tools,
            "tools_sha256": parent["tools_sha256"], "strict_including_dependencies": count,
            "graph": proof, "profiles": profiles, "semantic_controls": mutants,
            "inputs_sha256": {"proof/client-body-stop-observer/" + f: sha(HERE / f)
                              for f in ("README.md", "replay.py", "driver.rs", "stop.rs")},
            "scope": {"new_site": hex(BODY), "watched_locations": len(watched), "native_phase_at_stop": 5,
                      "later_cipher_marks_for_this_invocation": 0, "discriminates_eof_from_other_io_errors": False,
                      "deployed_observer_qualified": False}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    for name in ("qemu", "lld", "clang"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--sources", type=Path, default=ROOT)
    parser.add_argument("--verus", type=Path, default=os.getenv("ZDR_VERUS"))
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not args.verus: parser.error("source scripts/env.sh or pass --verus")
    for name in ("verus", "client", "qemu", "lld", "clang"):
        setattr(args, name, Path(getattr(args, name)).resolve())
    with tempfile.TemporaryDirectory(prefix="body-stop-") as tmp:
        result = json.dumps(replay(args,Path(tmp)), indent=2, sort_keys=True) + "\n"
    if args.check:
        require(result == (HERE / "evidence.json").read_text(), "different extended observer evidence")
        print("Matched the verified body-stop observer and six native runs")
    else:
        print(result, end="")
