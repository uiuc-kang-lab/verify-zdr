#!/usr/bin/env python3
"""Replay positive-mass writer enrollment with one common wide rank."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from stage_enrollment import HERE, GEN, GEN_PIN, RANK, RANK_PIN, load, require, sha, stage

FILES = ("README.md", "check.py", "enrollment.rs", "stage_enrollment.py", "vectors.rs")
CONTROLS = (
    ("truncate_high_bits", "enrollment", "new", "total_rank::rank(draw,table.total)",
     "total_rank::rank(draw as u32 as u128,table.total)"),
    ("replace_writer_rank", "enrollment", "prepare", "route,dest,self.value)", "route,dest,0)"),
    ("change_observer_rank", "enrollment", "observe", "book,prior,rule,self.value,bits)", "book,prior,rule,0,bits)"),
    ("refuse_before_noise", "enrollment", "receive", "    cfg.receive(p,g,first)",
     "    if first.is_empty(){ return Start::NoRank; } cfg.receive(p,g,first)"),
    ("wrong_initial_child", "generated_commit", "receive", "w.location()==(0usize,self.context().2.total,",
     "w.location()==(1usize,self.context().2.total,"),
    ("claim_zero_rounding", "enrollment", "one_draw", "<=t*actual-n*uniform<=j*(t-j)", "<=t*actual-n*uniform<=0"),
)


def direct(root, rank_dir):
    require(sha(root/GEN) == GEN_PIN and sha(rank_dir/"evidence.json") == RANK_PIN, "changed direct receipt")
    a = json.loads((root/GEN).read_bytes())
    b = json.loads((rank_dir/"evidence.json").read_bytes())
    for kind in ("images", "game_sha256", "tools_sha256"):
        require(a[kind] == b[kind], "inconsistent parent "+kind)
    for rel, expected in a["inputs_sha256"].items():
        require(sha(root/rel) == expected, "different generated-flight input "+rel)
    for rel, expected in b["inputs_sha256"].items():
        require(sha(rank_dir/Path(rel).name) == expected, "different public-rank input "+rel)
    return a, b


def verify(arguments, work):
    return subprocess.run(arguments, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=700)


def controls(entry, flags):
    log = {}
    for name, module, method, a, b in CONTROLS:
        f = entry.with_name("this_emit.rs" if module == "generated_commit" else "total_enrollment.rs")
        old = f.read_text()
        require(old.count(a) == 1, "mutation anchor "+name)
        f.write_text(old.replace(a, b))
        try:
            p = verify([*flags, "--verify-only-module", module,
                       "--verify-function", "*"+method, entry], entry.parent)
        finally:
            f.write_text(old)
        diag = re.search(
            r"^error: (assertion failed|(?:precondition|postcondition) not satisfied)", p.stdout, re.M)
        require(p.returncode and diag and f.name+":" in p.stdout and
                re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", p.stdout) and
                not re.search(r"error\[E|timed out|resource limit|internal error|no function", p.stdout, re.I),
                name+"\n"+p.stdout)
        log[name] = dict(function=module+"::"+method, diagnostic=diag[1])
        print("rejected", name, file=sys.stderr, flush=True)
    return log


def runtime(root, work, entry, v, gen):
    samples = load("original_generated_flight_vectors", (root/GEN).with_name("samples.py"))
    text = (root/GEN).with_name("vectors.rs").read_text()
    require(text.count("fn main(){") == 1, "ambiguous native fixture entry")
    overlay = work/"combined_vectors"
    overlay.mkdir()
    combined = text.replace("fn main(){", "fn reference_fixture(){")+"\n"+(HERE/"vectors.rs").read_text()
    (overlay/"vectors.rs").write_text(combined)
    samples.HERE = overlay
    actual = []
    run = samples.run

    def collect(args, cwd):
        s = run(args, cwd)
        if Path(args[0]).name == "generated-flight":
            actual.append(dict(line.split() for line in s.splitlines()))
        return s
    samples.run = collect
    tcp = json.loads((root/"proof/committed-tcp-reader/evidence.json").read_bytes())
    native = samples.runtime(root, entry, work, v, tcp)
    require(native == gen["runtime"] and len(actual) == 4, "parent native-source replay differed")

    masses = [1, 3, 17, 2**31, 2**31+1, 2**32-1]
    draws = [0, 1, 2, 3, 2**32-1, 2**32, 2**96+2, 2**128-1]
    expected = []
    refused = 0
    for t in masses:
        for x in draws:
            for flip in (False, True):
                k = (t-1-x % t) if flip else x % t
                expected.append(1 if k < t//3 else 2 if k < 2*(t//3) else 4)
                refused += int((x % (2**32)) >= ((2**32)//t)*t)
    for row in actual:
        require(bytes.fromhex(row["widths"]) == bytes(expected) and int(row["original_refusals"]) == refused,
                "different rank branch, packet group or old rejection")
    return dict(masses=masses, draws=[str(x) for x in draws], pairings=4, per_pair=len(expected),
                group_histogram={str(n): expected.count(n) for n in (1, 2, 4)}, old_u32_refusals_per_pair=refused,
                positive_u128_refusals=0, zero_stopped_bad_first_and_no_rank=True, retains_prior=True,
                all_consumed_slices_checked=True, archive_identities=native["identities"], native_reexecution=False)


def finish(root, rank_dir, entry, gen, rank, count, rt, neg):
    return dict(schema="total-responder-enrollment-v1", source_revision="5ca03e946168beade9ad06aa389fb75a768bcad5",
                parents_sha256={GEN: GEN_PIN, RANK: RANK_PIN}, inputs_sha256={"proof/total-responder-enrollment/"+n: sha(HERE/n) for n in FILES},
                images=gen["images"], game_sha256=gen["game_sha256"], tools_sha256=gen["tools_sha256"],
                source_writer=gen["staged_sha256"]["this_emit.rs"], staged_writer=sha(
                    entry.with_name("this_emit.rs")),
                staged_rank=sha(entry.with_name("wide_rank.rs")), staged_entry=sha(entry), strict_join=count,
                strict_parent_application=rank["strict_application"], semantic_controls=neg, runtime=rt,
                scope=dict(install="enrollment::install", writer="enrollment::Ticket::prepare",
                           observer="enrollment::Ticket::observe", receive="enrollment::receive",
                           positive_rank_refusal=False, zero_priority=["Stopped", "NoFlight", "NoRank"],
                           same_public_driver=True, same_residue=True, changes_executable_parent=False,
                           rank_draw_bits=128, mass_bits=32, single_joint_statistical_cost="j*(T-j)/(T*2^128)",
                           public_draw_exposed_independently=False, requires_key_session_and_schedule_coupling=True,
                           production_entropy=None, deployment_probability=None))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sources", type=Path, default=HERE.parents[1])
    p.add_argument("--rank-dir", type=Path,
                   help="optional standalone checkout of the frozen public-rank article")
    p.add_argument("--verus", type=Path, default=os.getenv("ZDR_VERUS"))
    p.add_argument("--check", action="store_true")
    a = p.parse_args()
    if a.verus is None:
        p.error("source scripts/env.sh or pass --verus")
    root = a.sources.resolve()
    rd = (a.rank_dir or (root/RANK).parent).resolve()
    gen, rank = direct(root, rd)
    with tempfile.TemporaryDirectory(prefix="total-responder-") as tmp:
        work = Path(tmp)
        entry, flags = stage(root, work, a.verus.resolve(), rd)
        r = verify([*flags, "--no-cheating", "--compile", entry], work)
        count = re.search(r"^verification results:: (\d+) verified, 0 errors$", r.stdout, re.M)
        require(r.returncode == 0 and count and "partial verification" not in r.stdout, r.stdout)
        rt = runtime(root, work, entry, a.verus.resolve(), gen)
        neg = controls(entry, flags)
        evidence = finish(root, rd, entry, gen, rank, int(count[1]), rt, neg)
    data = (json.dumps(evidence, sort_keys=True, indent=2)+"\n").encode()
    if a.check:
        require(data == (HERE/"evidence.json").read_bytes(), "receipt differs")
        print("Verified", sha(HERE/"evidence.json"))
    else:
        (HERE/"evidence.json").write_bytes(data)


if __name__ == "__main__":
    main()
