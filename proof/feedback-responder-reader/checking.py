"""Check the combined source crate and independent archived read-count comparisons."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from stage_feedback import ENROLL, TCP, PINS, HERE, load, require, sha, stage

OWN = ("README.md", "reader.rs", "comparison.rs", "checking.py", "stage_feedback.py", "vectors.rs")
CONTROLS = (
    ("ignore_last_return_byte", "reader", "decide", "prev[prev.len()-1]==self.marker", "prev[0]==self.marker"),
    ("reverse_write_feedback", "reader", "write",
     "&mut self.lane,g,choice.flip,Ghost(l)", "&mut self.lane,g,!choice.flip,Ghost(l)"),
    ("publish_after_stop", "reader", "next",
     "if g.done(){return Reply::Stopped;}", "if false{return Reply::Stopped;}"),
    ("idle_becomes_eof", "reader", "next",
     "if !self.shut{return Reply::Pending;}", "if !self.shut{return Reply::Eof;}"),
    ("drop_short_read_cap", "reader", "next",
     "let q=if need<choice.cap as usize{need}else{choice.cap as usize};", "let q=need;"),
    ("lose_issued_read_on_enqueue", "reader", "write", "self.upto+=n;", "self.upto+=n;self.pending=0;"),
    ("waive_different_lengths", "comparison", "lengths",
     "if a.len()!=b.len(){Some(Cause::Label)}", "if a.len()!=b.len(){None}"),
    ("waive_missing_source_return", "comparison", "against", "d.is_none()==(old(g).state().done() || actual==model)",
     "d.is_none()==(old(g).state().done() || actual.is_none() || actual==model)"),
)


def verify(args, cwd):
    return subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=700)


def controls(entry, flags):
    rejected = {}
    for name, part, method, a, b in CONTROLS:
        path = entry.with_name("feedback_"+part+".rs")
        original = path.read_text()
        require(original.count(a) == 1, "changed mutation anchor "+name)
        path.write_text(original.replace(a, b))
        try:
            r = verify([*flags, "--verify-only-module", "feedback_"+part,
                       "--verify-function", "*"+method, entry], entry.parent)
        finally:
            path.write_text(original)
        err = re.search(r"^error: (assertion failed|(?:precondition|postcondition) not satisfied)", r.stdout, re.M)
        require(r.returncode and err and path.name+":" in r.stdout and
                re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", r.stdout) and
                not re.search(r"error\[E|no function|timed out|resource limit|internal error", r.stdout, re.I), name+"\n"+r.stdout)
        rejected[name] = dict(method="feedback_"+part+"::"+method, diagnostic=err[1])
        print("rejected", name, file=sys.stderr, flush=True)
    return rejected


def runtime(root, work, entry, verus):
    folder = root/"proof/generated-responder-commit"
    samples = load("source_flight_feedback_samples", folder/"samples.py")
    production = (folder/"vectors.rs").read_text()
    parent = (root/ENROLL).with_name("vectors.rs").read_text()
    require(production.count("fn main(){") == 1 and parent.count("fn main(){") == 1, "changed executable entry")
    fixture = work/"fixture_overlay"
    fixture.mkdir(exist_ok=True)
    fixture.joinpath("vectors.rs").write_text(production.replace("fn main(){", "fn reference_fixture(){")+"\n" +
                                              parent.replace("fn main(){", "fn rank_fixture(){")+"\n"+(HERE/"vectors.rs").read_text())
    samples.HERE = fixture
    actual = []
    run = samples.run

    def collect(args, cwd):
        text = run(args, cwd)
        if Path(args[0]).name == "generated-flight":
            actual.append(dict(line.split() for line in text.splitlines()))
        return text
    samples.run = collect
    tcp = json.loads((root/TCP).read_bytes())
    generated = samples.runtime(root, entry, work, verus, tcp)
    require(generated == json.loads((folder/"evidence.json").read_bytes())
            ["runtime"], "different source flight")

    def dig(b): return hashlib.sha256(b).hexdigest()
    totals = Counter()
    for row, (label, dest) in zip(actual, (("A", 1), ("A", 3), ("B", 1), ("B", 3)), strict=True):
        full = bytes.fromhex(row["returned"])
        require(dig(full) == tcp["observations"]["identities"][label]["second"], "different native identity")
        matrix = row["recv_matrix"].split("|")
        require(len(matrix) == 53, "missing cutoff")
        for k, line in enumerate(matrix):
            native = tcp["observations"]["half_closed_pairs"][str(k if label == "A" else 52-k)][label]
            native_counts = native["recvfrom"]
            combined = b""
            parsed = []
            for token in line.split(","):
                want, n, data = token.split(":")
                part = bytes.fromhex(data) if data != "-" else b""
                require(len(part) == int(n) and part == full[len(combined):len(
                    combined)+len(part)], "returned wrong published slice")
                combined += part
                parsed.append([int(want), int(n)])
            require(parsed == native_counts and native["prequeued"] == k and dig(combined) == native["peek_sha256"],
                    "different native demands, positive returns, EOF, or peeked prefix")
            require((parsed[-1][1] == 0) == (k < 52), "unsubstantiated end")
            totals["traces"] += 2
            totals["positive_reads"] += 2*sum(n > 0 for _, n in parsed)
            totals["eof"] += 2*int(k < 52)
            totals["prior_pending"] += 1
        stagger = tcp["observations"]["staggered_pair"]
        initial = stagger[label]["prequeued"]
        values = []
        pending = []
        data = b""
        for token in row["stagger_"+str(initial)].split(","):
            a, b, c = token.split(":")
            if a == "pending":
                pending.append([int(b), int(c)])
            else:
                values.append([int(a), int(b)])
                part = bytes.fromhex(c)
                require(len(part) == int(b), "staggered return width changed")
                data += part
        require(values == stagger[label]["recvfrom"] and data == full and
                pending == [x for name, x in stagger["pending"] if name == label] and
                dig(data[:initial]) == stagger[label]["peek_sha256"], "different archived pending or resumed reads")
        for key, j, k, same in (("match_body", 2, 2, True), ("schedule_mismatch", 2, 3, False), ("payload_mismatch", 2, 2, False)):
            s, t, a, b = row[key].split(":")
            require((int(s), int(t)) == (j, k) and (a == b) == same and bytes.fromhex(a) == full[4:4+j],
                    "feedback branches did not produce the expected label/payload classification")
            if key == "schedule_mismatch":
                require(bytes.fromhex(b) == full[4:4+k], "unexpected body in length mismatch")
    return dict(**totals, identities=generated["identities"], destinations=[1, 3], cutoffs=53,
                write_schedules=["one_commit", "pending_then_split"], mixed_positive_counts=[[2, 2], [2, 3], [2, 2]],
                mixed_class=["matched", "label", "payload"], blocked_choice_survives_feedback=True, stopped_tail_suppressed=True,
                staggered_owner_projections=4, staggered_pending_by_identity={"A": [[2, 2], [2, 2]], "B": [[17, 35]]},
                native_reexecution=False)


def finish(root, entry, count, rt, neg):
    parent = json.loads((root/ENROLL).read_bytes())
    tcp = json.loads((root/TCP).read_bytes())
    require(tcp["images"] == parent["images"], "different profiles")
    return dict(schema="feedback-responder-reader-v1", source_revision="048e874428a9d8424bfb184965fc9a8fe09a48aa", parents_sha256=PINS,
                inputs_sha256={"proof/feedback-responder-reader/"+k: sha(HERE/k) for k in OWN},
                images=parent["images"], game_sha256=parent["game_sha256"], tools_sha256=parent["tools_sha256"],
                strict_parent=parent["strict_join"], strict_join=count, staged_entry_sha256=sha(entry),
                staged_sha256={n: sha(entry.with_name(n)) for n in ("this_emit.rs", "this_generate.rs", "total_enrollment.rs",
                                                                    "wide_rank.rs", "current_drive.rs", "bounded.rs", "reader_physical.rs", "reader_compare.rs", "feedback_reader.rs", "feedback_comparison.rs")},
                runtime=rt, semantic_controls=neg,
                scope=dict(enrolled="enrollment::receive", read="feedback_reader::Session::next", generation="generated_commit::Writer::tick",
                           gate="ring_driver::Retained", peer_window="feedback_comparison::against", pair="feedback_comparison::pair",
                           native_source="physical_schedule::recovered", loss="schedule_loss::unit", max_owner_returns_per_window=1,
                           hidden_notice_stop=False, idle_is_eof=False, read_cap_uses_returned_history=True,
                           maximum_read_required_of_native=False, aligned_window_law_required=True, prior_handshake_chronology_matched_by_archive=False,
                           fresh_reference_key_law=None, deployment_probability=None, whole_simulator_time=None))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sources", type=Path, default=HERE.parents[1])
    p.add_argument("--verus", type=Path, default=os.getenv("ZDR_VERUS"))
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    if args.verus is None:
        p.error("source scripts/env.sh or pass --verus")
    root = args.sources.resolve()
    v = args.verus.resolve()
    with tempfile.TemporaryDirectory(prefix="feedback-reader-") as tmp:
        w = Path(tmp)
        _, entry, flags = stage(root, w, v)
        r = verify([*flags, "--no-cheating", "--compile", entry], w)
        good = re.search(r"^verification results:: (\d+) verified, 0 errors$", r.stdout, re.M)
        require(r.returncode == 0 and good and "partial verification" not in r.stdout, r.stdout)
        evidence = finish(root, entry, int(good[1]), runtime(root, w, entry, v), controls(entry, flags))
    contents = (json.dumps(evidence, sort_keys=True, indent=2)+"\n").encode()
    if args.check:
        require((HERE/"evidence.json").read_bytes() == contents, "receipt differs")
        print("Verified", sha(HERE/"evidence.json"))
    else:
        (HERE/"evidence.json").write_bytes(contents)


if __name__ == "__main__":
    main()
