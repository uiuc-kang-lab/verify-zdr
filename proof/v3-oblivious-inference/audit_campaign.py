"""Reserve bounded mailbox capture attempts and score independently supplied histories."""
import argparse
from collections import Counter
from contextlib import closing
import hashlib
import json
import os
from fractions import Fraction
from pathlib import Path
from secrets import SystemRandom
import sqlite3
from uuid import uuid4

from prefix_distance import atom_audit, batch_audit, group_audit, prefix_audit, probe_caps, probe_menu, reject_number, ticket_audit, unique


def parse(data):
    return json.loads(data, object_pairs_hook=unique, parse_float=reject_number, parse_constant=reject_number)


def score(plan, samples):
    if "batch_alpha" in plan:
        return batch_audit(plan, samples)
    if "prefixes" in plan:
        return prefix_audit(plan, samples)
    if "tickets" in plan:
        return ticket_audit(plan, samples)
    return (group_audit if "bands" in plan else atom_audit)(plan, samples)


def sync_directory(path):
    fd = os.open(path, os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def empty_samples(plan):
    if "batch_alpha" in plan:
        return {side: [None]*plan[side]["planned"] for side in ("left", "right")}
    return {side: dict(attempts_upper=plan[side]["planned"], retained=[]) for side in ("left", "right")}


def initialize(directory, plan, *, shuffle_first_probes=False):
    if not isinstance(plan, dict) or any(not isinstance(plan.get(side), dict) or
            type(plan[side].get("planned")) is not int for side in ("left", "right")):
        raise ValueError("both campaign arms need a fixed planned budget")
    score(plan, empty_samples(plan))
    if shuffle_first_probes:
        if "batch_alpha" not in plan or "first_probes" not in plan["left"]:
            raise ValueError("shuffling requires a first-probe batch design")
        rng = SystemRandom()
        plan = dict(plan)
        for side in ("left", "right"):
            arm = plan[side]
            caps = probe_caps(arm, probe_menu(plan))
            assigned = []
            for start in range(0, arm["planned"], arm["batch_size"]):
                batch = arm["first_probes"][start:start+arm["batch_size"]]
                if caps:
                    counts = Counter(json.dumps(q, sort_keys=True, separators=(",", ":"), allow_nan=False)
                                     for q in batch)
                    for key, bounds in caps.items():
                        if min(bounds[start:start+len(batch)]) < Fraction(counts[key], len(batch)):
                            raise ValueError("slot cap is below the uniform shuffle inclusion probability")
                rng.shuffle(batch)
                assigned.extend(batch)
            plan[side] = dict(arm, first_probes=assigned)
    directory.mkdir(mode=0o700)
    with closing(sqlite3.connect(directory/"campaign.db")) as db, db:
        db.execute("PRAGMA synchronous=EXTRA")
        db.execute("BEGIN IMMEDIATE")
        db.execute("CREATE TABLE campaign (id TEXT PRIMARY KEY, plan TEXT NOT NULL)")
        db.execute("INSERT INTO campaign VALUES (?, ?)", (uuid4().hex, json.dumps(plan, allow_nan=False)))
        db.execute("""CREATE TABLE attempts (
            arm TEXT NOT NULL, slot INTEGER NOT NULL, folder TEXT NOT NULL UNIQUE,
            PRIMARY KEY (arm, slot))""")
    sync_directory(directory)
    sync_directory(directory.parent)


def connect(directory, mode):
    return sqlite3.connect((directory/"campaign.db").resolve().as_uri()+"?mode="+mode, uri=True)


def reserve(directory, role, folder, *, candidate_profile=None):
    side = {"genuine": "left", "cover": "right"}.get(role)
    if side is None:
        raise ValueError("campaign requires an explicit genuine or cover role")
    with closing(connect(directory, "rw")) as db, db:
        db.execute("PRAGMA synchronous=EXTRA")
        db.execute("BEGIN IMMEDIATE")
        campaign, raw = db.execute("SELECT id, plan FROM campaign").fetchone()
        budget = parse(raw)[side]["planned"]
        slot, = db.execute("SELECT COALESCE(MAX(slot), 0) + 1 FROM attempts WHERE arm=?", (side,)).fetchone()
        if slot > budget:
            raise ValueError(f"{side} launch budget exhausted")
        path = str(folder.resolve())
        if candidate_profile is not None:
            if os.path.lexists(folder):
                raise ValueError("candidate campaign requires a fresh output path")
            # Existing campaign databases gain candidate metadata on first use.
            db.execute("""CREATE TABLE IF NOT EXISTS candidate_attempts
                          (folder TEXT PRIMARY KEY, profile TEXT NOT NULL, binding TEXT)""")
            db.execute("INSERT INTO candidate_attempts(folder,profile) VALUES (?, ?)", (path, candidate_profile))
        db.execute("INSERT INTO attempts VALUES (?, ?, ?)", (side, slot, path))
    return f"{campaign}/{side}/{slot}"


def candidate_binding(folder):
    files = ("result.json", "session/summary.json", "session/public-frames.bin")
    return json.dumps({name: hashlib.sha256((folder/name).read_bytes()).hexdigest() for name in files},
                      sort_keys=True)


def complete_candidate(directory, folder, reservation):
    binding = candidate_binding(folder)
    with closing(connect(directory, "rw")) as db, db:
        db.execute("PRAGMA synchronous=EXTRA")
        db.execute("BEGIN IMMEDIATE")
        changed = db.execute("""UPDATE candidate_attempts SET binding=? WHERE folder=? AND binding IS NULL
            AND EXISTS (SELECT 1 FROM attempts CROSS JOIN campaign WHERE attempts.folder=candidate_attempts.folder
                        AND campaign.id || '/' || attempts.arm || '/' || attempts.slot=?)""",
                             (binding, str(folder.resolve()), reservation)).rowcount
        if changed != 1:
            raise ValueError("candidate completion differs from pending reservation")


def attempt_id(directory, folder, *, candidate_role=None, candidate_profile=None, require_completion=False):
    with closing(connect(directory, "ro")) as db:
        row = db.execute("""SELECT campaign.id, attempts.arm, attempts.slot FROM attempts CROSS JOIN campaign
                            WHERE folder=?""", (str(folder.resolve()),)).fetchone()
        if row is None:
            raise ValueError("no reservation for this output path")
        if candidate_profile is not None or candidate_role is not None or require_completion:
            side = {"genuine": "left", "cover": "right"}.get(candidate_role)
            if side != row[1] or candidate_profile is None:
                raise ValueError("candidate campaign role or profile differs")
            table = db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='candidate_attempts'").fetchone()
            recorded = table and db.execute("SELECT profile,binding FROM candidate_attempts WHERE folder=?",
                                            (str(folder.resolve()),)).fetchone()
            if recorded is None or recorded[0] != candidate_profile:
                raise ValueError("different or missing candidate campaign profile")
            if require_completion and (recorded[1] is None or recorded[1] != candidate_binding(folder)):
                raise ValueError("missing or different candidate campaign completion")
        return f"{row[0]}/{row[1]}/{row[2]}"


def assigned_probe(directory, folder):
    with closing(connect(directory, "ro")) as db:
        row = db.execute("""SELECT plan, arm, slot FROM attempts CROSS JOIN campaign
                            WHERE folder=?""", (str(folder.resolve()),)).fetchone()
    if row is None:
        raise ValueError("no reservation for this output path")
    plan, side, slot = row
    arm = parse(plan)[side]
    if "first_probes" not in arm:
        raise ValueError("no first probe assigned by this campaign")
    return arm["first_probes"][slot-1]


def evaluate(directory, histories):
    if not isinstance(histories, dict):
        raise ValueError("expected an object mapping attempt identifiers to certified histories")
    with closing(connect(directory, "ro")) as db:
        db.execute("BEGIN")
        campaign, raw = db.execute("SELECT id, plan FROM campaign").fetchone()
        plan = parse(raw)
        samples = empty_samples(plan)
        reservations = {"left": 0, "right": 0}
        matched = 0
        for side, slot in db.execute("SELECT arm, slot FROM attempts ORDER BY arm, slot"):
            reservations[side] += 1
            key = f"{campaign}/{side}/{slot}"
            if key in histories:
                if "batch_alpha" in plan:
                    samples[side][slot-1] = histories[key]
                else:
                    samples[side]["retained"].append(dict(attempt_id=key, history=histories[key]))
                matched += 1
        if matched != len(histories):
            raise ValueError("history belongs to an unknown attempt or different campaign")
    result = score(plan, samples)
    for side, count in reservations.items():
        result[side]["reserved_slots"] = count
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest="command", required=True)
    init = commands.add_parser("init")
    init.add_argument("directory", type=Path)
    init.add_argument("plan", type=Path)
    init.add_argument("--shuffle-first-probes", action="store_true")
    probe = commands.add_parser("probe")
    probe.add_argument("directory", type=Path)
    probe.add_argument("folder", type=Path)
    lookup = commands.add_parser("id")
    lookup.add_argument("directory", type=Path)
    lookup.add_argument("folder", type=Path)
    report = commands.add_parser("score")
    report.add_argument("directory", type=Path)
    report.add_argument("histories", type=Path)
    args = cli.parse_args()
    if args.command == "init":
        initialize(args.directory, parse(args.plan.read_bytes()), shuffle_first_probes=args.shuffle_first_probes)
    elif args.command == "probe":
        print(json.dumps(assigned_probe(args.directory, args.folder)))
    elif args.command == "id":
        print(attempt_id(args.directory, args.folder))
    else:
        print(json.dumps(evaluate(args.directory, parse(args.histories.read_bytes())), indent=2))
