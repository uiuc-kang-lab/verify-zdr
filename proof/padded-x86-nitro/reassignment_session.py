"""Replay the two capacity observations and check the conditional custody theorem."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import replay_session as session

HERE = session.HERE
CUSTODY = HERE.parent / "stopped-enclave-epoch-custody/custody.rs"
SIZES = {"2048": 262, "1048576": 4}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def formal(work):
    # Include the exact definitions and transitive proof dependencies of permanent release.
    custody = CUSTODY.read_text()
    prefix = custody.split("proof fn paired_ticket(")[0]
    release = custody[custody.index("proof fn permanently_released("):custody.index("// Inner is waitpid")]
    article = (HERE / "reassignment.rs").read_text()
    path = work / "capacity.rs"

    def run(body):
        path.write_text(prefix + release + body + "}\nfn main() {}\n")
        return subprocess.run([os.environ["ZDR_VERUS"], "--no-cheating", "--num-threads", "1",
                               "--triggers-mode", "silent", path], cwd=work, capture_output=True, text=True)

    result = run(article)
    check(result.returncode == 0, result.stderr)
    count = int(re.search(r"(\d+) verified, 0 errors", result.stdout)[1])
    controls = {"omit_churn": ("+old_pool.difference(first).len()+churn,", "+old_pool.difference(first).len(),"),
                "omit_release": ("&& !rows[old_key(b,domain,generation)].held", "")}
    for name, (old, new) in controls.items():
        check(article.count(old) == 1, name)
        rejected = run(article.replace(old, new))
        check(rejected.returncode != 0 and re.search(
            "postcondition not satisfied|precondition not satisfied|assertion failed", rejected.stderr), name)
    return {"verified": count, "rejected_controls": sorted(controls)}


def observe(directory):
    run = json.loads((directory / "result.json").read_bytes())
    launch = run["launch"]
    term = run["termination"]
    cleanup, _ = json.JSONDecoder().raw_decode((directory / "cleanup.log").read_text())
    check(cleanup["Terminated"] is True and cleanup["EnclaveID"] == term["identity"] == launch["EnclaveID"]
          and cleanup["EnclaveName"] == launch["EnclaveName"], "termination identity")
    check(run["state_after_request"] == run["running"] and launch["MemoryMiB"] == run["requested_mib"] == 4620,
          "observed service allocation")
    samples = term["samples"]
    ordered = [run["prelaunch"], run["running_pool"], *samples, run["after_list"]]
    previous = 0
    for row in ordered:
        check(type(row["start"]) is int and type(row["end"]) is int
              and previous <= row["start"] <= row["end"], "counter sample ordering")
        previous = row["end"]
        check(row["counts"].keys() == SIZES.keys(), "pool coverage")
        for size, total in SIZES.items():
            nr, free = row["counts"][size]
            check(type(nr) is int and nr == total and type(free) is int and 0 <= free <= nr, "pool counters")

    def free_counts(row):
        return [row["counts"][size][1] for size in SIZES]

    full = list(SIZES.values())
    check(len(samples) >= 3 and free_counts(ordered[0]) == free_counts(samples[-1]) == free_counts(ordered[-1]) == full
          and free_counts(ordered[1]) == free_counts(samples[0]) == [0, 0], "allocation and release observations")
    begin, returned = term["begin"], term["observed_return"]
    check(samples[0]["end"] <= begin <= samples[1]["start"]
          and samples[-2]["end"] <= returned <= samples[-1]["start"], "termination bracket")
    first_full = next(row for row in samples if free_counts(row) == full)
    return {"first_sample_ns": ordered[0]["start"], "last_sample_ns": previous, "termination_samples": len(samples),
            "first_full_read_end_from_termination_start_ns": first_full["end"] - begin,
            "observed_return_from_termination_start_ns": returned - begin}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("verifier", type=Path)
    cli.add_argument("pin")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        theorem = formal(work)
        observer = session.observer(work)
        rows = []
        keys = []
        challenges = []
        for name in ("capacity-first", "capacity-second"):
            directory = HERE / name
            seen = observe(directory)
            signed = session.replay(work, args.verifier, args.pin, observer, directory)
            keys.append(session.modules.launch_key(signed["module_id"], True))
            challenges.append(session.returns.frames((directory / "public-frames.bin").read_bytes())[0]["wire_hex"])
            rows.append(dict(name=name, counters=seen, session=signed))
        check(keys[0][0] == keys[1][0] and keys[0][1] != keys[1][1] and challenges[0] != challenges[1],
              "distinct challenges and launches on one parent")
        check(rows[0]["counters"]["last_sample_ns"] <= rows[1]["counters"]["first_sample_ns"], "inter-launch order")
        sources = [Path(__file__), CUSTODY, HERE / "reassignment_capture.py", HERE / "reassignment.rs",
                   HERE / "host_capture.py", HERE / "shutdown_capture.py", HERE / "replay_session.py"]
        print(json.dumps(dict(theorem=theorem, trials=rows, pool_pages=SIZES,
                              source_sha256={p.name: session.sha(p.read_bytes()) for p in sources}),
                         sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
