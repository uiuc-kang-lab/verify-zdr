"""Run the new source-typed disclosure lemmas with the frozen issuer definitions."""

from pathlib import Path
import re
import subprocess
import tempfile

from projection import projection_source


def check(root, here, verus):
    previous = (root / "proof/nsm-failed-issuance/prefix.rs").read_text()
    current = (here / "disclosure.rs").read_text()
    cases = [
        ("positive", None, None),
        (
            "empty_success_vec_is_absent",
            "r.capacity == u64::MAX",
            "r.capacity == u64::MAX || r.capacity == 0",
        ),
        (
            "withhold_completed_error",
            "Some(r) => {",
            "Some(r) if r.capacity == u64::MAX => seq![grant(c)],\n        Some(r) => {",
        ),
        ("clear_poison_in_future", "observed(true,later)", "observed(false,later)"),
    ]
    results = {}
    with tempfile.TemporaryDirectory(prefix="nsm-disclose-") as tmp:
        entry = Path(tmp) / "lib.rs"
        for name, old, new in cases:
            if old and current.count(old) != 1:
                raise ValueError("ambiguous mutation " + name)
            article = current.replace(old, new) if old else current
            entry.write_text(projection_source(root, previous + "\n" + article))
            done = subprocess.run(
                [
                    verus,
                    "--no-cheating",
                    "--num-threads",
                    "1",
                    "--crate-type=lib",
                    entry,
                ],
                capture_output=True,
                text=True,
                cwd=tmp,
                timeout=90,
            )
            log = done.stdout + done.stderr
            summary = re.search(
                r"^verification results:: (\d+) verified, (\d+) errors?", log, re.M
            )
            if not summary or "warning:" in log:
                raise ValueError(name + "\n" + log)
            if old:
                if (
                    done.returncode == 0
                    or int(summary[2]) == 0
                    or not re.search(
                        "error: (assertion failed|postcondition not satisfied)", log
                    )
                ):
                    raise ValueError("unexpected control result " + name + "\n" + log)
                results[name] = "rejected at proof obligation"
            else:
                if done.returncode != 0 or int(summary[2]) != 0:
                    raise ValueError(log)
                results[name] = int(summary[1])
    return results
