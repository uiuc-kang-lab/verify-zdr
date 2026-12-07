#!/usr/bin/env python3
"""Replay the public approval test, its finite probability lower bound and the signing game."""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BOUNDARY = ROOT / "tee/boundary/src"
ARTICLE = HERE / "setup.rs"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def checked(args, work):
    run = subprocess.run(
        args,
        cwd=work,
        text=True,
        capture_output=True,
        timeout=900,
        env=os.environ | {"RUST_MIN_STACK": "67108864"},
    )
    return run.returncode, run.stdout + run.stderr


def strict(args, work):
    status, log = checked(args, work)
    m = re.search(r"^verification results:: (\d+) verified, 0 errors\s*$", log, re.M)
    if status or not m or "partial verification" in log:
        raise ValueError("incomplete verifier replay\n" + log[-2500:])
    return int(m[1])


MUTANTS = (
    ("invert_accepted_bit", "test_offer", "(true,Ghost(Trial", "(false,Ghost(Trial"),
    (
        "replace_challenge_with_peer_key",
        "test_offer",
        "nonce:*nonce,offer:offer@,epochs,archive,approval:Some",
        "nonce:a.key,offer:offer@,epochs,archive,approval:Some",
    ),
    (
        "lose_signature_or_hash",
        "accepted_needs_setup",
        "mon::Reason::Game(q)=>mon::wins::<A,N>(audit.archive,q)",
        "mon::Reason::Game(_)=>false",
    ),
    (
        "ignore_unmonitored_leaf",
        "accepted_needs_setup",
        "mon::Reason::Uncovered=>!audit.archive.leaves.contains(audit.raw.leaf)",
        "mon::Reason::Uncovered=>false",
    ),
    (
        "ignore_provisioning",
        "accepted_needs_setup",
        "mon::Reason::Provisioning(i)=>i<audit.archive.signs.len()",
        "mon::Reason::Provisioning(i)=>false && i<audit.archive.signs.len()",
    ),
    (
        "allow_no_archive_hit",
        "archive_hit_mass",
        "hit(h,t))<=h.len()*cap,",
        "hit(h,t))<=0,",
    ),
    (
        "choose_archive_after_challenge",
        "fixed_archive_mass",
        "valid::<A,N>(xs[i].0) && xs[i].0.epochs==h,",
        "valid::<A,N>(xs[i].0),",
    ),
    (
        "forget_freshness",
        "no_issuance_gap",
        "&& !matched(ideal[i].0) && !exception",
        "&& !exception",
    ),
)


def source(verus, work):
    flags = [
        verus,
        "--crate-type",
        "lib",
        "--triggers-mode",
        "silent",
        "--num-threads",
        "4",
        "--no-cheating",
    ]
    boundary = strict(
        [
            *flags,
            "--crate-name",
            "confined_boundary",
            "--compile",
            "--export",
            work / "boundary.vir",
            "--out-dir",
            work,
            BOUNDARY / "lib.rs",
        ],
        work,
    )
    options = [
        *flags,
        "--crate-name",
        "setup_test",
        "--import",
        f"confined_boundary={work}/boundary.vir",
        "--extern",
        f"confined_boundary={work}/libconfined_boundary.rlib",
        "-L",
        f"dependency={work}",
    ]
    article = strict([*options, "--compile", "--out-dir", work, ARTICLE], work)
    template = ARTICLE.read_text()
    f = work / "setup.rs"
    refused = {}
    for name, fn, before, after in MUTANTS:
        if name == "choose_archive_after_challenge":
            before = (
                "pub proof fn fixed_archive_mass"
                + template.split("pub proof fn fixed_archive_mass", 1)[1].split(
                    "    ensures", 1
                )[0]
            )
            after = before.replace(" && xs[i].0.epochs==h", "")
        if template.count(before) != 1 or before == after:
            raise ValueError("ambiguous control " + name)
        f.write_text(template.replace(before, after))
        status, log = checked([*options, f], work)
        mutation_text = f.read_text()
        starts = list(
            re.finditer(
                r"^(?:pub )?(?:open spec |proof )?fn (\w+)", mutation_text, re.M
            )
        )
        begin = next(k for k, m in enumerate(starts) if m[1] == fn)
        first = mutation_text.count("\n", 0, starts[begin].start()) + 1
        final = (
            mutation_text.count("\n", 0, starts[begin + 1].start())
            if begin + 1 < len(starts)
            else len(mutation_text.splitlines())
        )
        located = any(
            first <= int(n) <= final for n in re.findall(r"setup\.rs:(\d+):", log)
        )
        fail = re.search(
            r"^error: (postcondition not satisfied|precondition not satisfied|assertion failed)",
            log,
            re.M,
        )
        if (
            not status
            or not fail
            or not located
            or not re.search(
                r"verification results:: \d+ verified, [1-9]\d* errors?", log
            )
            or re.search(
                r"error\[E|timed? ?out|resource limit|rlimit|internal error", log, re.I
            )
        ):
            raise ValueError(
                f"no semantic counterexample for {name} in {fn}\n" + log[-2200:]
            )
        refused[name] = {"function": fn, "diagnostic": fail[1]}
    return {
        "strict_boundary": boundary,
        "strict_article": article,
        "semantic_controls": refused,
        "tools_sha256": {
            s: sha(verus.parent / s) for s in ("verus", "rust_verify", "vstd.vir", "z3")
        },
    }


def signing_game(tool, stdlib, work):
    module_file = ROOT / "proof/binding-monitor/check.py"
    spec = importlib.util.spec_from_file_location("attestation_monitor", module_file)
    monitor = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(monitor)
    monitor.signed.TOOL = tool
    monitor.signed.LIB = stdlib
    monitor.signed.OUT = monitor.signed.gate.OUT = work
    result = monitor.model()
    return {
        "joint_loss_model": result,
        "cryptoverif_sha256": sha(tool),
        "standard_library_sha256": sha(stdlib),
    }


def fixture_tests(binary):
    names = (
        "verify::tests::signed_fixture_passes_but_not_aws_root",
        "verify::tests::rejects_tamper_wrong_root_and_truncation",
        "verify::tests::historical_aws_attestation_chain_and_original_cose_signature_verify",
    )
    for name in names:
        status, log = checked([binary, "--exact", name], ROOT)
        if (
            status
            or f"test {name} ... ok" not in log
            or "1 passed; 0 failed" not in log
        ):
            raise ValueError("missing signed-document fixture: " + name)
    return {"test_binary_sha256": sha(binary), "passed": list(names)}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--verus", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/verus"
    )
    p.add_argument(
        "--cryptoverif",
        type=Path,
        default=ROOT / ".tools/formal/cryptoverif2.13/cryptoverif",
    )
    p.add_argument("--cryptoverif-library", type=Path)
    p.add_argument(
        "--nitro-lib-tests",
        type=Path,
        help="also replay three repository Nitro verifier tests",
    )
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        r = {
            "source": source(a.verus.resolve(), work),
            "game": signing_game(
                a.cryptoverif.resolve(),
                (
                    a.cryptoverif_library or a.cryptoverif.parent / "default.cvl"
                ).resolve(),
                work,
            ),
        }
        if a.nitro_lib_tests:
            r["offline_fixtures"] = fixture_tests(a.nitro_lib_tests.resolve())
    print(json.dumps(r, indent=2))
