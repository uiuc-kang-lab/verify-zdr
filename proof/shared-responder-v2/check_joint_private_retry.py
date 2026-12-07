#!/usr/bin/env python3
"""Check independent private receipt activations in the admission-qualified application.

A refused original call retains its submitted account. Each comparison turn records
the selected private operations on the supplied socket and ledger. The original
private account and request are selected before installation.
"""
from concurrent.futures import ThreadPoolExecutor
import argparse
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

import check_joint_private_admission as parent
import stage_private_retry as retry

HERE = Path(__file__).resolve().parent
PRIOR = parent.HERE / "joint-private-admission-evidence.json"
PIN = "02e396acf557bdaa335706f40e310cec77f5bb081ad363d23e282a411c36dcec"
ADDED_BODIES = 12


def stage(work):
    record = parent.public.model.parent.parent.parent.parent.cut.receipt(PRIOR, PIN)
    left, right = parent.predecessors()
    nodes = parent.stage(work, left, right)
    trees, legacy = parent.sources(left, right, nodes)
    if (trees != record["verified_public_trees_sha256"] or legacy != record["verified_private_sources_sha256"]
            or parent.inputs(nodes) != record["dependency_closure"] or parent.counts(left, right) != record["verified"]
            or record["public_receipt_sha256"] != parent.PUBLIC_PIN or record["private_receipt_sha256"] != parent.PRIVATE_PIN):
        raise ValueError("different qualified joint application")
    retry.attach(nodes[parent.JOIN[0]][0])
    return record, left, right, nodes


def expected(record):
    counts = dict(record["verified"])
    counts[parent.JOIN[0]] += ADDED_BODIES
    return counts


def reject(work, nodes, verus):
    # Both previous controls are compiled against the new shared application.
    rejected = parent.controls(work, nodes, verus)
    cases = (
        ("discard_the_old_account_after_an_empty_private_return", "History::poll",
         "}else{\n            assert(self.pending()==old(self).pending());",
         "}else{\n            self.pending=None;\n            assert(self.pending()==old(self).pending());"),
        ("erase_earlier_comparison_turns", "Comparison::activate", "Ghost(self.history@.push(row))", "Ghost(seq![row])"),
        ("poll_the_original_account_on_every_activation", "Comparison::activate",
         "let old_value=if matches!(cmd,Schedule::Original|Schedule::Together){", "let old_value=if true{"),
    )
    root, deps = nodes[parent.JOIN[0]]
    flags = parent.public.tools.returned.parent.tools.verify_flags(verus, work / "exports", parent.JOIN[0], deps)
    for label, method, before, after in cases:
        directory = work / label
        shutil.copytree(root.parent, directory)
        source = directory / retry.ARTICLE.name
        source.write_text(parent.private.stage.once(source.read_text(), before, after))
        code, log = parent.public.tools.base.checked(
            [*flags, "--verify-only-module", "borrowed_ideal_receipt::retry_private_port", "--verify-function", method,
             directory / root.name], directory,
        )
        if (code != 1 or not re.search(r"^error: (assertion failed|(?:pre|post)condition not satisfied)\n\s*--> [^\n]*retry_private_port\.rs:", log, re.M)
                or not re.search(r"^verification results:: 0 verified, 1 errors? \(partial verification with `--verify-\*`\)$", log, re.M)
                or re.search(r"timed? ?out|rlimit|resource limit|internal error|panicked|error\[E", log, re.I)):
            raise ValueError("different private scheduling control " + label + "\n" + log)
        rejected.append(label)
    return sorted(rejected)


def evidence(left, right, nodes, counts, packages, rejected):
    result = parent.evidence(left, right, nodes, counts, packages, rejected)
    result["predecessor_sha256"] = PIN
    for path in (PRIOR, Path(__file__), *retry.INPUTS):
        result["source_sha256"]["proof/shared-responder-v2/" + path.name] = parent.sha(path)
    return result


def replay(work, gate_exports, port_exports):
    record, left, right, nodes = stage(work)
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(subprocess.check_output(["rustup", "which", "rustc"], text=True).strip())
    if parent.sha(rustc) != record["rustc_sha256"] or any(parent.sha(verus.parent / f) != d for f, d in record["tools_sha256"].items()):
        raise ValueError("different proof toolchain")
    counts = expected(record)
    if gate_exports is None:
        parent.public.tools.returned.verify(work, nodes, verus, counts)
    else:
        parent.cache(work, nodes, gate_exports, port_exports)
        parent.rebuild(work, nodes, counts, verus)
    original = parent.sources(left, right, nodes)
    with ThreadPoolExecutor(max_workers=2) as checks:
        compiler = checks.submit(parent.ordinary, work, nodes, record["ordinary_cargo_check_registry"])
        rejected = reject(work, nodes, verus)
        packages = compiler.result()
    if parent.sources(left, right, nodes) != original:
        raise ValueError("the joined source changed while checking")
    return evidence(left, right, nodes, counts, packages, rejected)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--public-exports", type=Path)
    cli.add_argument("--private-exports", type=Path)
    cli.add_argument("--work", type=Path)
    args = cli.parse_args()
    if bool(args.public_exports) != bool(args.private_exports):
        cli.error("supply both export directories to authenticate cached libraries")
    if args.work:
        args.work.mkdir()
        out = replay(args.work.resolve(), args.public_exports, args.private_exports)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            out = replay(Path(tmp), args.public_exports, args.private_exports)
    print(json.dumps(out, indent=2, sort_keys=True))
