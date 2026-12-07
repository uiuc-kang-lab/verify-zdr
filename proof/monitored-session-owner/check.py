#!/usr/bin/env python3
"""Check monitored P-384 occurrences and ownership on the source decision snapshot."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CALLBACK = HERE.parent / "monitored-signing-callback"
RUNNER = HERE.parent / "offer-qualification/check.py"
MODULE = "monitored_session_owner"
PINS = {
    "proof/monitored-signing-callback/evidence.json": "3b17dd7d0c9a9e7c34da0d69d84e2633ef49e2a36fb77c914ba6f5c2dadf4198",
    "proof/signing-key-identity/evidence.json": "3b7b724437399c4e5ffeb01e5e910f753f7c5e315a088d9c6cb65587447e01b3",
    "proof/receipt-owner-signing/evidence.json": "924a728a123f3670749a7f3eebc414be42ca7848bb2db6ee6053a096e7e14952",
}


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def stage(work):
    for name, value in PINS.items():
        file = ROOT / name
        if sha(file) != value:
            raise ValueError("different parent " + name)
        evidence = json.loads(file.read_bytes())
        for path, pin in (
            evidence.get("inputs_sha256", {}) | evidence.get("parents_sha256", {})
        ).items():
            if sha(ROOT / path) != pin:
                raise ValueError("different source " + path)
    lib = runpy.run_path(str(CALLBACK / "stage.py"))["stage"](work)
    parent = json.loads((CALLBACK / "evidence.json").read_bytes())
    for name, pin in parent["staged_modules_sha256"].items():
        if sha(lib.parent / name) != pin:
            raise ValueError("different monitored source " + name)
    return extend(lib)


def extend(lib):
    """Append the two checked modules to a compatible monitored client crate."""
    for module in (MODULE, "monitored_owner_approval"):
        if (
            lib.with_name(module + ".rs").exists()
            or ("mod " + module + ";") in lib.read_text()
        ):
            raise ValueError("conflicting owner registration " + module)
    shutil.copyfile(HERE / "owner.rs", lib.with_name(MODULE + ".rs"))
    with lib.open("a") as f:
        f.write("\n#[cfg(verus_keep_ghost)]\npub mod " + MODULE + ";\n")
    shutil.copyfile(HERE / "approval.rs", lib.with_name("monitored_owner_approval.rs"))
    with lib.open("a") as f:
        f.write("pub mod monitored_owner_approval;\n")
    return lib


CONTROLS = (
    (
        "discard prior equal verification occurrences",
        "repeated",
        "Seq::new(n,|j:int| ord::position(t,base+j))",
        "Seq::new(n,|j:int| ord::position(t,j))",
    ),
    (
        "substitute the first raw check for a later check",
        "located",
        "registry::Event::Verify(log[ord::rank(t,i)-base].check)",
        "registry::Event::Verify(log[0].check)",
    ),
    (
        "lose correspondence to the authority verification stream",
        "located",
        "port::verifications(observed(a,at)) == port::verifications(p.trace())",
        "true",
    ),
    (
        "erase contemporaneous notes in reconstructed rows",
        "preserves",
        "log[ord::rank(t,i)-base].check),..r}",
        "log[ord::rank(t,i)-base].check),note:None,..r}",
    ),
    (
        "discard a genuine registry alarm",
        "issuer_owner",
        "||| law::monitored(t).missing",
        "||| false",
    ),
)


def run(verus, work):
    lib = stage(work)
    parent = json.loads((CALLBACK / "evidence.json").read_bytes())
    for name, digest in parent["tools_sha256"].items():
        if sha(verus.parent / name) != digest:
            raise ValueError("different tool " + name)
    tools = runpy.run_path(str(RUNNER))
    binding = runpy.run_path(str(CALLBACK / "binding.py"))
    same = binding["check"](lib)
    if same != parent["source_binding_sha256"]:
        raise ValueError("changed source client or monitored adapter")
    code = lib.with_name("monitored_owner_approval.rs").read_text()
    expected = "{ let out=client::approve_monitored(primitives,expected,nonce,encoded,first,log,time,port);out }"
    wrapper = {}
    binding["compare"](
        "monitored_owner_approval::approve",
        binding["tokens"](expected),
        binding["erase"](binding["body"](code, "approve")),
        wrapper,
    )
    flags = [
        verus,
        "--crate-type",
        "lib",
        "--num-threads",
        "1",
        "--rlimit",
        "60",
        "--triggers-mode",
        "silent",
    ]
    count = tools["strict"]([*flags, "--no-cheating", lib], work)
    file = lib.with_name(MODULE + ".rs")
    source = file.read_text()
    controls = {}
    for label, fn, old, new in CONTROLS:
        file.write_text(tools["once"](source, old, new))
        try:
            status, log = tools["capture"](
                [
                    *flags,
                    "--verify-only-module",
                    MODULE,
                    "--verify-function",
                    "*" + fn,
                    lib,
                ],
                work,
                ok=False,
            )
        finally:
            file.write_text(source)
        if (
            not status
            or not re.search(
                r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)",
                log,
                re.M,
            )
            or MODULE + ".rs:" not in log
            or re.search("rlimit|timed out|timeout|error\\[E", log, re.I)
            or not re.search(
                r"verification results:: \d+ verified, [1-9]\d* errors?", log
            )
        ):
            raise ValueError("unexpected semantic control " + label + "\n" + log)
        controls[label] = fn
    files = [
        *sorted(p for p in HERE.iterdir() if p.suffix in {".md", ".rs", ".py"}),
        RUNNER,
        CALLBACK / "stage.py",
        CALLBACK / "binding.py",
        CALLBACK / "positions.rs",
        CALLBACK / "wrapper.rs",
        HERE.parent / "receipt-owner-signing/owner.rs",
        HERE.parent / "signing-key-identity/signing_key_identity.rs",
    ]
    return dict(
        schema=1,
        parents_sha256=PINS,
        tools_sha256=parent["tools_sha256"],
        strict_verus_obligations=count,
        inputs_sha256={str(p.relative_to(ROOT)): sha(p) for p in files},
        staged_modules_sha256={
            str(p.relative_to(lib.parent)): sha(p)
            for p in sorted(lib.parent.rglob("*.rs"))
        },
        source_binding_sha256=wrapper,
        semantic_controls=controls,
        interface={
            "source": "monitored_owner_approval::approve",
            "ordinary_entry": "client::approve_monitored",
            "normalizer": "signing_key_identity::Keys",
            "occurrence": "monitored_signing_positions::position",
            "snapshot": "ordered verification projection equals completed port verification prefix",
            "owner_theorem": "monitored_session_owner::issuer_owner",
            "receipt_lemma": "receipt_owner_signing::owner_from_approval",
        },
        empirical_premises=[
            "same authority timeline through the decision and complete completed verification stream in port order",
            "authentic and complete enrollment, signing reports, epoch starts and signer notes",
            "root enrolled before first observed certificate check",
            "actual cryptographic oracle and clock primitives",
        ],
        theorems=[
            "located",
            "preserves",
            "embedding",
            "approved_owner",
            "issuer_owner",
            "repeated",
        ],
        original_issuer_snapshot=True,
        caller_supplied_check_positions=False,
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    if not args.verus:
        cli.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="monitored-session-owner-") as tmp:
        out = (
            json.dumps(run(args.verus.resolve(), Path(tmp)), sort_keys=True, indent=2)
            + "\n"
        )
    if args.check and out != (HERE / "evidence.json").read_text():
        raise SystemExit("different monitored owner receipt")
    print(out, end="")
