#!/usr/bin/env python3
"""Check the concrete total registry-key normalizer and point-identity theorem."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from stage import HERE, ROOT, stage, trait_hash
import hol
import vectors

PINS = {
    "client-p384-encoded-equation": "b2e0f51c6aa57c0217347d8877cf81a6fae75bb206ee50b1dced303bc78be125",
    "client-p384-sec1-math": "fa040bc8684eb4604854bf2d90a33d8ac30fde22b801e1a13a99f801b688caa4",
    "client-p384-canonical-point": "2aa967ab326418eac1388357a4c175299c17c1a6a12a98cd2f8aa9b1a433fde9",
    "client-p384-point-octets": "8316c4f95bbed6073d812d8800f1a1fca1a542c9bc1fcd4e4581676ccb313cb5",
    "client-p384-compressed-set": "80b1f99889a93c54d54d1a5903c7ac082c7a912870db310f9a99353ae4a1f1e6",
    "client-p384-uncompressed-set": "9fcae6ed7053477daeeaa652edc1957c2e0b438b0e5886cedd9ef0a206610eca",
}
FROZEN_SOURCE = {
    "tee/boundary/src/attestation_parser.rs": "d54fc2626fc4eafd87ac972828b63e48219df984caed349c7b174737a897dfff",
    "tee/boundary/src/p384_signature.rs": "d26547cad3df5a74b2dec3130376ca5cbe82b64a4d35963872c88589b31fcb37",
}
MUTANTS = [
    (
        "accept an off-curve uncompressed input",
        "signing_key_identity.rs",
        "if !on_curve(&xb,&yb,&p)",
        "if false && !on_curve(&xb,&yb,&p)",
    ),
    (
        "use the last X byte for Y parity",
        "signing_key_identity.rs",
        "let parity=raw[96]%2;",
        "let parity=raw[48]%2;",
    ),
    (
        "collapse invalid inputs to one sentinel",
        "signing_key_identity.rs",
        "out.extend_from_slice(raw);\n    assert(out@ =~= fallback(raw@));",
        "assert(out@ =~= fallback(raw@));",
    ),
    (
        "reverse the requested compressed parity",
        "signing_key_identity.rs",
        "out.push(2+parity);",
        "out.push(3-parity);",
    ),
    (
        "reverse the public coordinate bytes",
        "signing_key_identity.rs",
        "out[i]=raw[start+i];",
        "out[i]=raw[start+47-i];",
    ),
    (
        "discard the top carry in field addition",
        "field.rs",
        "let take = carry != 0 || borrow == 0;",
        "let take = borrow == 0;",
    ),
]


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def pinned():
    receipts = {}
    files = {}
    for name, h in PINS.items():
        path = HERE.parent / name / "evidence.json"
        if digest(path) != h:
            raise ValueError("wrong native or mathematical predecessor " + str(path))
        receipts[name] = json.loads(path.read_bytes())
        files[str(path.relative_to(ROOT))] = h
    ids = {r["client_sha256"] for r in receipts.values()}
    if len(ids) != 1:
        raise ValueError("different predecessor clients")
    math = receipts["client-p384-sec1-math"]
    if (int(math["field_prime_hex"], 16), int(math["curve_b_hex"], 16)) != (vectors.P, vectors.B):
        raise ValueError("fixture equation differs")
    if (
        math["compressed_tags"] != [2, 3]
        or math["uncompressed_tag"] != 4
        or math["form_lengths"] != [49, 97]
    ):
        raise ValueError("unexpected wire formats")
    field = (HERE / "field.rs").read_text()
    if any(str(v) + "int" not in field for v in (vectors.P, vectors.B)):
        raise ValueError("Verus field parameters differ from HOL")
    encoded = receipts["client-p384-encoded-equation"]
    if "RAW_ES384_ACCEPTS_IFF" not in encoded["closed"]:
        raise ValueError("unavailable encoded-key signature judgment")
    for n, h in encoded["sources_sha256"].items():
        if digest(ROOT / n) != h:
            raise ValueError("changed encoded-key signature article")
    for n, h in FROZEN_SOURCE.items():
        if digest(ROOT / n) != h:
            raise ValueError("changed source filter/parser")
    return files, ids.pop(), math["source_revision"]


def verify(work, exe):
    lib = stage(work)
    artifact = work / "libsigning_keys.rlib"
    flags = [
        exe,
        "--no-cheating",
        "--num-threads",
        "1",
        "--triggers-mode",
        "silent",
        "--rlimit",
        "40",
        "--crate-type",
        "rlib",
        "--crate-name",
        "signing_keys",
        lib,
    ]
    positive = subprocess.run(
        [*flags, "--compile", "-C", "opt-level=2", "-o", artifact],
        capture_output=True,
        text=True,
        cwd=work,
        timeout=150,
    )
    log = positive.stdout + positive.stderr
    match = re.search(r"verification results:: (\d+) verified, 0 errors", log)
    if positive.returncode or not match or "warning:" in log:
        raise ValueError("positive verification failed: " + log)
    rejected = {}
    for name, file, before, after in MUTANTS:
        patch = work / file
        source = patch.read_text()
        if source.count(before) != 1:
            raise ValueError("ambiguous control " + name)
        patch.write_text(source.replace(before, after))
        try:
            proc = subprocess.run(flags, cwd=work, capture_output=True, text=True, timeout=90)
        finally:
            patch.write_text(source)
        diagnostic = proc.stdout + proc.stderr
        semantic = re.search(
            r"error: (postcondition not satisfied|assertion failed|precondition not satisfied|invariant not satisfied at end of loop body)",
            diagnostic,
        )
        if (
            not proc.returncode
            or not semantic
            or re.search(r"timed out|resource limit|error\[E", diagnostic, re.I)
            or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", diagnostic)
        ):
            raise ValueError("control failed for another reason: " + name + "\n" + diagnostic)
        rejected[name] = semantic[1]
    return artifact, int(match[1]), rejected


def run(args, work):
    parents, client, revision = pinned()
    artifact, checks, refuted = verify(work, args.verus)
    binary = work / "identity_fixture"
    rustc = Path(shutil.which("rustc")).absolute()
    subprocess.run(
        [
            rustc,
            "--edition=2021",
            "-C",
            "opt-level=2",
            "-L",
            "dependency=" + str(args.verus.parent),
            "--extern",
            "signing_keys=" + str(artifact),
            HERE / "fixture.rs",
            "-o",
            binary,
        ],
        check=True,
    )
    runtime = vectors.exercise(binary)
    mathematics = hol.run(args)
    tools = {f: digest(args.verus.parent / f) for f in ("verus", "rust_verify", "vstd.vir", "z3")}
    # rustup may provide a proxy; find the actual compiler selected by it.
    sysroot = Path(subprocess.check_output([rustc, "--print", "sysroot"], text=True).strip())
    tools["rustc"] = digest(sysroot / "bin/rustc")
    own = [p for p in HERE.iterdir() if p.suffix in {".py", ".md", ".ml", ".rs"}]
    sources = {str(p.relative_to(ROOT)): digest(p) for p in own}
    return dict(
        schema=1,
        source_revision=revision,
        client_sha256=client,
        parents_sha256=parents,
        inputs_sha256={**FROZEN_SOURCE, **sources},
        verus_tools_sha256=tools,
        original_normalizer_trait_sha256=trait_hash(),
        source_filter="tee/boundary/src/p384_signature.rs::canonical_point",
        strict_verus_obligations=checks,
        semantic_controls=refuted,
        point_identity_hol=mathematics,
        executable_vectors=runtime,
        format=dict(
            compressed_tags=[2, 3],
            compressed_bytes=49,
            uncompressed_tag=4,
            uncompressed_bytes=97,
            invalid_prefix_hex="ff",
            unliftable_canonical_compressed_retains_wire=True,
        ),
        scope=dict(
            checked_field_equation_before_compressing_uncompressed=True,
            invalid_input_identity_fibers_are_singletons=True,
            positive_curve_membership_by_format_alone=False,
            application_verdict_conditional_on_point_based_native_verification=True,
            application_oracle_answer_requires_matching_verdict=True,
        ),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--verus", type=Path, default=os.getenv("ZDR_VERUS"), required=not os.getenv("ZDR_VERUS")
    )
    parser.add_argument("--tmpdir", type=Path, default=None)
    parser.add_argument("--check", action="store_true")
    hol.options(parser)
    args = parser.parse_args()
    args.verus = args.verus.resolve()
    with tempfile.TemporaryDirectory(dir=args.tmpdir, prefix="p384-signing-identity-") as tmp:
        report = run(args, Path(tmp))
    data = json.dumps(report, sort_keys=True, indent=2) + "\n"
    if args.check:
        if data != (HERE / "evidence.json").read_text():
            raise ValueError("different signing-key-identity evidence")
        print("matched signing-key-identity evidence")
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
