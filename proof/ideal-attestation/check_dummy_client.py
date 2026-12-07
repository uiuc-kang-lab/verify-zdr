#!/usr/bin/env python3
"""Verify the consuming, length-only ideal client wire operation with real Noise peers."""

import argparse
import json
from pathlib import Path
import re
import os
import subprocess
import tempfile

import check as base
import check_dummy_epoch as server

HERE, ROOT = base.HERE, base.ROOT
ARTICLE = HERE / "dummy_client.rs.in"
VECTORS = HERE / "dummy_client_vectors.rs"
RECEIPT = HERE / "dummy-epoch-evidence.json"
FACADE = HERE / "dummy_client_wire.rs"


def post(source, signature, anchor, clause):
    """Change only a specification clause in one named production function."""
    pos = source.index(signature)
    start = source.index(anchor, pos) + len(anchor)
    return source[:start] + clause + source[start:]


def stage(work):
    path, _, _, prefix = server.stage(work)
    files = {}
    for name in ("composition", "freshness", "noise_nk", "client", "effects"):
        item = work / "src" / (name + ".rs")
        files[name] = item.read_text()

    # Strengthen receive-key preservation through both implementations of
    # Transport. All existing executable bodies and every new postcondition
    # are rechecked together; the concrete client uses Channel, not a shim.
    def stable(obj):
        return f"\n            forall|c:Seq<u8>| #[trigger] final({obj}).incoming(c)==old({obj}).incoming(c),"

    for file, fn, obj in (
        ("composition", "fn seal(&mut self", "self"),
        ("composition", "pub fn send_request<T: Transport>", "transport"),
        ("freshness", "fn encrypt(&mut self", "self"),
        ("freshness", "pub fn seal_once(&mut self", "self"),
        ("noise_nk", "pub fn seal_once(&mut self", "self"),
    ):
        files[file] = post(files[file], fn, "ensures", stable(obj))
    files["client"] = post(
        files["client"],
        "pub fn request(mut self",
        "Ok((a,n))=>",
        "(forall|ct:Seq<u8>| #[trigger] a.transport().incoming(ct)==self.transport().incoming(ct)) && ",
    )
    success = "\n        report.result is Ok ==> report.events@.len()==2 && final(io).observed()==old(io).observed()+framed(report.events@),"
    files["effects"] = post(
        files["effects"],
        "pub fn connect<I:Io,P:client::Primitives>",
        "ensures",
        success,
    )
    files["effects"] = post(
        files["effects"], "pub fn request<I:Io,T:Transport,D:Hash>", "ensures", success
    )
    files["effects"] = post(
        files["effects"],
        "pub fn request<I:Io,T:Transport,D:Hash>",
        "&& before.incoming(final(incoming)@.take(n))==Some(final(plaintext)@.take(n-16))",
        "\n                && session.transport().incoming(final(incoming)@.take(n))==Some(final(plaintext)@.take(n-16))",
    )
    files["effects"] = files["effects"].replace(
        "&& before.incoming(final(incoming)@.take(n))",
        "&& #[trigger] before.incoming(final(incoming)@.take(n))",
    )
    for name, src in files.items():
        (work / "src" / (name + ".rs")).write_text(src)
    production = files["effects"]
    path.write_text(production + "\n" + ARTICLE.read_text())
    return path, production, prefix


def package(work, staged):
    server.package(work, staged)
    manifest = work / "Cargo.toml"
    original = manifest.read_text()
    package, dependencies = original.split("[dependencies]\n")
    relative = dependencies.replace('path="boundary"', 'path="../boundary"')
    # All three packages share the single staged boundary crate and linked
    # Snow version. The facade is an independent crate for privacy checks.
    tee = work / "tee"
    tee.mkdir(exist_ok=True)
    original_lib = package[package.index("[lib]") : package.index("[[bin]]")]
    edition = 'version="0.1.0"\nedition="2021"\n'
    (tee / "Cargo.toml").write_text(
        '[package]\nname="confined-tee"\n'
        + edition
        + original_lib
        + "[dependencies]\n"
        + relative
    )
    facade = work / "wire"
    facade.mkdir(exist_ok=True)
    (facade / "Cargo.toml").write_text(
        '[package]\nname="measured-client-wire"\n'
        + edition
        + '[lib]\npath="wire.rs"\n[dependencies]\nconfined-tee={path="../tee"}\nconfined-boundary={path="../boundary"}\nsha2="=0.10.9"\n'
    )
    manifest.write_text(
        '[package]\nname="ideal-client-vectors"\n'
        + edition
        + '[[bin]]\nname="ideal-client-vectors"\npath="client.rs"\n[dependencies]\n'
        + dependencies
        + 'confined-tee={path="tee"}\nmeasured-client-wire={path="wire"}\n'
    )
    protocol = (ROOT / "tee/nitro/src/protocol.rs").read_text()
    first = protocol.index("struct ReceiptHash;")
    end = protocol.index("\n}\n", first) + 3
    if protocol.count("effects::request::<_,_,ReceiptHash>") != 1:
        raise ValueError("different production receipt selection")
    (work / "receipt_hash.rs").write_text(protocol[first:end])
    (facade / "wire.rs").write_text(
        "use confined_boundary::effects;\nuse sha2::{Digest,Sha256};\n"
        + protocol[first:end]
        + FACADE.read_text()
    )
    (work / "client.rs").write_bytes(VECTORS.read_bytes())
    return base.sha(work / "receipt_hash.rs")


def semantic_controls(verus, staged, path):
    clean = path.read_text()
    changes = {
        "substitute_id": ("effects::dummy_client", "let id=[0u8;8]", "let id=[1u8;8]"),
        "wrong_direction_body": (
            "effects::dummy_client",
            "let canonical=dummy::from_length(dummy::Role::Request,",
            "let canonical=dummy::from_length(dummy::Role::Response,",
        ),
        "accept_shorter_body": (
            "effects::dummy_client",
            "if length<8 || length>limit",
            "if length>limit",
        ),
        "report_false_completion": (
            "effects::dummy_client",
            "match report.result {Ok(_)=>Ok(()),Err(e)=>Err(e)}",
            "match report.result {Ok(_)=>Ok(()),Err(_)=>Ok(())}",
        ),
        "hash_empty_instead_of_received_ciphertext": (
            "effects",
            "let digest=D::sha256(&incoming[..n]);",
            "let digest=D::sha256(&incoming[..0]);",
        ),
    }
    results = {}
    try:
        for name, (module, before, after) in changes.items():
            if clean.count(before) != 1:
                raise ValueError("ambiguous mutation " + name)
            path.write_text(clean.replace(before, after))
            code, log = base.checked(
                [
                    verus,
                    "--crate-name",
                    "confined_boundary",
                    "--crate-type",
                    "lib",
                    "--triggers-mode",
                    "silent",
                    "--rlimit",
                    "60",
                    "--verify-module",
                    module,
                    staged / "src/lib.rs",
                ],
                staged,
            )
            failure = re.search(
                r"^error: (assertion failed|postcondition not satisfied)", log, re.M
            )
            if (
                not code
                or not failure
                or not re.search(
                    r"verification results:: \d+ verified, [1-9]\d* errors?", log
                )
                or re.search(
                    r"error\[E|timed? ?out|rlimit|resource limit|internal error",
                    log,
                    re.I,
                )
            ):
                raise ValueError(
                    "missing semantic control " + name + "\n" + log[-1600:]
                )
            results[name] = failure[1]
    finally:
        path.write_text(clean)
    return results


def runtime(cargo, work):
    command = [
        cargo,
        "build",
        "--offline",
        "--release",
        "--target-dir",
        work / "target",
    ]
    status, log = base.checked([*command, "--bin", "ideal-client-vectors"], work)
    if status:
        raise ValueError("integration build failed\n" + log[-1800:])
    locked = server.registry(work / "Cargo.lock")
    if not locked or not locked <= server.registry(ROOT / "tee/Cargo.lock"):
        raise ValueError("different runtime dependencies")
    output = subprocess.check_output(
        [work / "target/release/ideal-client-vectors"],
        cwd=work,
        text=True,
        timeout=90,
        env=os.environ | {"RUST_MIN_STACK": "8388608"},
    ).strip()
    if output != "33 real Noise sessions exercised":
        raise ValueError("unexpected coverage " + output)
    failures = {
        "second_request": (
            "fn rejected(x:ClientWire,io:&mut impl Io){let _=x.exchange(io,9);let _=x.exchange(io,9);}",
            "E0382",
        ),
        "take_transport": ("fn rejected(x:ClientWire){let _=x.0;}", "E0616"),
        "submit_private_id": (
            "fn rejected(x:ClientWire,io:&mut impl Io,id:[u8;8]){let _=x.exchange(io,9,id);}",
            "E0061",
        ),
        "obtain_private_answer": (
            "fn rejected(x:ClientWire,io:&mut impl Io)->Result<(u8,Vec<u8>),Error>{x.exchange(io,9)}",
            "E0308",
        ),
    }
    for name, (body, code) in failures.items():
        ident = "reject-" + name.replace("_", "-")
        source = work / (name + ".rs")
        source.write_text(
            "use measured_client_wire::ClientWire;use confined_boundary::effects::{Io,Error};\n"
            + body
            + "\nfn main(){}\n"
        )
        with (work / "Cargo.toml").open("a") as mf:
            mf.write(f'\n[[bin]]\nname="{ident}"\npath="{source.name}"\n')
        status, log = base.checked([*command, "--locked", "--bin", ident], work)
        if not status or f"error[{code}]" not in log:
            raise ValueError(f"missing {name} compiler control\n" + log[-1000:])
    return {
        "sessions": 33,
        "registry_packages": len(locked),
        "compiler_controls": {k: v[1] for k, v in failures.items()},
    }


def verify(verus, cargo, rustc, work):
    old = json.loads(RECEIPT.read_bytes())
    for relative, digest in old["inputs_sha256"].items():
        if base.sha(ROOT / relative) != digest:
            raise ValueError("different #232 proof input " + relative)
    toolchain = json.loads(server.PRELUDE.read_bytes())
    for name, digest in toolchain["tools_sha256"].items():
        if base.sha(verus.parent / name) != digest:
            raise ValueError("different Verus tool " + name)
    if base.sha(rustc) != toolchain["rustc_sha256"]:
        raise ValueError("different rustc")
    staged = work / "boundary"
    staged.mkdir()
    path, _, prefix = stage(staged)
    if prefix != old["production_prefix_sha256"]:
        raise ValueError("different measured server prelude")
    count = base.strict(
        [
            verus,
            "--crate-name",
            "confined_boundary",
            "--crate-type",
            "lib",
            "--triggers-mode",
            "silent",
            "--rlimit",
            "60",
            "--num-threads",
            "4",
            "--no-cheating",
            staged / "src/lib.rs",
        ],
        staged,
    )
    controls = semantic_controls(verus, staged, path)
    receipt_hash = package(work, staged)
    vectors = runtime(cargo, work)
    inputs = [
        RECEIPT,
        ARTICLE,
        VECTORS,
        FACADE,
        Path(__file__),
        ROOT / "tee/nitro/src/protocol.rs",
    ]
    sources = {str(p.relative_to(ROOT)): base.sha(p) for p in inputs}
    return {
        "previous_inputs_bound": len(old["inputs_sha256"]),
        "inputs_sha256": sources,
        "staged_boundary_sha256": {
            p.name: base.sha(p) for p in sorted((staged / "src").glob("*.rs"))
        },
        "verified": count,
        "semantic_controls": controls,
        "runtime": vectors,
        "production_receipt_hash_source_sha256": receipt_hash,
        "tools_sha256": toolchain["tools_sha256"],
        "rustc_sha256": base.sha(rustc),
        "scope": "Wire-only simulator using a public encoded request-body length. Compiled authentication fixture uses a local binding marker. Genuine issuance, deployment law and ideal private completion are separate.",
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--verus", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/verus"
    )
    p.add_argument("--cargo", default="cargo")
    p.add_argument("--rustc", type=Path)
    args = p.parse_args()
    rustc = args.rustc or Path(
        subprocess.check_output(["rustup", "which", "rustc"], text=True).strip()
    )
    with tempfile.TemporaryDirectory() as tmp:
        print(
            json.dumps(
                verify(args.verus.resolve(), args.cargo, rustc.resolve(), Path(tmp)),
                sort_keys=True,
                indent=2,
            )
        )
