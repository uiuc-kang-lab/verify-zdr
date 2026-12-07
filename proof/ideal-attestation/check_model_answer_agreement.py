#!/usr/bin/env python3
"""Verify the product of the selected registry and the ideal honest client."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

# The ideal provider also loads the original Verus and attestation helpers.
import check_ideal_private_completion as ideal
import check_selected_delivery_observation as real

HERE, ROOT = ideal.HERE, ideal.ROOT
ARTICLE = HERE / "model_answer_agreement.rs"
MOD = "checkpoint_port::registered_checkpoint::model_answer_agreement"
PARENTS = {
    HERE / "selected_delivery_observation_evidence.json": "ab92675fe718b6fade1395498dae279ce1ced5bb9c941e09cf6144d7d9b4740f",
    HERE / "ideal_private_completion_evidence.json": "abe0a8a3ce7312e1d4e8aebf29925ed482ce3244786643238d8c8db916e24a42",
}


def stage(work, verus):
    parents = {path: real.selected.parent(path, digest) for path, digest in PARENTS.items()}
    for data in parents.values():
        if any(ideal.sha(verus.parent / n) != h for n, h in data["tools_sha256"].items()):
            raise ValueError("different verifier toolchain")
    real.prerequisites(verus)
    b, s, p = real.stage(work, verus)
    if real.cp.tree(p.parent) != parents[next(iter(PARENTS))]["staged_producer_sha256"]:
        raise ValueError("different real delivery implementation")
    independent = work / "ideal-source"
    independent.mkdir()
    ib, ip = ideal.stage_boundary(independent), ideal.stage_model(independent)
    evidence = parents[HERE / "ideal_private_completion_evidence.json"]
    if ideal.tree(ib.parent) != evidence["staged_boundary"] or ideal.tree(ip.parent) != evidence["staged_producer"]:
        raise ValueError("different ideal delivery implementation")
    # The verifier checks the union. No change is made to either call body.
    for name in ("effects.rs", "stream.rs", "length_dummy.rs"):
        shutil.copyfile(ib.with_name(name), b.with_name(name))
    with b.open("a") as dst:
        dst.write("\npub mod length_dummy;\n")
    client = b.with_name("client.rs")
    old = "match result { Ok((a,n))=>a.valid() && a.approval()==self.approval() && a.request_id()==id@"
    new = next(line.strip() for line in ib.with_name("client.rs").read_text().splitlines() if "a.transport().incoming(ct)==self.transport().incoming(ct)" in line)
    client.write_text(ideal.once(client.read_text(), old, new))
    channel = b.with_name("noise_nk.rs")
    old = "ensures result.is_ok()==(!old(self).failed() && !old(self).send_used()"
    new = """ensures forall|c:Seq<u8>| #[trigger] final(self).incoming(c)==old(self).incoming(c),
            result is Err ==> final(ciphertext)@==old(ciphertext)@,
            result.is_ok()==(!old(self).failed() && !old(self).send_used()"""
    channel.write_text(ideal.once(channel.read_text(), old, new))
    shutil.copyfile(ip.with_name("ideal_private_completion.rs"), p.with_name("ideal_private_completion.rs"))
    with p.open("a") as dst:
        dst.write("\npub mod ideal_private_completion;\n")
    registered = p.with_name("checkpoint_port") / "registered_checkpoint.rs"
    with registered.open("a") as dst:
        dst.write("\npub mod model_answer_agreement;\n")
    leaf = registered.with_suffix("") / ARTICLE.name
    shutil.copyfile(ARTICLE, leaf)
    return b, s, p, leaf


def boundary(work, v, b):
    return real.cp.strict([v, "--crate-type", "lib", "--crate-name", "confined_boundary", "--no-cheating",
                           "--compile", "--export", work / "boundary.vir", "--out-dir", work,
                           "--triggers-mode", "silent", "--num-threads", "4", "--rlimit", "150", b], work)


def libraries(work, v, b, s):
    cp = real.cp
    counts = cp.events.model_export(work, v)
    counts["boundary"] = boundary(work, v, b)
    counts["scheduler"] = cp.strict([*cp.events.flags(work, v), "--no-cheating", "--compile",
                                    "--export", work / "events.vir", s], work)
    counts["joint_environment"] = real.joint(work, v)
    return counts


MUTANTS = {
    "classify cancelled execution as a rejection": ("emitted_status", "Completion::Cancelled=>2", "Completion::Cancelled=>1"),
    "discard the shared status condition for error records": ("error_records", "left[9]!=0,left[9]==right[9]", "left[9]!=0"),
    "treat different true requests as aligned": ("records_agree", "seq![1u8]+g.request_id()+body==claim.request", "true"),
    "treat different recipients as aligned": ("records_agree", "g.address()==address", "true"),
    "claim status differences are unobservable": ("records_agree", "status(end)!=status(claim.end) ==> left!=right", "status(end)!=status(claim.end) ==> left==right"),
    "drop an actual source return": ("paired", "(source,target,Ghost(step),Ghost(length_observation))", "(None,target,Ghost(step),Ghost(length_observation))"),
}


def controls(work, v, producer, leaf):
    source = leaf.read_text()
    flags = [f for f in real.flags(work, v) if f != "--no-cheating"]
    results = {}
    for name, (method, before, after) in MUTANTS.items():
        leaf.write_text(ideal.once(source, before, after))
        try:
            rc, out = real.cp.capture([*flags, "--verify-only-module", MOD, "--verify-function", method, producer], work, ok=False)
        finally:
            leaf.write_text(source)
        diag = re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$", out, re.M)
        if (not rc or not diag or "model_answer_agreement.rs:" not in out
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", out)
                or re.search(r"resource limit|rlimit|timed? ?out|error\[E", out, re.I)):
            raise ValueError("missing semantic rejection: " + name + "\n" + out)
        results[name] = diag[1]
    return results


def vectors(work, weights):
    base = work / "vectors"
    base.mkdir()
    b, p = ideal.stage_boundary(base), ideal.stage_model(base)
    expected = ideal.runtime_package(base, b, p)
    client = base / "client.rs"
    src = client.read_text()
    edits = [
        ("model:&Checkpoint<Reader,Selected>,cache:&mut[u32]",
         "model:&Checkpoint<Reader,Selected>,source:&confined_boundary::artifact_loader::Authenticated<Owned>,cache:&mut[u32]"),
        ("    let file=File::open(path).unwrap();", "    let file=File::open(&path).unwrap();"),
        ("    let words=confined_inference::qwen3::LAYERS", """    let source=confined_boundary::artifact_loader::load(
        &mut Reader(File::open(&path).unwrap()),n,n,&Selected::DIGEST).unwrap();
    let words=confined_inference::qwen3::LAYERS"""),
        ("13,5,&selected,&mut cache", "13,5,&selected,&source,&mut cache"),
        ("32,17,&selected,&mut cache", "32,17,&selected,&source,&mut cache"),
        ("assert_eq!(a.address,owner_address);", """assert_eq!(a.address,owner_address);
                let independently_encoded=source_record(source,cache,&private_id,&body,false);
                assert_eq!(a.record,independently_encoded);
                if positive {
                    let cancelled=source_record(source,cache,&private_id,&body,true);
                    assert_eq!(cancelled,[&[2u8][..],&private_id,&[2u8]].concat());
                    assert_ne!(cancelled,a.record);
                    println!("real cancellation changes the private record at the same request");
                }"""),
    ]
    for before, after in edits:
        src = ideal.once(src, before, after)
    client.write_text(src + "\n" + (HERE / "model_answer_agreement_vectors.rs").read_text())
    target = base / "target"
    ideal.capture(["cargo", "build", "--offline", "--release", "--bin", "ideal-client-vectors",
                   "--target-dir", target], base)
    packages = ideal.dummy.server.registry(base / "Cargo.lock")
    if not packages or not packages <= ideal.dummy.server.registry(ROOT / "tee/Cargo.lock"):
        raise ValueError("unlocked product fixture")
    result = subprocess.run([target / "release/ideal-client-vectors", weights], cwd=base,
                            text=True, capture_output=True, timeout=1800, check=True,
                            env=os.environ | {"RUST_MIN_STACK": "16777216"})
    lines = result.stdout.splitlines()
    prefix = "selected private record "
    if len(lines) != 3 or lines[0] != "real cancellation changes the private record at the same request" \
            or not lines[1].startswith(prefix) or lines[2] != "ten fresh Noise sessions: one true-ID model success and two model rejections released, seven failures released nothing":
        raise ValueError("unexpected model comparison: " + result.stdout)
    return {"selected_sha256": expected, "matched_record_hex": lines[1][len(prefix):],
            "cancelled_record_hex": (b"\x02true-ID!\x02").hex(), "matched_rejected_records": 2,
            "wire_failure_no_private_result": 7, "registry_packages": len(packages)}


def report(v, b, s, p, counts, negatives, live):
    files = [Path(__file__).resolve(), ARTICLE, Path(real.__file__), Path(ideal.__file__),
             HERE / "selected_delivery_observation.rs", HERE / "ideal_private_completion.rs",
             HERE / "model_answer_agreement_vectors.rs", HERE / "ideal_private_completion_vectors.rs",
             ROOT / "tee/producer/src/lib.rs", ROOT / "src/text.rs", ROOT / "tee/boundary/src/composition.rs"]
    return {
        "parents_sha256": {str(path.relative_to(ROOT)): digest for path, digest in PARENTS.items()},
        "inputs_sha256": {str(path.relative_to(ROOT)): ideal.sha(path) for path in files},
        "staged_boundary": real.cp.tree(b.parent), "staged_scheduler": real.cp.tree(s.parent),
        "staged_producer": real.cp.tree(p.parent),
        "tools_sha256": {name: ideal.sha(v.parent / name) for name in ("verus", "rust_verify", "vstd.vir", "z3")},
        "verified": counts, "semantic_controls": negatives, "erased": live,
    }


def run(work, v, weights):
    b, s, p, leaf = stage(work, v)
    counts = libraries(work, v, b, s)
    counts["producer_and_product_execution"] = real.cp.strict([*real.flags(work, v), "--compile", p], work)
    negatives = controls(work, v, p, leaf)
    live = vectors(work, weights)
    return report(v, b, s, p, counts, negatives, live)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    ap.add_argument("--weights", type=Path, required=True, help="pinned packed Qwen3-0.6B checkpoint")
    a = ap.parse_args()
    if not a.verus:
        ap.error("source scripts/env.sh or provide --verus")
    with tempfile.TemporaryDirectory(prefix="model-answer-agreement-") as tmp:
        result = run(Path(tmp), a.verus.resolve(), a.weights.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
