#!/usr/bin/env python3
"""Build the optional host verifier for a package.py client policy, or run its native regressions.

From the repository root, source scripts/env.sh and run:

  python3 proof/packaged-offer/build_helper.py build --output /path/to/verify-packaged-offer
  python3 proof/packaged-offer/build_helper.py test

Use the build's SHA-256 with tee/release/qualify_offer.py --expected-verifier-sha256.
The executable takes POLICY_JSON CHALLENGE_HEX UNIX_SECONDS and reads one unframed offer on stdin.
"""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TEE = ROOT / "tee"
NITRO = TEE / "nitro"
ORIGINAL = NITRO / "examples/verify-public-offer/approval.rs"
LOCK = TEE / "Cargo.lock"
BINARY = "verify-packaged-offer"
PROBE = "packaged-offer-regression"
AWS = NITRO / "tests/fixtures/aws-attestation"


def sha(path):
    with Path(path).open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def run(args, cwd, *, data=None, ok=True):
    p = subprocess.run(args, cwd=cwd, input=data, capture_output=True)
    if ok and p.returncode:
        raise ValueError(f"command failed ({p.returncode}): {args[0]}\n{p.stderr.decode(errors='replace')}")
    return p


def sources(work):
    module = importlib.util.spec_from_file_location("packaged_offer_article", HERE / "check.py")
    article = importlib.util.module_from_spec(module)
    module.loader.exec_module(article)
    staged = work / "stage"
    staged.mkdir()
    boundary_src = article.stage(staged)
    host = work / "host"
    host.mkdir()
    b = host / "boundary"
    b.mkdir()
    vstd = ROOT / ".tools/verus-source/source/vstd"
    original_manifest = (TEE / "boundary/Cargo.toml").read_text()
    vstd_path = "../../.tools/verus-source/source/vstd"
    if original_manifest.count(vstd_path) != 1:
        raise ValueError("changed boundary vstd source")
    (b / "Cargo.toml").write_text(original_manifest.replace(vstd_path, str(vstd)) +
                                  "\n[lib]\npath=" + json.dumps(str(boundary_src)) + "\n")

    # Reuse confined-tee's regular dependencies and actual Rust sources. The
    # miniature workspace binds its confined-boundary dependency to this article.
    tee = host / "tee"
    tee.mkdir()
    manifest = (TEE / "Cargo.toml").read_text()
    deps = manifest.split("\n[dependencies]\n", 1)[1].split("\n[dev-dependencies]", 1)[0]
    if deps.count('path = "boundary"') != 1:
        raise ValueError("changed confined-tee boundary dependency")
    (tee / "Cargo.toml").write_text('[package]\nname="confined-tee"\nversion="0.1.0"\nedition="2021"\n[lib]\npath=' +
                                   json.dumps(str(TEE / "src/lib.rs")) + '\n[dependencies]\n' +
                                   deps.replace('path = "boundary"', 'path = "../boundary"'))

    versions = {p["name"]: p["version"] for p in tomllib.loads(LOCK.read_text())["package"]}
    rustpath = lambda path: json.dumps(str(path))
    bins = f'[[bin]]\nname="{BINARY}"\npath={rustpath(HERE / "main.rs")}\n'
    bins += (f'[[bin]]\nname="{PROBE}"\npath={rustpath(HERE / "native_regression.rs")}\n'
             'required-features=["regression"]\n[features]\nregression=["dep:serde_cbor"]\n')
    native_manifest = tomllib.loads((NITRO / "Cargo.toml").read_text())
    deps = native_manifest["dependencies"]
    n = lambda name: json.dumps("=" + versions[name])
    snow_features = [*deps["snow"]["features"], "use-getrandom"]
    if deps["openssl"]["features"] != ["vendored"]:
        raise ValueError("changed native OpenSSL configuration")
    cargo = (f'[package]\nname="packaged-offer-host"\nversion="0.1.0"\nedition="2021"\nautobins=false\n'
             f'{bins}[dependencies]\nconfined-boundary={{path="boundary",features=["client-io"]}}\n'
             f'confined-tee={{path="tee"}}\nserde={{version={n("serde")},features=["derive"]}}\n'
             f'serde_json={n("serde_json")}\nsha2={n("sha2")}\nzeroize={{version={n("zeroize")},features=["alloc"]}}\n'
             f'openssl={{version={n("openssl")},features=["vendored"]}}\n'
             f'snow={{version={n("snow")},default-features=false,features={json.dumps(snow_features)}}}\n')
    cargo += f'serde_cbor={{version={n("serde_cbor")},features=["tags"],optional=true}}\n'
    cargo += f'[patch.crates-io]\nsnow={{path={rustpath(TEE / "vendor/snow")}}}\n[profile.release]\npanic="abort"\n'
    (host / "Cargo.toml").write_text(cargo)
    shutil.copyfile(LOCK, host / "Cargo.lock")
    (host / "original_modules.rs").write_text("".join(
        f"#[allow(dead_code)]\n#[path={rustpath(NITRO / 'src' / filename)}] mod {name};\n"
        for name, filename in (("config", "config.rs"), ("selected_verifier", "verify.rs"))))

    # Keep the #324 file/stdin limits, challenge and timestamp parsing, CLI
    # arity and JSON receipt unchanged. Its serde policy path is never compiled.
    original = ORIGINAL.read_text()
    start = original.index("pub(super) const POLICY_LIMIT:")
    stop = original.index("pub(super) struct AtTime")
    suffix = original[original.index("fn challenge_arg("):]
    old = "verify(&policy, challenge, AtTime::new(instant), &offer)"
    if suffix.count(old) != 1:
        raise ValueError("changed host helper invocation")
    io = original[start:stop] + suffix.replace(old, "verify(&policy, challenge, instant, &offer)")
    if "serde_json" in io or "ClientPolicy" in io:
        raise ValueError("policy decoder entered the host I/O wrapper")
    (host / "cli_io.rs").write_text(io)
    return host


def registry_packages(lock):
    return {(p["name"], p["version"], p["source"], p["checksum"])
            for p in tomllib.loads(lock.read_text())["package"] if "source" in p}


def compile_helper(work, test):
    host = sources(work)
    # The outer binary is new. Generate its lockfile from the reviewed release
    # lockfile offline, then check every registry version, source and checksum.
    metadata = json.loads(run(["cargo", "metadata", "--offline", "--format-version=1"], host).stdout)
    packages = registry_packages(host / "Cargo.lock")
    if not packages or not packages <= registry_packages(LOCK):
        raise ValueError("new dependency outside tee/Cargo.lock")
    # OPENSSL_NO_VENDOR would make this native artifact call host libcrypto even
    # though Cargo enabled the selected client's vendored feature.
    if any(v != "0" for k, v in os.environ.items() if k == "OPENSSL_NO_VENDOR" or k.endswith("_OPENSSL_NO_VENDOR")):
        raise ValueError("clear OPENSSL_NO_VENDOR to use the selected vendored OpenSSL")
    args = ["cargo", "build", "--manifest-path", str(host / "Cargo.toml"), "--locked", "--offline", "--release"]
    run([*args, "--bin", BINARY], host)
    if test:
        run([*args, "--features", "regression", "--bin", PROBE], host)
    target = Path(metadata["target_directory"]) / "release"
    return target / BINARY, target / PROBE, len(packages)


def tests(work, exe, probe):
    golden = json.loads((AWS / 'provenance.json').read_text())
    doc = AWS / "att_doc_sample.bin"
    if sha(doc) != golden["sha256"] or doc.stat().st_size != golden["bytes"]:
        raise ValueError("unexpected AWS historical sample")
    manifest = work / "deployment.json"
    manifest.write_text(json.dumps(dict(version=1, executable_sha256="ae"*32, model_sha256="be"*32,
                                        tokenizer_sha256="ce"*32, model_bytes=1192099840), indent=2)+"\n")
    measurements = work / "measurements.json"
    measurements.write_text(json.dumps({"Measurements":{"HashAlgorithm":"Sha384","PCR0":"A1"*48,"PCR1":"B2"*48,"PCR2":"C3"*48}}))
    policy = work / "client-policy.json"
    run([sys.executable, NITRO / "deploy/package.py", "policy", manifest, measurements, policy], work)
    run([probe,"fields",policy],work)
    wire = work / "historical.offer"
    run([probe,"sample",policy,doc,wire],work)
    encoded = wire.read_bytes()
    if encoded[176:] != doc.read_bytes():
        raise ValueError("native probe changed historical document")
    raw = policy.read_bytes()
    modified = work / "policy-alternate.json"
    parsed = json.loads(raw)
    for label, data in {
        "compact": json.dumps(parsed, separators=(",",":")).encode(),
        "trailing_newline": raw+b"\n",
        "wrong_version": raw.replace(b'"version": 1',b'"version": 2'),
        "wrong_model_size": raw.replace(b'1192099840',b'1192099841'),
        "empty_pcr0": raw.replace(b'a1'*48,b'00'*48),
        "invalid_digest": raw.replace(b'ae'*32,b'!e'*32),
    }.items():
        modified.write_bytes(data)
        if data == raw or run([probe,"fields",modified],work,ok=False).returncode != 1:
            raise ValueError("unexpected policy decoder result for "+label)

    challenge, instant = "67"*32, "1680004560"
    cases = [
        ("historical AWS sample", [policy,challenge,instant], encoded, "rejected the offer"),
        ("truncated offer", [policy,challenge,instant], encoded[:175], "rejected the offer"),
        ("extra argument", [policy,challenge,instant,"extra"], encoded, "expected POLICY_JSON"),
        ("bad challenge", [policy,"gg"*32,instant], encoded, "invalid challenge"),
        ("negative time", [policy,challenge,"-1"], encoded, "invalid Unix time"),
        ("overflow time", [policy,challenge,str(2**64)], encoded, "invalid Unix time"),
        ("oversized offer", [policy,challenge,instant], bytes(12439), "input too long"),
    ]
    modified.write_bytes(bytes(16385))
    cases.append(("oversized policy",[modified,challenge,instant],encoded,"input too long"))
    for label, args, blob, diagnostic in cases:
        result = run([exe,*args],work,data=blob,ok=False)
        if result.returncode != 1 or result.stdout or diagnostic.encode() not in result.stderr:
            raise ValueError("unexpected verifier result for "+label)
    # Exercise the existing release verifier's subprocess/receipt boundary.
    # With the historical document it must fail before any receipt is published.
    sys.path.insert(0, str(TEE / "release"))
    import qualify_offer
    try:
        qualify_offer.verify_public_offer(exe, policy, sha(policy), bytes.fromhex(challenge), int(instant), encoded)
    except ValueError as exc:
        if str(exc) != "Nitro offer verifier rejected the offer":
            raise
    else:
        raise ValueError("release wrapper accepted historical AWS sample")
    return {"packager_policy_matches_original_fields": True, "historical_release_wrapper_rejected": True, "rejected_policy_variants": 6,
            "cli_rejections": len(cases), "historical_document_sha256": sha(doc),
            "original_cose_signature": True, "certificate_path_at_unix_second": int(instant),
            "historical_service_rejection":"Document"}


def publish(binary, output):
    # Place the complete executable atomically, leaving the old file available
    # if the build, copy, or verification fails.
    with tempfile.NamedTemporaryFile(dir=output.parent, prefix=".packaged-offer-", delete=False) as stream:
        name = Path(stream.name)
    try:
        shutil.copyfile(binary, name)
        name.chmod(0o755)
        os.replace(name, output)
    finally:
        name.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    subs = parser.add_subparsers(dest="mode", required=True)
    build = subs.add_parser("build", help="build an independently pinnable executable with the selected native crypto")
    build.add_argument("--output", required=True, type=Path)
    subs.add_parser("test", help="test policy compatibility and the unchanged historical AWS sample")
    opts = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory(prefix="packaged-offer-") as name:
            work = Path(name)
            exe, probe, count = compile_helper(work, opts.mode == "test")
            result = {"verifier_sha256": sha(exe), "locked_registry_packages": count,
                      "cargo_lock_sha256": sha(LOCK), "rustc": run(["rustc","--version"],work).stdout.decode().strip()}
            if opts.mode == "test":
                result.update(tests(work,exe,probe))
            else:
                publish(exe,opts.output)
                result["executable"] = str(opts.output)
            print(json.dumps(result, indent=2, sort_keys=True))
    except (OSError, ValueError, KeyError) as exc:
        parser.exit(1, str(exc)+"\n")


if __name__ == "__main__":
    main()
