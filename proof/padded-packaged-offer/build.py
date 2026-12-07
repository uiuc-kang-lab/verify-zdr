"""Build an offline, padded-only verification executable for the exact packaged policy."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROOF = HERE.parent


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


legacy = load("original_packaged_builder", PROOF / "packaged-offer/build_helper.py")
article = load("original_packaged_article", PROOF / "packaged-offer/check.py")
profile = load("fixed_cap_profile", PROOF / "padded-profile-binding/stage.py")


def stage(work):
    # Re-prove the packaged article against the candidate's current COSE parser.
    entry = article.fields.same.stage(work)
    src = entry.parent
    preimage = src / "preimage.rs"
    preimage.write_text(profile.stage_preimage(preimage.read_text()))
    field = PROOF / "offer-policy-fields/fields.rs"
    (src / "offer_policy_fields.rs").write_text(article.fields.project(field.read_text()))
    shutil.copyfile(PROOF / "release-policy-wire/policy.rs", src / "release_policy_wire.rs")
    shutil.copyfile(PROOF / "packaged-offer/packaged.rs", src / "packaged_offer.rs")
    shutil.copyfile(HERE / "domain.rs", src / "padded_policy.rs")
    with entry.open("a") as lib:
        lib.write('\npub mod offer_policy_fields;\ninclude!("release_policy_wire.rs");\npub mod packaged_offer;pub mod padded_policy;\n')
    return entry


def prepare(work):
    stage_dir = work / "proof"
    stage_dir.mkdir()
    entry = stage(stage_dir)
    for name in ["Cargo.toml", "src", "examples", ".tools", "models"]:
        (work / name).symlink_to(ROOT / name)
    tee = work / "tee"
    shutil.copytree(ROOT / "tee", tee, ignore=shutil.ignore_patterns("target", ".git", "release"))
    shutil.copytree(entry.parent, tee / "boundary/src", dirs_exist_ok=True)
    host = tee / "nitro"
    for binary, original in [("verify-padded-offer", "main.rs"), ("padded-policy-probe", "native_regression.rs")]:
        shutil.copyfile(PROOF / "packaged-offer" / original, host / "examples" / (binary + ".rs"))
    main = host / "examples/verify-padded-offer.rs"
    body = main.read_text()
    body = profile.once(body, "offer_qualification::AtTime, packaged_offer", "offer_qualification::AtTime, padded_policy")
    main.write_text(profile.once(body, "packaged_offer::verify_raw(", "padded_policy::verify("))
    (host / "original_modules.rs").write_text('#[path="src/config.rs"] mod config;\n#[path="src/verify.rs"] mod selected_verifier;\n')
    original = legacy.ORIGINAL.read_text()
    io = original[original.index("pub(super) const POLICY_LIMIT:"):original.index("pub(super) struct AtTime")]
    suffix = original[original.index("fn challenge_arg("):]
    suffix = profile.once(suffix, "verify(&policy, challenge, AtTime::new(instant), &offer)",
                          "verify(&policy, challenge, instant, &offer)")
    (host / "cli_io.rs").write_text(io + suffix)
    return tee


def build(work, test):
    if any(v != "0" for k,v in os.environ.items() if k == "OPENSSL_NO_VENDOR" or k.endswith("_OPENSSL_NO_VENDOR")):
        raise ValueError("use the selected vendored OpenSSL")
    tee = prepare(work)
    names = ["verify-padded-offer"] + (["padded-policy-probe"] if test else [])
    args = ["cargo", "build", "--manifest-path", str(tee / "Cargo.toml"), "--locked", "--offline", "--release",
            "-p", "confined-nitro", "--no-default-features", "--features", "client", "--message-format=json-render-diagnostics"]
    for name in names:
        args += ["--example", name]
    raw = subprocess.check_output(args, cwd=work, text=True)
    exes = {row["target"]["name"]: Path(row["executable"]) for row in map(json.loads, raw.splitlines()) if row.get("executable")}
    return exes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    modes.add_parser("test")
    cmd = modes.add_parser("build")
    cmd.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        bins = build(work, args.mode == "test")
        exe = bins["verify-padded-offer"]
        result = {"profile": "padded", "configuration_sha256": "eb99358663ba7e8e57740a918ed808a601b0ae115533b118ce34e8b8ab151eb7",
                  "verifier_sha256": legacy.sha(exe), "cargo_lock_sha256": legacy.sha(legacy.LOCK)}
        if args.mode == "test":
            result.update(legacy.tests(work, exe, bins["padded-policy-probe"]))
            fixture = (work / "historical.offer").read_bytes()
            if fixture[132:164].hex() != result["configuration_sha256"]:
                raise ValueError("decoded policy did not select the padded configuration")
        else:
            legacy.publish(exe, args.output)
        print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
