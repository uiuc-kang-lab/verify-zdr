"""Prepare the V2 packaged verifier using the archived proof-stage generator."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[2]
BASE = "dc395f6466badc323e59243ac4529c3c877eabc0"
CHANGED = ("attestation_document.rs", "signed_fields.rs")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compare_tree(old, new, allowed):
    def files(root):
        return {path.relative_to(root) for path in root.rglob("*") if path.is_file()}
    if files(old) != files(new):
        raise ValueError(f"source inventory differs: {new}")
    for rel in files(old):
        if str(rel) not in allowed and (old / rel).read_bytes() != (new / rel).read_bytes():
            raise ValueError(f"unexpected source difference: {new / rel}")


def prepare(work):
    work.mkdir()
    snapshot = work / "reference"
    paths = ["tee", "proof"]
    archive = work / "reference.tar"
    with archive.open("xb") as out:
        subprocess.run(["git", "archive", BASE, "--", *paths], cwd=ROOT, stdout=out, check=True)
    with tarfile.open(archive) as tar:
        tar.extractall(snapshot, filter="data")
    archive.unlink()
    (snapshot / ".tools").symlink_to(ROOT / ".tools", target_is_directory=True)
    for tree, allowed in (("tee/boundary/src", CHANGED), ("tee/src", ()), ("tee/vendor", ()),
                          ("tee/nitro/src", ("verify.rs",))):
        compare_tree(snapshot / tree, ROOT / tree, allowed)
    for name in ("tee/Cargo.lock", "tee/Cargo.toml", "tee/boundary/Cargo.toml",
                 "tee/nitro/Cargo.toml", "tee/nitro/aws-root.der",
                 "tee/nitro/examples/verify-public-offer/approval.rs"):
        if (snapshot / name).read_bytes() != (ROOT / name).read_bytes():
            raise ValueError(f"changed verifier dependency: {name}")
    script = snapshot / "proof/packaged-offer/build_helper.py"
    spec = importlib.util.spec_from_file_location("archived_helper", script)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    host = helper.sources(work)
    stage = work / "stage/boundary"
    for name in CHANGED:
        old = snapshot / "tee/boundary/src" / name
        dst = stage / name
        if dst.read_bytes() != old.read_bytes():
            raise ValueError(f"predecessor staged edits overlap the V2 change: {name}")
        shutil.copyfile(ROOT / "tee/boundary/src" / name, dst)
    shutil.copyfile(ROOT / "tee/nitro/src/verify.rs", snapshot / "tee/nitro/src/verify.rs")
    subprocess.run(["cargo", "metadata", "--offline", "--format-version=1"], cwd=host,
                   check=True, stdout=subprocess.DEVNULL)
    packages = helper.registry_packages(host / "Cargo.lock")
    if not packages or not packages <= helper.registry_packages(ROOT / "tee/Cargo.lock"):
        raise ValueError("dependency outside the selected lockfile")
    return {"reference_commit": BASE, "registry_packages": len(packages),
            "stage": {p.name: digest(p) for p in sorted(stage.glob("*.rs"))},
            "native_verifier_source_sha256": digest(ROOT / "tee/nitro/src/verify.rs")}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path, help="new directory for the prepared verifier")
    print(json.dumps(prepare(parser.parse_args().work.resolve()), indent=2))
