"""Apply the reviewed instruction patch in a private copy of the authenticated model."""
import hashlib
import json
import os
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent / "arm-model"
PATCH = HERE / "candidate-aarch64.patch"
LOCK = HERE / "lock.json"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(tree, expected):
    seen = set()
    for path in tree.rglob("*"):
        relative = path.relative_to(tree).as_posix()
        if path.is_symlink():
            value = {"symlink": os.readlink(path)}
        elif path.is_file():
            value = sha(path)
        elif path.is_dir():
            continue
        else:
            raise ValueError(f"Unexpected file type in extended ARM model: {relative}")
        if expected.get(relative) != value:
            raise ValueError(f"Extended ARM model differs at {relative}")
        seen.add(relative)
    if seen != set(expected):
        raise ValueError("Extended ARM model source inventory is incomplete")


def prepare(source, inventory, work, run):
    lock = json.loads(LOCK.read_text())
    if source.name != "s2n-bignum-" + lock["upstream_commit"] or sha(PATCH) != lock["patch_sha256"]:
        raise ValueError("ARM model patch or upstream revision differs from lock")
    expected = inventory["source_sha256"].copy()
    for name, hashes in lock["files"].items():
        if expected.get(name) != hashes["original"]:
            raise ValueError(f"Wrong source for ARM model overlay at {name}")
        expected[name] = hashes["patched"]
    target = work / "extended-s2n"
    shutil.copytree(source, target, symlinks=True)
    for name in inventory["generated_sha256"]:
        (target / name).unlink()
    run("model-patch", target, ["patch", "--batch", "--forward", "--fuzz=0", "-p1", "-i", str(PATCH)])
    verify(target, expected)
    return target, expected
