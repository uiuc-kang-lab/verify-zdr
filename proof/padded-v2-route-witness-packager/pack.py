"""Package a verified protected serial V2 route under its exact content digests."""
import argparse
from contextlib import contextmanager
import ctypes
import json
import os
from pathlib import Path
import runpy
import stat
import subprocess
import tempfile

PROOF = Path(__file__).resolve().parents[1]
ROUTE = runpy.run_path(str(PROOF / "padded-v2-serial-release-bound/signed_witness.py"))
EVIDENCE = runpy.run_path(str(PROOF / "padded-v2-pricing-evidence/check.py"))
PRICING = EVIDENCE["pricing_module"]()
REGULAR_FILE = EVIDENCE["regular_file"]
MANIFEST_LIMIT = 65_536
RENAME_NOREPLACE = 1


def source_limits():
    qualifier = runpy.run_path(str(ROUTE["QUALIFIER"]))
    base, optional, lease, retirement, readiness = ROUTE["source_layout"](qualifier)
    required = base | lease | retirement | readiness
    return required.keys(), {role: limit for role, (_, limit) in (required | optional).items()}


def read_bounded(path, limit):
    with REGULAR_FILE(path) as stream:
        data = stream.read(limit + 1)
    if len(data) > limit:
        raise ValueError(f"{path.name} exceeds its source limit")
    return data


def store(stage, data):
    digest = PRICING.digest(data)
    path = stage / digest
    try:
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
    except FileExistsError:
        if read_bounded(path, len(data)) != data:
            raise ValueError("different protected inputs have the same digest")
        return digest
    with os.fdopen(fd, "wb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    return digest


def publish(parent_fd, stage_name, output_name):
    # Linux provides atomic publication and refusal to overwrite even an empty directory.
    try:
        rename = ctypes.CDLL(None, use_errno=True).renameat2
    except AttributeError as error:
        raise OSError("atomic no-replace publication requires Linux renameat2") from error
    rename.argtypes = [ctypes.c_int, ctypes.c_char_p, ctypes.c_int, ctypes.c_char_p, ctypes.c_uint]
    rename.restype = ctypes.c_int
    if rename(parent_fd, os.fsencode(stage_name), parent_fd, os.fsencode(output_name), RENAME_NOREPLACE):
        issue = ctypes.get_errno()
        raise OSError(issue, os.strerror(issue), output_name)


@contextmanager
def protected_stage(output, prefix):
    if output.name in ("", ".", ".."):
        raise ValueError("expected a new package name in the protected parent directory")
    parent_fd = os.open(output.parent, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC)
    try:
        parent = os.fstat(parent_fd)
        if parent.st_uid != os.geteuid() or stat.S_IMODE(parent.st_mode) & 0o077:
            raise ValueError("the package parent must be accessible only to its trusted owner")
        held_parent = Path("/proc/self/fd") / str(parent_fd)
        with tempfile.TemporaryDirectory(prefix=prefix, dir=held_parent) as scratch:
            stage = Path(scratch)
            yield stage
            directory_fd = os.open(stage, os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
            try:
                os.fsync(directory_fd)
            finally:
                os.close(directory_fd)
            publish(parent_fd, stage.name, output.name)
            os.fsync(parent_fd)
    finally:
        os.close(parent_fd)


def pack(input_manifest, output):
    """Verify the exact signed snapshot and return the published witness SHA-256."""
    selection = json.loads(read_bounded(input_manifest, MANIFEST_LIMIT), object_pairs_hook=PRICING.unique)
    PRICING.fields(selection, ("enrollment", "files"), "protected route packaging input")
    PRICING.fields(selection["enrollment"], ROUTE["IDENTITIES"], "selected serial witness enrollment")
    required, limits = source_limits()
    files = selection["files"]
    if type(files) is not dict or not required <= files.keys() <= limits.keys():
        raise ValueError("packaging requires exact route sources, original lease, readiness and retirement")
    if any(type(name) is not str or not name or "\0" in name for name in files.values()):
        raise ValueError("expected a source path for each protected route role")
    with protected_stage(output, ".route-package-") as stage:
        pins = {role: store(stage, read_bounded(input_manifest.parent / name, limits[role]))
                for role, name in files.items()}
        document = {"format": ROUTE["FORMAT"], "enrollment": selection["enrollment"], "files": pins}
        verified = ROUTE["verify"](document, stage, PRICING, REGULAR_FILE)
        claim = pins["launch_claim"]
        if (verified["verified_readiness"]["lease_claim_sha256"] != claim
                or verified["verified_retirement"]["claim_sha256"] != claim):
            raise ValueError("verified readiness and retirement must name the same original lease")
        pin = store(stage, PRICING.canonical(document))
    return pin


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input_manifest", type=Path)
    cli.add_argument("output", type=Path)
    arguments = cli.parse_args()
    try:
        print(pack(arguments.input_manifest, arguments.output))
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        cli.exit(1, str(error) + "\n")
