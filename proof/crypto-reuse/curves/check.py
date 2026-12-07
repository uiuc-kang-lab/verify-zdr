#!/usr/bin/env python3
"""Replay pinned upstream ARM64 X25519 proofs, with no service-coverage claim."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import shutil
import subprocess
import sys
import tarfile
import time
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LOCK = json.loads((HERE / "lock.json").read_text())

# Exact outputs of the pinned Makefiles for the two targets requested below.
# Do not allow arbitrary extensions: an extra EC/*.ml or hol_lib.cmxa under
# s2n's root can shadow the authenticated HOL library during source inlining.
GENERATED_FILES = {
    "s2n_bignum": frozenset({
        "arm/curve25519/curve25519_x25519_byte.o",
        "arm/curve25519/curve25519_x25519_byte.native",
        "arm/curve25519/curve25519_x25519_byte.correct",
        "arm/curve25519/bignum_inv_p25519.o",
        "arm/curve25519/bignum_inv_p25519.native",
    }),
    "hol_light": frozenset({
        "pa_j.ml", "pa_j.cmi", "pa_j.cmo", "update_database.ml", "config.mk",
        "hol.sh", "ocaml-hol", "bignum.cmi", "bignum.cmo", "bignum.cmx", "bignum.o",
        "hol_loader.cmi", "hol_loader.cmo", "hol_loader.cmx", "hol_loader.o",
        "hol_lib_inlined.ml", "hol_lib.cmi", "hol_lib.cmo", "hol_lib.cmx",
        "hol_lib.o", "hol_lib.a", "hol_lib.cmxa",
    }),
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sources(tools, item, fetch, evidence=None):
    archive = tools / item["archive"]
    if not archive.exists():
        if not fetch:
            raise RuntimeError(f"Missing {archive}; pass --fetch to download pinned sources")
        temporary = archive.with_suffix(archive.suffix + ".download")
        with urllib.request.urlopen(item["url"]) as response:
            temporary.write_bytes(response.read())
        if digest(temporary) != item["sha256"]:
            temporary.unlink()
            raise RuntimeError(f"Downloaded archive hash mismatch: {item['archive']}")
        temporary.replace(archive)
    if digest(archive) != item["sha256"]:
        raise RuntimeError(f"Archive hash mismatch: {archive}")
    destination = tools / item["directory"]
    if destination.is_symlink():
        raise RuntimeError(f"Pinned source root is a symlink: {destination}")
    allowed = next((GENERATED_FILES[key] for key in GENERATED_FILES
                    if item["directory"] == LOCK[key]["directory"]), frozenset())
    original_paths, source_hashes, generated_hashes = set(), {}, {}
    with tarfile.open(archive) as source:
        members = source.getmembers()
        for member in members:
            relative = Path(member.name)
            if (relative.is_absolute() or ".." in relative.parts or not relative.parts
                    or relative.parts[0] != item["directory"] or relative in original_paths):
                raise RuntimeError(f"Unsafe or duplicate archive member: {member.name}")
            if not (member.isfile() or member.isdir() or member.issym()):
                raise RuntimeError(f"Unsupported archive member: {member.name}")
            original_paths.add(relative)
        if not destination.exists():
            if not hasattr(tarfile, "data_filter"):
                raise RuntimeError("Use Python 3.12+ for safe archive extraction")
            source.extractall(tools, filter="data")
        # Every original entry must match, including directories: checking only
        # leaf files would allow a replaced ancestor to redirect source reads.
        for member in members:
            path = tools / member.name
            relative = path.relative_to(destination).as_posix()
            if path != destination and not path.parent.resolve().is_relative_to(destination):
                raise RuntimeError(f"Pinned source path escapes its root: {path}")
            if member.isfile():
                original = source.extractfile(member).read()
                if not path.is_file() or path.is_symlink() or path.read_bytes() != original:
                    raise RuntimeError(f"Pinned source changed: {path}")
                source_hashes[relative] = hashlib.sha256(original).hexdigest()
            elif member.issym():
                if not path.is_symlink() or os.readlink(path) != member.linkname:
                    raise RuntimeError(f"Pinned source symlink changed: {path}")
                if not path.resolve().is_relative_to(destination):
                    raise RuntimeError(f"Pinned source symlink escapes its root: {path}")
                source_hashes[relative] = {"symlink": member.linkname}
            elif path.is_symlink() or not path.is_dir():
                raise RuntimeError(f"Pinned source directory changed: {path}")
        expected = original_paths | {p for relative in original_paths for p in relative.parents
                                     if p != Path(".")}
        actual = {p.relative_to(tools) for p in destination.rglob("*")} | {Path(item["directory"])}
        for relative in sorted(actual - expected):
            name = relative.relative_to(item["directory"]).as_posix()
            path = tools / relative
            if name not in allowed or path.is_symlink() or not path.is_file():
                raise RuntimeError(f"Unexpected file or directory in pinned source tree: {path}")
            generated_hashes[name] = digest(path)
    if evidence is not None:
        evidence.update(archive_sha256=item["sha256"], source_sha256=source_hashes,
                        allowed_generated_files=sorted(allowed), generated_sha256=generated_hashes)
    return destination


def unchanged_inputs(record, before, after):
    for path, field in ((Path(__file__), "checker_sha256"), (HERE / "lock.json", "lock_sha256")):
        if digest(path) != record[field]:
            raise RuntimeError(f"Replay checker or lock changed during replay: {path}")
    for key in before:
        for field in ("archive_sha256", "source_sha256", "allowed_generated_files"):
            if before[key][field] != after[key][field]:
                raise RuntimeError(f"Pinned source inventory changed during replay: {key}")


def stop_group(process):
    """Stop the build/proof and any descendants in its dedicated process group."""
    try:
        os.killpg(process.pid, signal.SIGTERM)
    except ProcessLookupError:
        return
    try:
        process.wait(timeout=5)
    except subprocess.TimeoutExpired:
        pass
    # The parent may have exited while a descendant ignored SIGTERM.
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    process.wait()


def run(command, cwd, env, log, timeout):
    with log.open("wb") as output:
        process = subprocess.Popen(command, cwd=cwd, env=env, stdout=output,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            result = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired as error:
            stop_group(process)
            raise RuntimeError(f"Command timed out after {timeout}s; see {log}") from error
        except BaseException:
            stop_group(process)
            raise
    if result:
        raise RuntimeError(f"Command exited {result}; see {log}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tools", type=Path, default=ROOT / ".tools/crypto-reuse/curves")
    parser.add_argument("--output", type=Path, default=ROOT / "target/crypto-reuse-curves")
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--prepare-only", action="store_true")
    parser.add_argument("--timeout-seconds", type=int, default=3600,
                        help="Maximum duration of each build/replay step (default: 3600)")
    args = parser.parse_args()
    if args.timeout_seconds <= 0:
        parser.error("--timeout-seconds must be positive")
    tools, output = args.tools.resolve(), args.output.resolve()
    tools.mkdir(parents=True, exist_ok=True)
    output.mkdir(parents=True, exist_ok=True)
    receipt = output / "receipt.json"
    receipt.unlink(missing_ok=True)
    started = time.time()
    record = {"schema": 1, "passed": False,
              "scope": "Upstream ARM64 X25519 object proof only; no production linkage or erasure theorem",
              "lock_sha256": digest(HERE / "lock.json"),
              "checker_sha256": digest(Path(__file__)),
              "step_timeout_seconds": args.timeout_seconds,
              "source_revisions": {key: LOCK[key]["revision"]
                                   for key in ("s2n_bignum", "hol_light")}}
    try:
        before = {"s2n_bignum": {}, "hol_light": {}}
        s2n = sources(tools, LOCK["s2n_bignum"], args.fetch, before["s2n_bignum"])
        hol = sources(tools, LOCK["hol_light"], args.fetch, before["hol_light"])
        record["source_inputs"] = before
        if args.prepare_only:
            print("Pinned source archives and extracted files verified; proofs not run.")
            return 0
        env = dict(os.environ, HOLDIR=str(hol), HOLLIGHT_DIR=str(hol))
        # Additional source search paths or injected Makefiles are not part of
        # either authenticated archive and must not affect the fixed recipes.
        for key in ("HOLLIGHT_LOAD_PATH", "MAKEFILES", "MAKEFLAGS", "MFLAGS"):
            env.pop(key, None)
        for program in ("ocaml", "ocamlc", "ocamlopt", "ocamlopt.byte", "ocamlfind", "camlp5r", "clang"):
            executable = shutil.which(program)
            if executable is None:
                raise RuntimeError(f"Missing {program}; activate the isolated HOL Light dependency environment")
            record.setdefault("tools", {})[program] = {
                "path": executable, "sha256": digest(Path(executable).resolve())}
        # Source checks do not authenticate cached compiled modules. Rebuild
        # the trusted kernel/parser rather than accepting earlier products.
        run(["make", "clean"], hol, env, output / "hol-clean.log", args.timeout_seconds)
        run(["make", "HOLLIGHT_USE_MODULE=1", "hol.sh", "hol_lib.cmxa"],
            hol, env, output / "hol-build.log", args.timeout_seconds)
        # Force a fresh compilation and theorem replay; never accept an old .correct.
        target = s2n / "arm" / LOCK["target"]
        target.unlink(missing_ok=True)
        target.with_suffix(".native").unlink(missing_ok=True)
        target.with_suffix(".o").unlink(missing_ok=True)
        native_target = str(Path(LOCK["target"]).with_suffix(".native"))
        run(["make", native_target, *LOCK["make_overrides"]], s2n / "arm", env,
            output / "proof-build.log", args.timeout_seconds)
        object_bytes = target.with_suffix(".o").read_bytes()
        if (object_bytes[:6] != b"\x7fELF\x02\x01"
                or int.from_bytes(object_bytes[18:20], "little") != 183):
            raise RuntimeError("Expected little-endian ARM64 ELF object")
        executable_hashes = {str(path): digest(path) for path in
                             (target.with_suffix(".o"), target.with_suffix(".native"))}
        run(["../tools/run-proof.sh", native_target, LOCK["target"]], s2n / "arm",
            env, output / "proof-run.log", args.timeout_seconds)
        log = output / "x25519-proof.log"
        shutil.copyfile(target, log)
        proof_text = log.read_text(errors="replace")
        # run-proof.sh redirects native stderr to the wrapper's log, not the
        # .correct stdout file. Neither channel may contain a failure marker.
        proof_stderr = (output / "proof-run.log").read_text(errors="replace")
        if re.search(r"error:|exception:", proof_text + proof_stderr, re.IGNORECASE):
            raise RuntimeError("Upstream proof log contains an error/exception")
        for theorem in LOCK["required_theorems"]:
            if not re.search(r"^val " + re.escape(theorem) + r" : thm =", proof_text, re.MULTILINE):
                raise RuntimeError(f"Missing printed theorem: {theorem}")
        if "Running time:" not in proof_text:
            raise RuntimeError("Missing completed upstream proof footer")
        # Upstream footer calls Hol_lib.check_axioms before printing theorem statements.
        after = {"s2n_bignum": {}, "hol_light": {}}
        sources(tools, LOCK["s2n_bignum"], False, after["s2n_bignum"])
        sources(tools, LOCK["hol_light"], False, after["hol_light"])
        unchanged_inputs(record, before, after)
        record["source_outputs"] = after
        for path, expected in executable_hashes.items():
            if digest(Path(path)) != expected:
                raise RuntimeError(f"Proof executable/object changed during replay: {path}")
        for tool in record["tools"].values():
            if digest(Path(tool["path"]).resolve()) != tool["sha256"]:
                raise RuntimeError(f"Tool changed during replay: {tool['path']}")
        record.update(passed=True, theorems=LOCK["required_theorems"],
                      object_target=LOCK["object_target"],
                      object_sha256=digest(target.with_suffix(".o")),
                      proof_executable_sha256=digest(target.with_suffix(".native")),
                      object_path=str(target.with_suffix(".o")))
    except KeyboardInterrupt:
        record["failure"] = "Replay interrupted; no proof acceptance"
        print(record["failure"], file=sys.stderr)
    except (RuntimeError, OSError, subprocess.SubprocessError) as error:
        record["failure"] = str(error)
        print(str(error), file=sys.stderr)
    finally:
        record["elapsed_seconds"] = round(time.time() - started, 3)
        record["logs"] = {path.name: digest(path) for path in output.glob("*.log")}
        # A preparation-only operation deliberately produces no proof receipt.
        if not args.prepare_only:
            receipt.write_text(json.dumps(record, indent=2) + "\n")
    if record["passed"]:
        print(f"Passed pinned ARM64 X25519 theorem replay: {receipt}")
    return 0 if record["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
