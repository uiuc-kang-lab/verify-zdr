#!/usr/bin/env python3
"""Replay pinned RustCrypto wrapper proofs; never authorize the deployed service.

Bootstrap is deliberately separate. Commands use argv arrays, not shell eval.
An unsigned local receipt describes a successful development comparator run,
not upstream's isolated CI experiment or a certificate for another executable.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
SCHEMA = "zdr.crypto-reuse-replay.v1"
LOCK_SCHEMA = "zdr.crypto-reuse-lock.v1"
SCOPE = "upstream-wrapper-only"
MODE = "local-development-unsandboxed"
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
PROFILE = {"architecture": "x86_64", "target": "x86_64-unknown-none",
           "cpu": "x86-64-v1", "layout": "upstream-fixed-address-image"}
LIMITATIONS = [
    "Local comparator uses fake-landrun; upstream's isolated CI is not reproduced.",
    "Kernel replay checks the actual exported challenge. Its correspondence to pinned source assumes "
    "faithful local elaboration and intact compiled artifacts and Lake cache/trace state; "
    "a fresh isolated challenge rebuild is not established.",
    "Theorems concern the pinned upstream wrapper bytes and their stated machine/call hypotheses.",
    "No deployed-service adapter, ELF mapping, erasure, or service security theorem is established.",
    "Lean kernel, comparator, exporter, machine specification, and host execution remain trusted.",
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def read_json(path):
    def distinct(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, f"Duplicate JSON key: {key}")
            result[key] = value
        return result
    return json.loads(Path(path).read_text(), object_pairs_hook=distinct)


def capture(command, cwd=None, env=None):
    return subprocess.check_output(command, cwd=cwd, env=env, text=True,
                                   stderr=subprocess.STDOUT, timeout=60).strip()


def load_lock(path):
    lock = read_json(path)
    require(lock.get("schema") == LOCK_SCHEMA, "Unsupported lock schema")
    require(lock.get("scope") == SCOPE, "Lock must describe upstream wrappers only")
    require(lock.get("profile") == PROFILE, "Wrong architecture or build profile")
    require(lock.get("permitted_axioms") == AXIOMS, "Unexpected permitted axioms")
    for name in ("upstream", "x86", "x86proofs", "comparator", "lean4export"):
        require(re.fullmatch(r"[0-9a-f]{40}", lock["repositories"][name]["commit"]) is not None,
                f"Repository must have a full commit pin: {name}")
    require(lock.get("lean_toolchain") == "leanprover/lean4:v4.34.0", "Unexpected Lean toolchain")
    require(lock.get("rust_toolchain") == "1.98.1", "Unexpected wrapper Rust toolchain")
    require(set(lock.get("suites", {})) == {"Sha2", "ChaCha20Poly1305"}, "Unexpected suite set")
    for suite, data in lock["suites"].items():
        names = data["theorem_names"]
        require(names and len(set(names)) == len(names), f"Empty or repeated theorem set: {suite}")
        require(all(n.startswith(suite + ".Statements.") for n in names), "Wrong theorem namespace")
    return lock


def git_snapshot(path, commit, require_submodules=False):
    """Fingerprint all tracked inputs, rejecting a dirty or substituted checkout."""
    path = Path(path).resolve()
    git = ["git", "--no-replace-objects", "-C", str(path)]
    top = Path(capture(git + ["rev-parse", "--show-toplevel"])).resolve()
    require(top == path, f"Not the root of the pinned checkout: {path}")
    actual = capture(git + ["rev-parse", "HEAD"])
    require(actual == commit, f"Wrong repository commit: {path}: {actual}")
    require(capture(git + ["diff", "--no-ext-diff", "--name-only", "HEAD", "--"]) == "",
            f"Tracked source modified: {path}")
    # Build/cache files are git-ignored. Extra source/config files are not an
    # accepted change to the reviewed checkout, even if they appear harmless.
    require(capture(git + ["ls-files", "--others", "--exclude-standard"]) == "",
            f"Untracked source in pinned checkout: {path}")
    # Read the committed tree, not index blob IDs or stat-cache assertions.
    # assume-unchanged/skip-worktree and clean filters can hide altered bytes
    # from git diff; each raw working file must match the committed blob.
    raw = subprocess.check_output(git + ["ls-tree", "-r", "-z", "--full-tree", "HEAD"], timeout=60)
    entries = [p.decode().split("\t", 1) for p in raw.split(b"\0") if p]
    require(bool(entries), f"Empty repository: {path}")
    hashes, submodules = {}, {}
    for metadata, relative in sorted(entries):
        mode, object_type, object_id = metadata.split()
        source = path / relative
        if mode == "160000":
            if (source / ".git").exists():
                submodules[relative] = git_snapshot(source, object_id, require_submodules)
            else:
                require(not require_submodules, f"Uninitialized extraction dependency: {source}")
                submodules[relative] = {"commit": object_id, "initialized": False}
            continue
        require(source.is_file() and not source.is_symlink(), f"Missing or symlinked input: {source}")
        require(object_type == "blob" and mode in ("100644", "100755"),
                f"Unsupported tracked input: {source}")
        with source.open("rb") as stream:
            stat = os.fstat(stream.fileno())
            require(bool(stat.st_mode & 0o111) == (mode == "100755"), f"Source mode changed: {source}")
            blob_hash = hashlib.sha1(f"blob {stat.st_size}\0".encode())
            source_hash = hashlib.sha256()
            size = 0
            for block in iter(lambda: stream.read(1024 * 1024), b""):
                size += len(block)
                blob_hash.update(block)
                source_hash.update(block)
        require(size == stat.st_size and blob_hash.hexdigest() == object_id,
                f"Source bytes differ from committed Git blob: {source}")
        hashes[relative] = source_hash.hexdigest()
    return {"path": str(path), "commit": actual, "source_sha256": hashes, "submodules": submodules}


def check_suite(upstream, suite, lock):
    directory = upstream / suite
    expected = lock["suites"][suite]
    config_path = directory / "comparator.config.json"
    require(sha256(config_path) == expected["comparator_config_sha256"], "Comparator config changed")
    config = read_json(config_path)
    require(config == {"challenge_module": suite + ".Statements", "solution_module": suite + ".Proofs",
                       "theorem_names": expected["theorem_names"], "permitted_axioms": AXIOMS,
                       "enable_nanoda": False}, "Comparator theorem/axiom policy changed")
    require((directory / "lean-toolchain").read_text().strip() == lock["lean_toolchain"],
            "Suite Lean toolchain changed")
    for relative, digest in expected["build_profile_sha256"].items():
        require(sha256(directory / relative) == digest, f"Wrapper build profile changed: {suite}/{relative}")
    packages = read_json(directory / "lake-manifest.json")["packages"]
    require({p["name"]: p["rev"] for p in packages} ==
            {n: lock["repositories"][n]["commit"] for n in ("x86", "x86proofs")},
            "Suite dependency pins changed")
    return config


def tool_identity(path, version_command=None, cwd=None, env=None):
    path = Path(path).resolve()
    require(path.is_file(), f"Missing tool: {path}")
    record = {"path": str(path), "sha256": sha256(path)}
    if version_command:
        record["version_command"] = [str(x) for x in version_command]
        record["version"] = capture(version_command, cwd, env)
    return record


def snapshot(upstream, comparator, suites, lock, lock_path, reproduce, env, per_theorem=False):
    pins = lock["repositories"]
    sources = {"upstream": git_snapshot(upstream, pins["upstream"]["commit"]),
               "comparator": git_snapshot(comparator, pins["comparator"]["commit"])}
    exporter = comparator / ".lake/packages/lean4export"
    sources["lean4export"] = git_snapshot(exporter, pins["lean4export"]["commit"])
    configs = {}
    for suite in suites:
        configs[suite] = check_suite(upstream, suite, lock)
        for dep in ("x86", "x86proofs"):
            sources[suite + "/" + dep] = git_snapshot(upstream / suite / ".lake/packages" / dep,
                                                        pins[dep]["commit"], reproduce)
    # Resolve the real toolchain, rather than hashing only an elan dispatcher.
    prefix = Path(capture(["lean", "--print-prefix"], upstream / suites[0], env)).resolve()
    tools = {name: tool_identity(prefix / "bin" / name,
                                [str(prefix / "bin" / name), "--version"], upstream / suites[0], env)
             for name in ("lean", "lake")}
    require(re.search(r"\bversion 4\.34\.0\b", tools["lean"]["version"], re.I), "Wrong Lean version")
    # Lean's kernel/runtime can live in shared libraries; hashing only its small
    # launcher executable would miss a changed native verifier implementation.
    tools["lean_runtime"] = {"prefix": str(prefix), "shared_library_sha256": {
        str(path.relative_to(prefix)): sha256(path) for path in sorted((prefix / "lib").rglob("*"))
        if path.is_file() and (path.suffix in (".dylib", ".dll") or re.search(r"\.so(?:\.|$)", path.name))}}
    tools["comparator"] = tool_identity(comparator / ".lake/build/bin/comparator")
    tools["lean4export"] = tool_identity(exporter / ".lake/build/bin/lean4export")
    tools["fake_landrun"] = tool_identity(comparator / "scripts/fake-landrun.sh")
    if reproduce:
        directory = upstream / suites[0] / "program"
        rustc = Path(capture(["rustup", "which", "rustc"], directory, env))
        tools["rustc"] = tool_identity(rustc, [str(rustc), "-vV"], directory, env)
        require("release: 1.98.1" in tools["rustc"]["version"].splitlines(), "Wrong wrapper Rust compiler")
    return {"lock_sha256": sha256(lock_path), "checker_sha256": sha256(Path(__file__)),
            "scope": SCOPE, "profile": PROFILE, "mode": MODE, "reproduced_build": reproduce,
            "per_theorem": per_theorem,
            "suites": suites, "repositories": sources, "tools": tools, "configs": configs,
            "resources": {"LEAN_NUM_THREADS": env["LEAN_NUM_THREADS"]}}


def config_bytes(inputs, suite, theorems):
    config = dict(inputs["configs"][suite], theorem_names=theorems)
    return (json.dumps(config, indent=2, sort_keys=True) + "\n").encode()


def plan(inputs, upstream, comparator, output):
    lake = inputs["tools"]["lake"]["path"]
    result = []
    for suite in inputs["suites"]:
        directory = str(upstream / suite)
        result.append({"suite": suite, "stage": "proof-library", "cwd": directory,
                       "command": [lake, "build", suite + ".Proofs"]})
        names = inputs["configs"][suite]["theorem_names"]
        partitions = [[name] for name in names] if inputs["per_theorem"] else [names]
        for index, theorems in enumerate(partitions):
            config = output / "configs" / f"{suite}-{index:03}.json"
            result.append({"suite": suite, "stage": "comparator", "cwd": directory,
                           "partition": index, "theorems": theorems,
                           "config": str(config),
                           "config_sha256": hashlib.sha256(config_bytes(inputs, suite, theorems)).hexdigest(),
                           "command": [lake, "env", inputs["tools"]["comparator"]["path"], str(config)]})
        if inputs["reproduced_build"]:
            result.append({"suite": suite, "stage": "extraction", "cwd": str(upstream),
                           "command": ["bash", "ci/check-extraction.sh", suite]})
    return result


def log_name(step):
    suffix = f'-{step["partition"]:03}' if step["stage"] == "comparator" else ""
    return f'{step["suite"]}-{step["stage"]}{suffix}.log'


def write_configs(expected_plan, inputs):
    for step in expected_plan:
        if step["stage"] == "comparator":
            path = Path(step["config"])
            path.parent.mkdir(parents=True, exist_ok=True)
            require(not path.is_symlink(), "Generated config is a symlink")
            path.write_bytes(config_bytes(inputs, step["suite"], step["theorems"]))


def check_log(text, step, inputs):
    """Exit zero alone is insufficient; require completed proof/kernel output."""
    suite, stage = step["suite"], step["stage"]
    lines = text.splitlines()
    if stage == "proof-library":
        require(any(re.fullmatch(r"(?:Build completed successfully|All targets up-to-date) \(\d+ jobs?\)\.", x)
                    for x in lines),
                "Proof library did not report completed build")
        # Statements may contain sorry by design. It is the comparator, not
        # absence of a warning, that establishes the solution has no sorry axiom.
    elif stage == "comparator":
        for marker in ("Building " + suite + ".Statements", "Building " + suite + ".Proofs",
                       "Running Lean default kernel on solution.", "Lean default kernel accepts the solution",
                       "Your solution is okay!"):
            require(lines.count(marker) == 1, "Missing or duplicate comparator marker: " + marker)
        require(lines.index("Lean default kernel accepts the solution") < lines.index("Your solution is okay!"),
                "Comparator success precedes kernel acceptance")
        for module in (suite + ".Statements", suite + ".Proofs"):
            exports = [x for x in lines if x.startswith("Exporting ") and x.endswith(" from " + module)]
            require(len(exports) == 1, "Missing or duplicate theorem export: " + module)
            for theorem in step["theorems"]:
                require(re.search(r"(?<![\w.])" + re.escape(theorem) + r"(?![\w.])", exports[0]),
                        "Comparator omitted target: " + theorem)
        for marker in ("Illegal axiom detected", "kernel rejects", "kernel rejected", "post-check rejects",
                       "statement do not match", "Error while interacting", "error:"):
            require(marker not in text, "Comparator reported failure: " + marker)
    elif stage == "extraction":
        require(lines.count(f"Extracted files for {suite} match the generator") == 1,
                "Missing byte-for-byte extraction comparison")
    else:
        raise ValueError("Unknown proof stage")


def validate_receipt(data, inputs, output, expected_plan):
    require(set(data) == {"schema", "kind", "status", "scope", "mode", "deployed_service_authorized",
                          "limitations", "inputs", "checks", "seconds"}, "Unexpected receipt fields")
    require(data["schema"] == SCHEMA and data["kind"] == "unsigned-local-check" and data["status"] == "pass",
            "Receipt is not a completed local replay")
    require(data["scope"] == SCOPE and data["mode"] == MODE and data["deployed_service_authorized"] is False,
            "Receipt cannot authorize service deployment or isolated CI")
    require(data["limitations"] == LIMITATIONS, "Receipt omitted scope limitations")
    require(data["inputs"] == inputs, "Source, dependency, tool, or profile drift")
    require(len(data["checks"]) == len(expected_plan), "Missing or extra proof steps")
    for actual, expected in zip(data["checks"], expected_plan):
        require(set(actual) == set(expected) | {"exit_code", "log", "log_sha256", "seconds"},
                "Unexpected check fields")
        require(all(actual[k] == v for k, v in expected.items()), "Check command, order, or target changed")
        require(type(actual["exit_code"]) is int and actual["exit_code"] == 0, "Failed proof step")
        name = log_name(expected)
        require(actual["log"] == name, "Unexpected proof log location")
        log = output / name
        require(log.is_file() and not log.is_symlink(), "Missing or symlinked proof log")
        require(sha256(log) == actual["log_sha256"], "Changed proof log")
        if expected["stage"] == "comparator":
            config = Path(expected["config"])
            require(config.is_file() and not config.is_symlink(), "Missing or symlinked comparator config")
            require(sha256(config) == expected["config_sha256"], "Changed theorem partition or axiom policy")
        check_log(log.read_text(), expected, inputs)


def stop_process_group(process):
    """Stop only the session created for this proof step, including children."""
    try:
        os.killpg(process.pid, signal.SIGTERM)
    except ProcessLookupError:
        pass
    try:
        process.wait(timeout=5)
    except subprocess.TimeoutExpired:
        pass
    finally:
        # A child can outlive the parent or ignore SIGTERM. Kill the group even
        # when the parent exited promptly; never target the caller's session.
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.wait()


def run_step(step, output, env, timeout, inputs):
    require(os.name == "posix", "Proof replay requires POSIX process-group cleanup")
    log = output / log_name(step)
    started = time.monotonic()
    print(f'Crypto reuse: {step["suite"]} {step["stage"]}', flush=True)
    with log.open("w") as stream:
        process = subprocess.Popen(step["command"], cwd=step["cwd"], env=env, stdout=stream,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            exit_code = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            stop_process_group(process)
            stream.write("\n[crypto-reuse] proof step exceeded timeout\n")
            exit_code = -1
        except BaseException:
            stop_process_group(process)
            raise
    return dict(step, exit_code=exit_code, log=log.name, log_sha256=sha256(log),
                  seconds=round(time.monotonic() - started, 3))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    parser.add_argument("--comparator", type=Path)
    parser.add_argument("--lock", type=Path, default=HERE / "upstream.lock.json")
    parser.add_argument("--output", type=Path, default=HERE.parents[1] / "target/crypto-reuse")
    parser.add_argument("--suite", action="append", choices=("Sha2", "ChaCha20Poly1305"))
    parser.add_argument("--reproduce-build", action="store_true")
    parser.add_argument("--per-theorem", action="store_true",
                        help="Replay each target separately to bound exporter/kernel peak memory")
    parser.add_argument("--verify-receipt", action="store_true", help="Check existing receipt against current inputs")
    parser.add_argument("--timeout", type=int, default=21600, help="Per-step timeout in seconds")
    args = parser.parse_args(argv)
    upstream, output = args.upstream.resolve(), args.output.resolve()
    comparator = (args.comparator or upstream / ".cache/comparator").resolve()
    suites = args.suite or ["Sha2", "ChaCha20Poly1305"]
    require(len(suites) == len(set(suites)), "Duplicate suite")
    require(args.timeout > 0, "Timeout must be positive")
    output.mkdir(parents=True, exist_ok=True)
    receipt_path = output / "check-receipt.json"
    partial_path = output / "partial-report.json"
    if not args.verify_receipt:
        receipt_path.unlink(missing_ok=True)
        partial_path.unlink(missing_ok=True)
    started = time.monotonic()
    checks, before = [], None
    try:
        lock = load_lock(args.lock)
        env = dict(os.environ)
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_OPTIONS", "RUSTFLAGS", "RUST_ENCODED_RUSTFLAGS"):
            env.pop(key, None)
        env.setdefault("LEAN_NUM_THREADS", "2")
        env.setdefault("LAKE_CACHE_DIR", str(output / "lake-cache"))
        env["LAKE_NO_CACHE"] = "true"
        env["LAKE_ARTIFACT_CACHE"] = "false"
        require(re.fullmatch(r"[1-9][0-9]*", env["LEAN_NUM_THREADS"]), "Invalid Lean thread count")
        before = snapshot(upstream, comparator, suites, lock, args.lock, args.reproduce_build, env, args.per_theorem)
        env["PATH"] = str(Path(before["tools"]["lake"]["path"]).parent) + os.pathsep + env.get("PATH", "")
        env["COMPARATOR_LANDRUN"] = before["tools"]["fake_landrun"]["path"]
        env["COMPARATOR_LEAN4EXPORT"] = before["tools"]["lean4export"]["path"]
        expected_plan = plan(before, upstream, comparator, output)
        if args.verify_receipt:
            validate_receipt(read_json(receipt_path), before, output, expected_plan)
            print(f"Crypto reuse: current inputs and replay evidence match: {receipt_path}")
            return 0
        write_configs(expected_plan, before)
        for step in expected_plan:
            record = run_step(step, output, env, args.timeout, before)
            checks.append(record)
            require(record["exit_code"] == 0,
                    f'Proof step failed ({record["exit_code"]}): {output / record["log"]}')
            check_log((output / record["log"]).read_text(), step, before)
        after = snapshot(upstream, comparator, suites, lock, args.lock, args.reproduce_build, env, args.per_theorem)
        require(before == after, "Inputs changed during proof replay")
        data = {"schema": SCHEMA, "kind": "unsigned-local-check", "status": "pass", "scope": SCOPE,
                "mode": MODE, "deployed_service_authorized": False, "limitations": LIMITATIONS,
                "inputs": before, "checks": checks, "seconds": round(time.monotonic() - started, 3)}
        validate_receipt(data, before, output, expected_plan)
        receipt_path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
        print(f"Crypto reuse: upstream wrapper proof replay passed: {receipt_path}")
        return 0
    except (ValueError, OSError, KeyError, subprocess.SubprocessError) as error:
        if not args.verify_receipt:
            partial_path.write_text(json.dumps({"schema": SCHEMA, "status": "incomplete", "scope": SCOPE,
                "mode": MODE, "deployed_service_authorized": False, "error": str(error), "inputs": before,
                "completed_checks": checks, "seconds": round(time.monotonic() - started, 3)},
                indent=2, sort_keys=True) + "\n")
        print(f"Crypto reuse: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
