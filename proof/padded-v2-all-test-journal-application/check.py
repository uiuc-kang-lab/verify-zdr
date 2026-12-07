"""Replay the conditional all-terminal-test journal application bound."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import tempfile


HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PARENT = PROOF / "padded-v2-original-packet-view-distance"
PARENT_SHA256 = "27f8290ed6cb316869b409ce719ff6c2a9d8ac3eac50830657c4683f74a39a9a"
PROMPT = PROOF / "padded-prompt-acceptance/check.py"
STRICT = ["--no-cheating", "--compile"]
MODULES = ("transport", "bound")
CONTROLS = (
    ("transport", "qualifies", "negate_the_canonical_absence_score",
     "right_missing: |_:M,h:timed::History<Q,V>| test(tape,h)",
     "right_missing: |_:M,h:timed::History<Q,V>| !test(tape,h)"),
    ("bound", "normalize", "omit_the_original_ideal_arm_denominator",
     "(b.packet.precision * b.packet.roster) * (b.real.total * b.ideal.total)",
     "(b.packet.precision * b.packet.roster) * b.real.total"),
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parent_stage(work, boundary, roster):
    receipt = PARENT / "evidence.json"
    raw_receipt = receipt.read_bytes()
    if hashlib.sha256(raw_receipt).hexdigest() != PARENT_SHA256:
        raise ValueError("changed original packet proof receipt")
    previous = json.loads(raw_receipt)
    parent = PARENT / "check.py"
    raw_source = parent.read_bytes()
    if (previous["strict_flags"] != STRICT or previous["verified_joined_graph"] <= 0
            or previous["article_threads"] != 1
            or previous["inputs_sha256"].get(str(parent.relative_to(ROOT)))
                != hashlib.sha256(raw_source).hexdigest()):
        raise ValueError("unexpected original packet proof inputs")
    for path, expected in previous["inputs_sha256"].items():
        if sha(ROOT / path) != expected:
            raise ValueError(f"changed original packet proof input: {path}")

    # The predecessor keeps staging in check(). Execute its exact setup
    # through its first authentication and return before running verification.
    source = raw_source.decode("utf-8")
    marker = "\n    if focus:\n"
    if source.count(marker) != 1:
        raise ValueError("changed original packet stage anchor")
    setup, _ = source.split(marker)
    if not setup.endswith("    authenticate()\n"):
        raise ValueError("original packet stage must finish authenticating")
    setup += "    return lib, flags, pins, exports, identity, verifier, authenticate\n"
    namespace = {"__file__": str(parent), "__name__": "original_packet_stage"}
    exec(compile(setup, str(parent), "exec"), namespace)
    lib, flags, pins, exports, identity, verifier, authenticate = namespace["check"](work, boundary, roster, None)
    if (pins != previous["inputs_sha256"] or exports != previous["exports_sha256"]
            or identity != previous["toolchain"] or flags[flags.index("--num-threads")+1] != "1"):
        raise ValueError("staging differs from the verified original packet graph")
    pins[str(receipt.relative_to(ROOT))] = PARENT_SHA256
    return lib, flags, pins, exports, identity, verifier, authenticate


def check(work, boundary, roster, focus, function, focus_rlimit):
    lib, flags, pins, exports, identity, verifier, authenticate = parent_stage(work, boundary, roster)
    pins[str((HERE / "check.py").relative_to(ROOT))] = sha(HERE / "check.py")
    modules = ("transport",) if focus == "transport" else MODULES
    for module in modules:
        source = HERE / (module + ".rs")
        target = lib.with_name(source.name)
        if target.exists():
            raise ValueError(f"duplicate staged module: {module}")
        snapshot = source.read_bytes()
        pins[str(source.relative_to(ROOT))] = hashlib.sha256(snapshot).hexdigest()
        target.write_bytes(snapshot)
    with lib.open("a") as output:
        output.writelines(f"pub mod {module};\n" for module in modules)
    authenticate()
    if focus:
        partial = [*flags, "--verify-only-module", focus, "--multiple-errors", "8"]
        partial[partial.index("--rlimit")+1] = str(focus_rlimit)
        if function:
            partial += ["--verify-function", function]
        code, output = verifier.run([*partial, lib], work)
        if code:
            raise ValueError(output[-21000:])
        authenticate()
        return output.strip()

    reject = runpy.run_path(str(PROMPT))["require_rejection"]
    control_flags = list(flags)
    control_flags[control_flags.index("--rlimit")+1] = "5"
    rejected = [
        reject(verifier, [*control_flags, "--verify-only-module", module, "--verify-function", function, lib],
               work, lib.with_name(module + ".rs"), label, function, old, new)
        for module, function, label, old, new in CONTROLS
    ]
    count = verifier.strict([*flags, *STRICT, lib], work)
    authenticate()
    return {"verified_joined_graph": count, "strict_flags": STRICT, "article_threads": 1,
            "rejected": rejected, "toolchain": identity, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", choices=MODULES)
    parser.add_argument("--function")
    parser.add_argument("--focus-rlimit", type=int, default=3)
    args = parser.parse_args()
    if args.function and not args.focus:
        parser.error("--function requires --focus")
    if args.focus_rlimit <= 0:
        parser.error("--focus-rlimit must be positive")
    with tempfile.TemporaryDirectory(prefix="padded-v2-all-test-journal-application-") as temp:
        result = check(Path(temp), args.boundary.resolve(), args.roster.resolve(),
                       args.focus, args.function, args.focus_rlimit)
        print(result if args.focus else json.dumps(result, indent=2, sort_keys=True))
