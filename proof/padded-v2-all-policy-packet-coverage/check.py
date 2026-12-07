"""Check compositional all-policy coverage of original terminal packet cuts."""
import argparse
import json
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
ARM = PROOF / "padded-v2-optional-ticket-arm/check.py"
APP = PROOF / "padded-v2-optional-ticket-application/optional_application.rs"
ALL_APP = PROOF / "padded-v2-all-policy-optional-application"
PARENT = ALL_APP / "evidence.json"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
PACKET = HERE / "packet_coverage.rs"
CUTS = HERE / "policy_cuts.rs"
JOIN = HERE / "covered_arm.rs"
CONTROLS = (
    (PACKET, "ignore_initial_original_row", "original_is_terminal_covered",
     "        &&& original(row)\n", ""),
    (CUTS, "allow_an_unlicensed_missing_ticket", "licensed_absence",
     "                    &&& (c.guide.licensed_stop)(model,h,a,t.0)\n", ""),
    (PACKET, "exclude_stop_from_terminal_admissibility", "all_choices_terminal_admissible",
     "    action.is_none() || permitted(host::host_view(h), action.unwrap())\n",
     "    action.is_some() && permitted(host::host_view(h), action.unwrap())\n"),
)


def check(work, boundary, roster, focus):
    lib, flags, pins, exports, identity, verifier, authenticate = runpy.run_path(str(ARM))["stage"](
        work, boundary, roster)
    sha = runpy.run_path(str(RANK))["sha"]
    parent = json.loads(PARENT.read_bytes())
    if parent["toolchain"] != identity or parent["exports_sha256"] != exports:
        raise ValueError("wrong qualified verifier or exports for original optional-ticket application")
    for name, digest in parent["inputs_sha256"].items():
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting proof input: {name}")
    for source in (PARENT, HERE / "check.py", PACKET, CUTS, JOIN):
        pins[str(source.relative_to(ROOT))] = sha(source)
    authenticate()
    parent_check = runpy.run_path(str(ALL_APP / "check.py"))
    modules = (APP, *(parent_check[name] for name in ("MIX", "OPT", "PAIR", "ACTIONS", "UNIFORM")),
               parent_check["SELECTED"] / "soundness.rs", parent_check["ALL_POLICY"] / "all_policy.rs",
               parent_check["SOURCE"], PACKET, CUTS, JOIN)
    with lib.open("a") as stream:
        for source in modules:
            if pins.get(str(source.relative_to(ROOT))) != sha(source):
                raise ValueError(f"unpinned staged source: {source}")
            dest = lib.with_name(source.name)
            if dest.exists():
                raise ValueError(f"duplicate staged source: {source.name}")
            shutil.copyfile(source, dest)
            stream.write(f"pub mod {source.stem};\n")
    if focus:
        messages = []
        for source in (PACKET, CUTS, JOIN):
            code, output = verifier.run([*flags, "--verify-only-module", source.stem, lib], work)
            if code:
                raise ValueError(output[-20000:])
            messages.append(output.strip())
        authenticate()
        return "\n".join(messages)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [reject(verifier, [*flags, "--verify-only-module", source.stem, "--verify-function", method, lib],
                       work, lib.with_name(source.name), name, method, old, new)
                for source, name, method, old, new in CONTROLS]
    strict = ["--no-cheating", "--compile"]
    count = verifier.strict([*flags, *strict, lib], work)
    authenticate()
    return {"verified_joined_graph": count, "rejected": rejected, "article_threads": 1,
            "strict_flags": strict, "toolchain": identity, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-all-policy-packet-coverage-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
