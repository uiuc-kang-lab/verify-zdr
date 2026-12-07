"""Check the actual stopped game returns against the two private-choice marginal ballots."""
import argparse
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SHARED = HERE.parent / "shared-responder-v2"
sys.path.insert(0, str(SHARED))
import check_response_receiver_origin as previous

RECEIVER = SHARED / "response-receiver-origin-evidence.json"
RECEIVER_SHA = "0595bcd9cc57d9f34a23998efab9285be2769f20db6ebc3cba7df2bfbb791f4f"
CHOICE = HERE / "evidence.json"
CHOICE_SHA = "c615bb116984bd41822128bbd156a669f3646290aca3f6f6aa7ba0c7442db5a8"
APP_EXPORTS = "a07e4abe458852131670d7b98082aaf4a8fc0950aa561ed3c55094c86c337959"
JOURNAL_EXPORTS = "1258484f419101e7e377c8a442b438ec054def3b77a5d6ad0b058dcfadc03119"
BRIDGE_BODIES = 9
CONTROLS = {
    "credit_another_public_socket": ("source_return", "Some(Header{address, requested:n as nat, bytes})",
                                     "Some(Header{address:address^1, requested:n as nat, bytes})"),
    "vote_on_an_earlier_return_after_a_stop": (
        "before_round", "if ordinal<history.len() {Some(history[ordinal as int])} else {None}",
        "if ordinal<history.len() {Some(history[ordinal as int])} else if history.len()>0 {Some(history.last())} else {None}"),
}
sha = previous.application.sha


def authenticate(path, digest):
    if sha(path) != digest:
        raise ValueError("different pinned evidence " + path.name)
    record = json.loads(path.read_text())
    for name, expected in record["source_sha256"].items():
        if sha(ROOT / name) != expected:
            raise ValueError("different recorded source " + name)
    return record


def imports(work, cache, verus, profile, lower, receipt):
    names = previous.stopped.previous.application_imports(lower["dependency_closure"])
    if names != profile["imported_crates"]:
        raise ValueError("different application dependency graph")
    manifest = previous.stopped.previous.manifest
    journal = previous.stopped.previous.NAME
    if cache is not None:
        exports, journals = cache / "applications/exports", cache / "journals"
        if (manifest(exports, lower["dependency_closure"]) != APP_EXPORTS
                or manifest(journals, [journal]) != JOURNAL_EXPORTS):
            raise ValueError("changed cached application or response-journal compiler outputs")
    else:
        apps = work / "applications"
        nodes, counts, affected = previous.stage_lower(apps, lower)
        if (previous.handoff.identity.tree_manifest(nodes, affected) != receipt["application_trees_sha256"]
                or {name:counts[name] for name in affected} != receipt["application_verified"]):
            raise ValueError("different registered application graph")
        previous.compile_lower(apps, nodes, counts, affected, verus, None)
        exports = apps / "exports"
        journals = work / "journals"
        count, digest = previous.compile_calibration(journals, verus, exports, names, profile)
        if count != receipt["response_calibration_verified"] or digest != receipt["response_round_source_sha256"]:
            raise ValueError("different registered response-journal verification")
    return exports, journals, names


def check(verus_work, cache):
    parent = authenticate(RECEIVER, RECEIVER_SHA)
    choice = authenticate(CHOICE, CHOICE_SHA)
    _, profile, lower = previous.authenticated_inputs()
    if (parent["stopped_response_game_sha256"] != previous.BASE_SHA
            or choice["parent_tool_record_sha256"] != previous.BASE_SHA
            or parent["issued_game_sha256"] != lower["issued_game_sha256"]
            or any(any(r[k] != lower[k] for k in ("tools_sha256","rustc_sha256")) for r in (parent,choice))):
        raise ValueError("different issued game or checked toolchain")
    verus = previous.handoff.route.qualified_tools(lower)
    exports, journals, names = imports(verus_work, cache, verus, profile, lower, parent)
    game = previous.game
    staged = verus_work / "game"
    staged.mkdir()
    entry = game.stage(staged, SHARED)
    observer = entry.with_name(game.CONCRETE)
    previous.receiver.observer(observer)
    if sha(observer) != parent["concrete_observer_source_sha256"]:
        raise ValueError("different registered response observer in the game")
    valid_anchor = "&&& c.initial_header()==self.published() && self.socket()==c.socket"
    content = observer.read_text()
    if content.count(valid_anchor) != 1:
        raise ValueError("ambiguous real publication contract")
    observer.write_text(content.replace(valid_anchor, valid_anchor + "\n        &&& !self.published() ==> self.data().len()==0"))
    folder = entry.parent.parent / HERE.name
    folder.mkdir()
    bridge = folder / "registered.rs"
    shutil.copyfile(HERE / bridge.name, bridge)
    choice_file = folder / "choice.rs"
    shutil.copyfile(HERE / choice_file.name, choice_file)
    # Re-export the same finite distribution operations used in the original
    # theorem so its caller can state the exact weighted marginal identities.
    finite_use = "use finite::{Law, expectation, weight};"
    content = choice_file.read_text()
    if content.count(finite_use) != 1:
        raise ValueError("ambiguous finite law import")
    choice_file.write_text(content.replace(finite_use, "pub " + finite_use))

    def compiler_flags(name):
        flags = previous.flags_for(verus, exports, name, names, staged)
        journal = previous.stopped.previous.NAME
        flags.extend(["-L",f"dependency={journals}","--extern",f"{journal}={journals}/lib{journal}.rlib",
                      "--import",f"{journal}={journals}/{journal}.vir"])
        return flags

    game_vir = staged / (game.NAME + ".vir")
    verify = game.issued.base.strict
    game_count = verify([*compiler_flags(game.NAME),"--no-cheating","--compile","--export",game_vir,entry],staged)
    if game_count != parent["issued_game_verified"]:
        raise ValueError("different number of registered game bodies: " + str(game_count))
    # Compile each theorem in its own crate, then check the bridge against both
    # public verifier exports. None of their proved internals are in scope here.
    choice_name = "response_header_choice"
    choice_vir = staged / (choice_name + ".vir")
    choice_count = verify([verus,"--crate-name",choice_name,"--crate-type","lib","--num-threads","1",
                           "--triggers-mode","silent","--out-dir",staged,"--no-cheating","--compile",
                           "--export",choice_vir,choice_file],staged)
    if choice_count != choice["strict_source_bodies_including_frame_and_finite_law"]:
        raise ValueError("different number of finite choice bodies: " + str(choice_count))
    ballot = staged / "registered_response_choice.rs"
    ballot.write_text('#[cfg(verus_keep_ghost)] #[path="proof/response-header-choice/registered.rs"] pub mod registered;\n')
    flags = compiler_flags("registered_response_choice")
    flags.extend(["-L",f"dependency={staged}"])
    for dep, vir in [(game.NAME,game_vir),(choice_name,choice_vir)]:
        flags.extend(["--extern",f"{dep}={staged}/lib{dep}.rlib","--import",f"{dep}={vir}"])
    count = verify([*flags,"--no-cheating","--compile",ballot],staged)
    if count != BRIDGE_BODIES:
        raise ValueError("different number of registered header-choice bodies: " + str(count))

    original = bridge.read_text()
    for name,(method,old,new) in CONTROLS.items():
        if original.count(old)!=1:
            raise ValueError("ambiguous control " + name)
        try:
            bridge.write_text(original.replace(old,new))
            rc, note = game.issued.base.checked([*flags,"--verify-only-module","registered",
                                                 "--verify-function",method,ballot], staged)
        finally:
            bridge.write_text(original)
        if (rc!=1 or not re.search(r"verification results:: 0 verified, 1 errors? \(partial verification",note)
                or not re.search(r"error: (postcondition not satisfied|assertion failed)",note)
                or str(bridge)+":" not in note):
            raise ValueError("unexpected source-control outcome: " + name + "\n" + note)

    return {
        "schema":"v2-registered-response-choice/v1",
        "receiver_evidence_sha256":RECEIVER_SHA, "choice_evidence_sha256":CHOICE_SHA,
        "source_sha256":{str(p.relative_to(ROOT)):sha(p) for p in (Path(__file__).resolve(), HERE/"registered.rs")},
        "staged_game_root_sha256":sha(entry), "strengthened_return_contract_sha256":sha(observer), "exported_finite_choice_source_sha256":sha(choice_file),
        "optional_cache_sha256":{"application_exports":APP_EXPORTS,"response_journal_exports":JOURNAL_EXPORTS},
        "tools_sha256":parent["tools_sha256"], "rustc_sha256":parent["rustc_sha256"],
        "strict_joint_bodies":game_count+choice_count+count, "registered_game_bodies":game_count, "choice_bodies":choice_count,
        "joined_root_sha256":sha(ballot), "registered_bridge_bodies":BRIDGE_BODIES,
        "rejected_changes":sorted(CONTROLS),
        "scope":[
            "One predeclared ordinal of each independently retained history. A stop before it, Idle, and unrelated public events reject; later rounds cannot replace it. A sample with no attached registered return keeps its actual public outcome and full weight.",
            "On a published body in the prior public interval, the nominated full prefix is exactly its common prefix. On a refusal, an address/count mismatch or an incomplete nominated prefix, normalization yields absence.",
            "The returned wire sample supplies its own public socket, requested count and first header bytes; private poll traffic does not enter the ballot.",
            "On publication the source witness uses the actual handler's response record after its ten-byte prefix; the committed bytes encode the capped selected size.",
            "The caller still establishes both actual marginal laws, the same admissible environment and pre-draw menu and bit, and the ideal policy's complete timely information and fork coverage.",
            "Associating a public socket number with a particular connection generation outside the modeled run is an additional obligation.",
        ],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qualified-work", type=Path,
                        help="reuse the authenticated application and journal exports of the registered receiver graph")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="registered-response-choice-") as scratch:
        record = check(Path(scratch),args.qualified_work.resolve() if args.qualified_work else None)
    print(json.dumps(record,indent=2,sort_keys=True))
