"""Verify actual V2 request-packet submissions followed by their next public read."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "response-token-budget"))
import check_retained as parent

METHODS = ("Sessions::submit", "Sessions::progress")
ARMS = {"owned_application": "combined", "committed_application": "private/v2/committed_application"}


def qualify_state(graph):
    previous = parent.registered.authenticate(parent.HERE / "continuity-evidence.json", parent.TRANSPORT_RECORD)
    api = parent.receiver
    _, _, lower = api.authenticated_inputs()
    exports = graph / "applications/exports"
    if api.stopped.previous.manifest(exports, lower["dependency_closure"]) != previous["application_exports_sha256"]:
        raise ValueError("unrecognized V2 application exports")
    return previous, lower, exports


def stage(graph, name, work):
    previous, lower, exports = qualify_state(graph)
    api = parent.receiver
    source = graph / "applications" / ARMS[name]
    if api.handoff.identity.prior.source_tree(source) != previous["application_trees_sha256"][name]:
        raise ValueError("unrecognized V2 application sources for " + name)
    shutil.copytree(source, work, dirs_exist_ok=True)
    root = work / (name + ".rs")
    root.write_text(root.read_text() + "\npub mod request_cut; pub mod stock_cli; pub mod stock_input; pub mod deadline;\n")
    steps = work / "application_steps.rs.in"
    once = parent.continuity.replace_once
    # Both refinements change only specifications on the original methods.
    src = once(steps.read_text(),"&&& w.order().cut()==final(self).log() && w.order().cut().len()==old(self).log().len()+1",
        "&&& w.request_write().part()==Part::Header && w.request_write().cursor()==0\n"
        "                &&& w.order().cut()==final(self).log() && w.order().cut().len()==old(self).log().len()+1")
    steps.write_text(once(src,"            bytes.len()>0 ==> {let old_writer=",
        "            output==Output::Request && n==4 && public_request_sizing::request_start(*old(self),socket) ==> bytes.len()==4,\n"
        "            bytes.len()>0 ==> {let old_writer="))
    src = (HERE / "request_cut.rs.in").read_text()
    if name == "owned_application":
        body, extra = "body.len()", ""
    else:
        body = "if old(app).prediction().request_body<=o.ep().request {old(app).prediction().request_body as nat}else{o.ep().request as nat}"
        extra = "&&& (offer::word(out.1@,0)==body.len()+25)==(bits==body.len())"
    (work / "request_cut.rs").write_text(once(once(src, "ARM_BODY", body), "ARM_EXTRA", extra))
    cli = graph / "applications/cli_input"
    if api.handoff.identity.prior.source_tree(cli) != previous["application_trees_sha256"]["cli_input"]:
        raise ValueError("unrecognized selected CLI reader")
    # Copy the complete selected read operation without its unrelated port adapter.
    reader = (cli / "cli_input.rs").read_text().split("struct Journal<E>", 1)[0]
    reader = once(reader, "pub mod prompt_read_cuts;", "")
    reader = once(reader, "use owned_application::borrowed_ideal_receipt::late_private_port::PromptSource;", "")
    (work / "stock_cli.rs").write_text(reader + "}\n")
    if name == "owned_application":
        stock = "o.ciphertext().len()==33+r.cut@.bytes.len()"
    else:
        clipped = "(if old(app).prediction().request_body<=o.ep().request {old(app).prediction().request_body as nat}else{o.ep().request as nat})"
        stock = f"o.ciphertext().len()=={clipped}+25\n            &&& (o.ciphertext().len()==33+r.cut@.bytes.len())==({clipped}==8+r.cut@.bytes.len())"
    (work / "stock_input.rs").write_text(once((HERE / "stock_input.rs").read_text(), "STOCK_HEADER", stock))
    clause = ("out.0==(r.cut@.bytes.len()==prompt_bytes)" if name == "owned_application" else
              "out.0==(clip(old(app).prediction().request_body,o.ep().request)==8+prompt_bytes)")
    test = once((HERE / "deadline.rs.in").read_text(), "ARM_TEST", clause)
    if name == "committed_application":
        test += (HERE / "comparison.rs.in").read_text()
    (work / "deadline.rs").write_text(test)
    verus = api.handoff.route.qualified_tools(lower)
    return root, api.flags_for(verus, exports, name, lower["dependency_closure"][name], work)


def check_arm(graph, work, name, all_bodies):
    verifier = parent.receiver.game.issued.base
    directory = work / name
    entry, flags = stage(graph, name, directory)
    # The authenticated predecessor already qualified all unchanged bodies.
    # The only alterations there strengthen postconditions without changing code.
    checks = {method: ["--verify-root", "--verify-function", method] for method in METHODS}
    for module in ("stock_cli", "request_cut", "stock_input", "deadline"):
        checks[module] = ["--verify-only-module", module]
    for module in ("stock_cli", "request_cut", "stock_input", "deadline"):
        code = (directory / (module + ".rs")).read_text()
        if re.search(r"\b(admit|assume|axiom|external_body|external_fn_specification|assume_specification)\b", code):
            raise ValueError("unchecked proof construct in " + module)
    qualified = {}
    for method, targets in checks.items():
        status, log = verifier.checked([*flags, *targets, entry], directory)
        m = re.search(r"verification results:: (\d+) verified, 0 errors \(partial verification", log)
        if status != 0 or not m or int(m[1]) == 0:
            raise ValueError(name + "::" + method + "\n" + log[-5000:])
        qualified[method] = int(m[1])
    if all_bodies:
        qualified["strict_full_crate"] = verifier.strict([*flags, "--no-cheating", "--compile", entry], directory)
    else:
        status, log = verifier.checked([*flags, "--no-verify", "--compile", entry], directory)
        if status or not (directory / ("lib" + name + ".rlib")).is_file():
            raise ValueError("ordinary compilation failed for " + name + "\n" + log)
    source = directory / "request_cut.rs"
    original = source.read_text()
    try:
        source.write_text(parent.continuity.replace_once(original, "app.progress(socket,Output::Request,4)",
                                                          "app.progress(socket,Output::Receipt,4)"))
        status, log = verifier.checked([*flags, "--verify-only-module", "request_cut",
                                        "--verify-function", "submit_and_read", entry], directory)
    finally:
        source.write_text(original)
    if (status != 1 or str(source) + ":" not in log or not re.search(r"verification results:: \d+ verified, 1 errors?\b", log)
            or not re.search(r"error: (assertion failed|postcondition not satisfied)", log)
            or re.search(r"timed out|resource limit|internal error|error\[E", log, re.I)):
        raise ValueError(name + "\n" + log)
    return qualified


def check(graph, work, all_bodies=False, jobs=1):
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        pending = {name: pool.submit(check_arm, graph, work, name, all_bodies) for name in ARMS}
        counts = {name: job.result() for name, job in pending.items()}
    return {"continuity_sha256": parent.TRANSPORT_RECORD, "focused_verification": counts, "compiled_arms": list(ARMS),
            "source_sha256": {f.name: parent.registered.sha(f) for f in [Path(__file__), HERE / "request_cut.rs.in", HERE / "stock_input.rs", HERE / "deadline.rs.in", HERE / "comparison.rs.in"]},
            "rejected_change_in_each_arm": "read_receipt_after_request_packet"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("continuity_graph", type=Path)
    parser.add_argument("--all-bodies", action="store_true", help="also replay every unchanged predecessor body")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1, help="concurrent application verifiers")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(args.continuity_graph.resolve(), Path(directory), args.all_bodies, args.jobs), indent=2, sort_keys=True))
