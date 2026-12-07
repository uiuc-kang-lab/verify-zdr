"""Stage and verify application queries on the same game as the first-flight scheduler."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from check_executable_observer import capture, sha, strict

HERE = Path(__file__).resolve().parent
BASES = ("query_driver", "flight_history", "flight_stream", "first_read_pool", "flight_sessions")
EXTENSIONS = {"query_driver": "driver", "flight_history": "history", "first_read_pool": "pool", "flight_sessions": "sessions"}
PRIOR = HERE / "flight-sessions-evidence.json"
PRIOR_SHA = "37f5d1d20f5e58e9e7a9dda99dffd7ae1349f04aca5c1b1f82cbc13bec67c349"


def replace(source, old, new, count):
    if source.count(old) != count:
        raise ValueError(f"unexpected number of anchors ({source.count(old)}): {old}")
    return source.replace(old, new)


def stage_traffic_backend(destination):
    """Write the pinned, specification-strengthened modules and return the crate root."""
    destination = Path(destination)
    destination.mkdir(parents=True, exist_ok=True)
    if sha(PRIOR) != PRIOR_SHA:
        raise ValueError("changed first-flight receipt")
    hashes = json.loads(PRIOR.read_bytes())["input_sha256"]
    for base in BASES:
        path = HERE / f"{base}.rs"
        if sha(path) != hashes[path.name]:
            raise ValueError(f"changed first-flight source: {path.name}")
        source = path.read_text()
        if base == "query_driver":
            anchor = "            if let Action::Forward(call)=result {\n                cmd == Command::Ask(call.channel,lane(call))"
            source = replace(source, anchor,
                "            if let Action::Forward(call)=result {\n"
                "                &&& final(self).accepts_feedback(call.channel, lane(call), Feedback::Abandon)\n"
                "                &&& (call.channel != Input::ResponderReceive ==> "
                "final(self).accepts_feedback(call.channel, lane(call), Feedback::Output))\n"
                "                &&& cmd == Command::Ask(call.channel,lane(call))", 1)
            anchor = "                &&& final(self).accepts_feedback(call.channel, lane(call), Feedback::Abandon)"
            source = replace(source, anchor, "                &&& final(self).application_phase(call.channel, lane(call)) == AppPhase::Pending\n" + anchor, 1)
            anchor = "            a==if old(self).accepts_feedback(ch,id,f)"
            source = replace(source, anchor, "            (a == Action::Recorded ==> final(self).application_phase(ch,id) == "
                             "(if f == Feedback::Output { AppPhase::Open } else { AppPhase::Closed })),\n" + anchor, 1)
            anchor = "                Command::Feedback(ch,id,f)=>result==if"
            source = replace(source, anchor, "                Command::Feedback(ch,id,f)=>"
                             "(result == Action::Recorded ==> final(self).application_phase(ch,id) == "
                             "(if f == Feedback::Output {AppPhase::Open} else {AppPhase::Closed})) "
                             "&& result==if", 1)
        if base == "flight_history":
            source = replace(source, "    type Reply: Copy;", "    type Reply: Copy;\n"
                "    spec fn applications(&self) -> Seq<(Call, In, Out)>;", 1)
            for anchor in ("        ensures final(self).exchanges()", "        ensures final(self).outputs()"):
                source = replace(source, anchor, "        ensures final(self).applications() == old(self).applications(),\n"
                                 + anchor.replace("ensures ", ""), 1)
        if base in ("flight_history", "first_read_pool", "flight_sessions"):
            field = "pool" if base == "first_read_pool" else "s"
            anchor = f"        ensures {field}.valid(),"
            source = replace(source, anchor, anchor + f" {field}.applications() == game.applications(),", 1)
            anchor = "        ensures final(self).valid(),"
            source = replace(source, anchor, anchor + " final(self).applications() == old(self).applications(),",
                             {"flight_history": 3, "first_read_pool": 5, "flight_sessions": 6}[base])
        if base == "flight_stream":
            anchor = "        ensures final(history).valid(),"
            source = replace(source, anchor, anchor + " final(history).applications() == old(history).applications(),", 2)
        if base == "flight_sessions":
            anchor = "                    &&& e.0 == r.call && r.call.context == context && e.2 == r.reply"
            source = replace(source, anchor, anchor + "\n                    &&& r.call.channel == Input::ResponderFlight", 1)
        if base in EXTENSIONS:
            source += "\n" + (HERE / f"traffic_backend_{EXTENSIONS[base]}.rs").read_text()
        (destination / path.name).write_text(source)
    return destination / "flight_sessions.rs"


MUTATIONS = {
    "wrong_active_lane": ("flight_sessions.rs", "self.readers.application(id, input)", "self.readers.application(0, input)"),
    "drop_admitted_input": ("flight_history.rs", "let output = self.game.apply(call, input);",
        "if id == 17 { return None; }\n        let output = self.game.apply(call, input);"),
    "wrong_finish_tag": ("flight_history.rs", "self.game.apply(call, input)",
        "self.game.apply(call, match input { In::Finish(p) => In::Finish(FirstFlight { key: p.key, tag: [0; 16] }), other => other })"),
    "reverse_original_selection": ("flight_history.rs", "self.game.apply(call, input)",
        "self.game.apply(call, match input { In::Request(bytes, keep) => In::Request(bytes, !keep), other => other })"),
    "substitute_received_ciphertext": ("flight_history.rs", "self.game.apply(call, input)",
        "self.game.apply(call, match input { In::ReceiveResponse(_) => In::ReceiveResponse(Vec::new()), other => other })"),
    "erase_oracle_result": ("flight_history.rs", "Some(AppResult { call, output })",
        "Some(AppResult { call, output: Out::Silent })"),
    "advance_silent_call": ("flight_history.rs", "query_driver::Feedback::Abandon\n            }", "query_driver::Feedback::Output\n            }"),
    "ack_responder_receive": ("flight_history.rs", "if !matches!(ch, Input::ResponderReceive) {", "if true {"),
    "handshake_erases_traffic_history": ("traffic_backend_witness.rs", "self.first_log@ = self.first_log@.push((call, packet));",
        "self.first_log@ = self.first_log@.push((call, packet)); self.application_log@ = Seq::empty();"),
}


def reject_controls(directory, flags, root):
    for name, (filename, old, new) in MUTATIONS.items():
        target = directory / filename
        original = target.read_text()
        target.write_text(replace(original, old, new, 1))
        try:
            status, log = capture([*flags, root], directory, ok=False)
        finally:
            target.write_text(original)
        if (not status or not re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)", log, re.M)
                or not re.search(re.escape(filename) + r":\d+:\d+", log)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
                or re.search(r"timeout|timed out|rlimit|resource limit|error\[E", log, re.I)):
            raise ValueError(f"expected a semantic rejection for {name}\n{log}")


def check(directory, verus, rustc):
    import query_resources

    packet = query_resources.underlying()
    stage_traffic_backend(directory)
    witness = directory / "traffic_backend_witness.rs"
    shutil.copyfile(HERE / witness.name, witness)
    flags = [verus, "--crate-name", "traffic_backend_witness", "--crate-type", "lib", "--no-cheating",
             "--triggers-mode", "silent", "--num-threads", "3", "--out-dir", directory]
    verified = strict([*flags, witness], directory)
    if verified != 96:
        raise ValueError(f"expected 96 verified items, got {verified}")
    staged = {p.name: sha(p) for p in [*(directory / f"{n}.rs" for n in BASES), witness]}
    dep = ["-L", f"dependency={verus.parent}"]
    vectors = HERE / "traffic_backend_vectors.rs"
    capture([rustc, "--edition=2021", "--crate-name", "traffic_backend_witness", "--crate-type", "rlib",
             *dep, "--extern", f"vstd={verus.parent}/libvstd.rlib", "--out-dir", directory, witness], directory)
    capture([rustc, "--edition=2021", *dep, "--extern", f"traffic_backend_witness={directory}/libtraffic_backend_witness.rlib",
             vectors, "-o", directory / "vectors"], directory)
    _, result = capture([directory / "vectors"], directory)
    if result.strip() != "4 schedules, 36 addressed calls, both pass-through flags and both receive outcomes":
        raise ValueError("unexpected runtime coverage")
    reject_controls(directory, flags, witness)
    inputs = [Path(__file__), HERE / "check_executable_observer.py", PRIOR, vectors,
              HERE / witness.name, HERE / "query_resources.py", HERE / "length-dummy-evidence.json",
              *(HERE / f"{n}.rs" for n in BASES),
              *(HERE / f"traffic_backend_{suffix}.rs" for suffix in EXTENSIONS.values())]
    return {"verified_including_dependencies_and_witness": verified, "staged_sha256": staged,
            "runtime": result.strip(), "rejected_semantic_controls": sorted(MUTATIONS),
            "game_sha256": packet["game_sha256"], "input_sha256": {p.name: sha(p) for p in inputs},
            "tool_sha256": {n: sha(verus.parent / n) for n in ("verus", "rust_verify", "vstd.vir", "z3")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--rustc", default="rustc")
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp), args.verus.resolve(), args.rustc), indent=2, sort_keys=True))
