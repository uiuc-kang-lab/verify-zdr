#!/usr/bin/env python3
"""Replay the complete scheduler with its application log charged to real single-use slots."""
import argparse
import json
import os
from pathlib import Path
import re
import tempfile

from check_application_scheduler import check_hash, stage_scheduler
from check_executable_observer import capture, sha, strict

HERE = Path(__file__).resolve().parent
PRIOR = HERE / "application_scheduler_evidence.json"
PRIOR_SHA = "05fc04f0e21139e895d07590df3e39c8ba0d4743ecd238260939ce62ad710efe"
BUDGET = HERE / "application_call_budget.rs"
SCHEDULE = HERE / "application_budget_schedule.rs"
VECTORS = HERE / "application_budget_vectors.rs"
EXPECTED = "two saturated 10-call schedules, per-step limit, zero calls with zero epochs"


def edit(path, old, new, count=1):
    source = path.read_text()
    if source.count(old) != count:
        raise ValueError(f"changed anchor in {path.name}: {old}")
    path.write_text(source.replace(old, new))


def append(path, code):
    with path.open("a") as stream:
        stream.write("\n" + code)


def stage(work):
    check_hash(PRIOR, PRIOR_SHA)
    previous = json.loads(PRIOR.read_bytes())
    for p in (HERE / "check_application_scheduler.py", HERE / "application_scheduler_vectors.rs"):
        check_hash(p, previous["input_sha256"][str(p.relative_to(HERE.parents[1]))])
    root = stage_scheduler(work)
    folder = root.parent
    for name, expected in previous["staged_sha256"].items():
        check_hash(folder / name, expected)

    history, pool, sessions, stream = (folder / (n + ".rs") for n in
        ("flight_history", "first_read_pool", "flight_sessions", "flight_stream"))
    # Each lower constructor is used here from the scheduler, which already
    # requires its incoming game to have an empty application history.
    for p in (history, pool, sessions):
        anchor = "requires game.outputs().len() == 0, game.exchanges().len() == 0,"
        edit(p, anchor, anchor + " game.applications().len() == 0,")
    anchor = "&&& self.driver.valid()"
    edit(history, anchor, anchor + "\n        &&& charged(self.driver,self.applications())")
    anchor = "        Some(AppResult { call, output })"
    edit(history, anchor, "        proof { charge_submission(old(self).driver,self.driver,"
         "old(self).applications(),call,input,output); }\n" + anchor)
    append(history, BUDGET.read_text())

    # Tie the limits on the private nested owners to the public constructor
    # arguments. Only postconditions, invariants and proof methods are added.
    anchor = "ensures final(history).valid(),"
    edit(stream, anchor, anchor + " final(history).attempt_limit() == old(history).attempt_limit(),"
         " final(history).epoch_limit() == old(history).epoch_limit(),", 2)
    anchor = "self.history.valid() && self.registered() <= self.epoch_limit()"
    edit(pool, anchor, anchor + "\n            && self.epoch_limit() == self.history.epoch_limit()"
         " && self.attempt_limit() == self.history.attempt_limit()")
    anchor = "s.limit() == attempts, s.sent() == 0"
    edit(sessions, anchor, "s.epoch_limit() == epochs, " + anchor)
    anchor = "ensures final(self).valid(), final(self).applications() == old(self).applications(),"
    edit(sessions, anchor, anchor + " final(self).limit() == old(self).limit(),"
         " final(self).epoch_limit() == old(self).epoch_limit(),", 6)
    anchor = "&& self.clients.side == Side::Client && self.services.side == Side::Server"
    edit(root, anchor, anchor + "\n            && self.clients.limit == self.sessions.limit()"
         " && self.services.limit == self.sessions.epoch_limit()")

    for path, impl, owner, module, limits in (
        (pool, "impl<G: HandshakeOracle,P: PublicProjection> ReadPool<G,P>", "history",
         "flight_stream::flight_history", "self.epoch_limit(),self.attempt_limit()"),
        (sessions, "impl<G: HandshakeOracle,P: PublicProjection> Sessions<G,P>", "readers",
         "flight_stream::flight_history", "self.epoch_limit(),self.limit()"),
        (root, "impl<G: TrafficOracle,P: PublicProjection,H: Digest> Scheduler<G,P,H> where G::Reply: SecondReply",
         "sessions", "first::flight_history", "self.capacity(Side::Server),self.capacity(Side::Client)"),
    ):
        append(path, f"""verus! {{
{impl} {{
    pub proof fn application_budget(&self,id:usize)
        requires self.valid(),
        ensures {module}::within_budget(self.applications(),{limits},id),
    {{ self.{owner}.application_budget(id); }}
}}
}}
""")
    append(root, SCHEDULE.read_text())
    return root


CONTROLS = {
    "charge_clients_for_only_two_ports": ("flight_history.rs", "application_budget",
        "log.len() <= 3 * query_driver::client_cap", "log.len() <= 2 * query_driver::client_cap"),
    "charge_all_responder_epochs_to_session_zero": ("flight_history.rs", "charge_submission",
        "call.channel == ch && (id.is_none() || id == Some(query_driver::lane(call)))",
        "call.channel == ch && (id.is_none() || id == Some(call.session))"),
    "submit_an_extra_send_after_the_selected_step": ("application_scheduler.rs", "perform",
        "self.step(side,id,event);", "self.step(side,id,event); self.step(side,id,Event::SendLength(17));"),
}


def check_controls(work, root, flags):
    result = {}
    for name, (file, method, old, new) in CONTROLS.items():
        path = root.with_name(file)
        source = path.read_text()
        edit(path, old, new)
        try:
            status, log = capture([*flags, root], work, ok=False)
        finally:
            path.write_text(source)
        functions = list(re.finditer(r"^[ \t]*(?:pub )?(?:proof )?fn (\w+)[<(]", source, re.M))
        target = next(i for i,m in enumerate(functions) if m[1] == method)
        end = functions[target+1].start() if target+1 < len(functions) else len(source)
        lo, hi = (source.count("\n",0,pos) + 1 for pos in (functions[target].start(),end))
        errors = re.findall(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)"
                            r"\n\s*--> [^\n]*" + re.escape(file) + r":(\d+):\d+", log, re.M)
        if (not status or not any(lo <= int(line) < hi for _,line in errors)
                or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?$", log, re.M)
                or re.search(r"timeout|timed out|rlimit|resource limit|partial verification|error\[E", log, re.I)):
            raise ValueError(f"expected a semantic failure of {method} for {name}\n{log}")
        result[name] = {"method": method, "diagnostics": sorted({kind for kind,line in errors if lo <= int(line) < hi})}
    return result


def run(work, verus, rustc):
    root = stage(work)
    prior = json.loads(PRIOR.read_bytes())
    for name, digest in prior["tools_sha256"].items():
        check_hash(verus.parent / name, digest)
    flags = [verus, "--crate-name", "application_scheduler", "--crate-type", "lib", "--no-cheating",
             "--num-threads", "3", "--triggers-mode", "silent", "--out-dir", work]
    count = strict([*flags, root], work)
    if count != 177:
        raise ValueError(f"unexpected number of verified functions: {count}")
    deps = ["-L", f"dependency={verus.parent}"]
    capture([rustc, "--edition=2021", *deps, "--crate-type", "rlib", "--crate-name", "application_scheduler",
             "--extern", f"vstd={verus.parent}/libvstd.rlib", "--out-dir", work, root], work)
    capture([rustc, "--edition=2021", *deps, "--extern", f"application_scheduler={work}/libapplication_scheduler.rlib",
             "-o", work / "vectors", VECTORS], work)
    _, output = capture([work / "vectors"], work)
    if output.strip() != EXPECTED:
        raise ValueError(output)
    controls = check_controls(work, root, flags)
    files = (Path(__file__), PRIOR, BUDGET, SCHEDULE, VECTORS, HERE / "application_scheduler_vectors.rs",
             HERE / "check_application_scheduler.py", HERE / "check_executable_observer.py")
    return {"verified_including_dependencies": count, "runtime": output.strip(), "controls": controls,
            "input_sha256": {p.name: sha(p) for p in files},
            "staged_sha256": {p.name: sha(p) for p in sorted(root.parent.glob("*.rs"))},
            "tools_sha256": prior["tools_sha256"], "rustc": capture([rustc,"-Vv"],work)[1].strip()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--rustc", default="rustc")
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(run(Path(tmp), args.verus.resolve(), args.rustc), indent=2, sort_keys=True))
