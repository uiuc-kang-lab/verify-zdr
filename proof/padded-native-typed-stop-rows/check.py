"""Replay retained stopped fixtures into the strict typed-envelope proof."""
from dataclasses import replace
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import sys
import tempfile

from project import project, Request

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
CAPTURE = PROOF / "padded-native-v2-stop-qualification/evidence.json"
ENVELOPE = PROOF / "padded-supported-reply-envelope/evidence.json"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"


def expect(actual, expected):
    if actual != expected:
        raise ValueError(f"unexpected typed cut: {actual!r}")


def fixtures():
    old_path = sys.path[:]
    try:
        stop = PROOF / "padded-native-v2-stop-capture"
        sys.path.insert(0, str(stop))
        source = runpy.run_path(str(stop / "check.py"))
    finally:
        sys.path[:] = old_path
    raw, parts, challenge, ends = source["archived"]()
    address = source["ADDRESS"]
    launch_id = source["LAUNCH"]
    cut = source["cut"]

    def observation(count, request, *, pending=False, licensed=True, marker=False):
        sockets, journal = cut(raw, parts, count, challenge if count > 1 else None,
                               pending=pending, prompt=True if marker else None, marker=marker)
        row = project(sockets, json.dumps(journal).encode(), address=address, launch_id=launch_id,
                      challenge=journal["challenge"], request=request, licensed=licensed)
        return row, journal["stop_ns"]

    def check_pair(ordinal, *, marker=False):
        leg, method, demand, size, before, after = raw["calls"][ordinal]
        request = Request(address, ordinal, leg, method, demand)
        pending, stop = observation(ordinal, request, pending=True)
        common = dict(address=address, ordinal=ordinal, leg=leg, method=method, demand=demand, entry_ns=before)
        expect(pending, dict(common, sample_ns=stop, returned=None))
        returned, stop = observation(ordinal + 1, request)
        expect(returned, dict(common, sample_ns=stop, returned=dict(after_ns=after, bytes=parts[ordinal].hex())))
        expect(len(bytes.fromhex(returned["returned"]["bytes"])), size)
        if marker:
            expect(observation(ordinal + 1, request, marker=True), (returned, stop))
        return request, pending, returned

    request, pending, returned = check_pair(ends["request"])
    send, pending_send, returned_send = check_pair(ends["response"] - 1, marker=True)
    unavailable, early = observation(1, request)
    expect(unavailable, None)
    expect(observation(ends["request"] + 1, request, licensed=False)[0], None)
    expect(observation(ends["request"] + 1, replace(request, address=address + 1))[0], None)
    expect(observation(ends["request"] + 1, replace(request, demand=request.demand + 1))[0], None)
    expect(observation(ends["request"] + 1, replace(request, ordinal=request.ordinal + 1))[0], None)
    expect(observation(ends["request"] + 1, replace(request, leg=send.leg, method=send.method))[0], None)
    expect(observation(ends["request"] + 1, request, pending=True)[0], None)
    return pending, returned, early, {
        "pending_send": pending_send,
        "returned_send": dict(returned_send, returned={
            "after_ns": returned_send["returned"]["after_ns"],
            "bytes_sha256": hashlib.sha256(bytes.fromhex(returned_send["returned"]["bytes"])).hexdigest(),
        }),
    }


def generate(pending, returned, early):
    part = ", ".join(f"{octet}u8" for octet in bytes.fromhex(returned["returned"]["bytes"]))
    return f"""use crate::{{rows::*, supported}};
use vstd::prelude::*;

verus! {{
proof fn archived_cuts() {{
    let req = Request {{ address: {pending['address']}, ordinal: {pending['ordinal']},
        call: Call::RelayReceive, demand: {pending['demand']} }};
    let before = Observation {{ request: req, entry: {pending['entry_ns']}, sample: {pending['sample_ns']},
        returned: None }};
    let after = Observation {{ request: req, entry: {returned['entry_ns']}, sample: {returned['sample_ns']},
        returned: Some(Returned {{ after: {returned['returned']['after_ns']}, bytes: seq![{part}] }}) }};
    let a = Stopped {{ address: req.address, sample: before.sample, response: Some(before) }};
    let b = Stopped {{ address: req.address, sample: after.sample, response: Some(after) }};
    let c = Stopped {{ address: req.address, sample: {early}, response: None }};
    exact::<()>(a, before, req);
    exact::<()>(b, after, req);
    preserves_unavailable::<()>(c, req);
    let yes = |_: (), _: (), _: Seq<Round<()>>| true;
    let no = |_: (), _: (), _: Seq<Round<()>>| false;
    retention::<(), (), ()>(yes, seq![], (), (), a, b, req, true, true);
    retention::<(), (), ()>(yes, seq![], (), (), b, b, req, true, true);
    retention::<(), (), ()>(yes, seq![], (), (), c, c, req, true, true);
    retention::<(), (), ()>(no, seq![], (), (), b, b, req, true, true);
    assert(!supported::retain(yes, seq![], (ticket((), a, req, true), ticket((), b, req, true))));
    assert(supported::retain(yes, seq![], (ticket((), b, req, true), ticket((), b, req, true))));
    assert(!supported::retain(yes, seq![], (ticket((), c, req, true), ticket((), c, req, true))));
    assert(!supported::retain(no, seq![], (ticket((), b, req, true), ticket((), b, req, true))));
}}
}} // verus!
"""


def check(work):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("native_typed_stop_driver", rank["BOUNDARY_CHECK"])
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    sha = rank["sha"]
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    envelope = json.loads(ENVELOPE.read_bytes())["inputs_sha256"]
    pins = dict(envelope)
    for name, digest in json.loads(CAPTURE.read_bytes())["inputs_sha256"].items():
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting predecessor pin: {name}")
    for path in (ENVELOPE, CAPTURE, REJECT, RANK, HERE / "project.py", HERE / "rows.rs", HERE / "check.py"):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")

    authenticate()
    pending, returned, early, sends = fixtures()
    vectors = work / "vectors.rs"
    vectors.write_text(generate(pending, returned, early))
    modules = [ROOT / name for name in sorted(envelope) if name.endswith(".rs")] + [HERE / "rows.rs"]
    for source in modules:
        shutil.copyfile(source, work / source.name)
    lib = work / "lib.rs"
    lib.write_text("".join(f"pub mod {source.stem};\n" for source in modules) + "mod vectors;\n")
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent"]
    strict = ["--no-cheating", "--compile"]
    count = driver.strict([*flags, *strict, lib], work)
    rejected = [
        reject(driver, [*flags, "--verify-only-module", "rows", "--verify-function", target, lib],
               work, work / "rows.rs", label, target, old, new)
        for label, target, old, new in (
            ("bypass_the_observation_license", "exact", "if licensed && row.request", "if row.request"),
            ("ignore_the_requested_call", "preserves_unavailable", " && row.request == request", ""),
        )
    ]
    authenticate()
    return dict(verified=count, strict_flags=strict, toolchain=identity, rejected=rejected,
                inputs_sha256=pins, generated_fixture_sha256=sha(vectors), live_x86_witness=False,
                pending_receive=pending, returned_receive=returned, prechallenge_sample_ns=early, **sends)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-native-typed-stop-rows-") as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
