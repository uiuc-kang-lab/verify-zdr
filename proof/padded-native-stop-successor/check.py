"""Replay selected native receive cuts and the original raw lane proof."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import sys
import tempfile

from project import TYPED, project

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
TYPED_DIR = PROOF / "padded-native-typed-stop-rows"
CAUSAL = PROOF / "padded-causal-packet-guide"
PARENT = PROOF / "padded-held-scored-observations/evidence.json"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"


def expect(actual, expected):
    if actual != expected:
        raise ValueError(f"unexpected native read successor: {actual!r}")


def fixtures():
    old_path = sys.path[:]
    try:
        sys.path.insert(0, str(PROOF / "padded-native-v2-stop-capture"))
        source = runpy.run_path(str(PROOF / "padded-native-v2-stop-capture/check.py"))
    finally:
        sys.path[:] = old_path
    raw, parts, challenge, ends = source["archived"]()
    start = ends["request"]
    send = ends["response"] - 1
    frame = b"".join(parts[start:send])
    address = source["ADDRESS"]
    rows = raw["calls"]

    def cut(raw, parts, ordinal, *, pending=False, nominated_frame=frame, licensed=True):
        leg, method, demand, *_ = raw["calls"][ordinal]
        request = TYPED["Request"](address, ordinal, leg, method, demand)
        sockets, journal = source["cut"](raw, parts, ordinal + (not pending), challenge, pending=pending)
        return project(sockets, json.dumps(journal).encode(), frame=nominated_frame, address=address,
                       launch_id=source["LAUNCH"], challenge=challenge, request=request, licensed=licensed)

    pending = cut(raw, parts, start, pending=True)
    header = cut(raw, parts, start)
    first_payload = cut(raw, parts, start + 1)
    last_payload = cut(raw, parts, send - 1)
    expect((pending["result"], pending["returned_count"], pending["before_have"],
            pending["after_have"], pending["closed"]), ("pending", None, 0, 0, False))
    expect((header["ticket"], header["before_have"], header["after_have"], header["returned_hex"],
            header["next_call"]), ({"socket": address, "phase": 4, "offset": 0, "budget": 4},
                                   0, 4, "0000f01e", ("upstream_relay", "recv", 61470)))
    expect((first_payload["ticket"], first_payload["before_have"], first_payload["after_have"],
            first_payload["returned_count"], first_payload["closed"]),
           ({"socket": address, "phase": 4, "offset": 4, "budget": 61470}, 0, 52736, 52736, False))
    expect((last_payload["before_have"], last_payload["after_have"], last_payload["returned_count"],
            last_payload["closed"], last_payload["forwarded"], last_payload["next_call"]),
           (57344, 61470, 4126, False, 0, ("client_loopback", "send", 61474)))
    expect(cut(raw, parts, send), None)
    expect(cut(raw, parts, start, licensed=False), None)
    changed = frame[:4] + bytes([1 ^ frame[4]]) + frame[5:]
    expect(cut(raw, parts, start + 1, nominated_frame=changed), None)
    expect(cut(raw, parts, start + 2, nominated_frame=changed, pending=True), None)

    # Preserve the committed original prefix and terminate the next receive
    # with zero bytes. This case is derived from the archive for the test.
    eof_ordinal = start + 2
    leg, method, demand, _, entry, after = rows[eof_ordinal]
    stopped = dict(raw, calls=rows[:eof_ordinal] + [[leg, method, demand, 0, entry, after]])
    eof = cut(stopped, parts[:eof_ordinal] + [b""], eof_ordinal)
    expect((eof["result"], eof["before_have"], eof["after_have"], eof["closed"], eof["forwarded"],
            eof["returned_count"], eof["next_call"]), ("eof", 52736, 52736, True, 0, 0, None))
    return {name: dict(row, returned_hex=None,
                      returned_bytes_sha256=hashlib.sha256(bytes.fromhex(row["returned_hex"])).hexdigest()
                      if row["returned_hex"] is not None else None)
            for name, row in (("pending_header", pending), ("returned_header", header),
                              ("short_payload", first_payload), ("complete_payload", last_payload),
                              ("derived_eof", eof))}


def check(work, boundary, roster, focus):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("typed_stop_successor_driver", rank["BOUNDARY_CHECK"])
    native = rank["load"]("typed_stop_successor_native", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    sha = rank["sha"]
    identity = rank["tools_identity"](verus)
    previous = json.loads(PARENT.read_bytes())
    if previous["toolchain"] != identity:
        raise ValueError("artifacts were checked with a different toolchain")
    pins = dict(previous["inputs_sha256"])
    typed = TYPED_DIR / "evidence.json"
    for name, digest in json.loads(typed.read_bytes())["inputs_sha256"].items():
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting predecessor pin: {name}")
    for path in (PARENT, typed, HERE / "project.py", HERE / "successor.rs", HERE / "check.py"):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")
        for name, digest in previous["exports_sha256"].items():
            location = boundary if "confined_boundary" in name else roster
            if sha(location / name) != digest:
                raise ValueError(f"changed qualified export: {name}")

    authenticate()
    cases = fixtures()
    stage = runpy.run_path(str(CAUSAL / "check.py"))["stage"]
    with native.checkout_reads() as reads:
        lib, parents = stage(work, native)
    for path in {*parents, *reads, CAUSAL / "check.py", RANK, REJECT}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unverified staged input: {path}")
    modules = (PROOF / "padded-supported-reply-envelope/supported.rs",
               TYPED_DIR / "rows.rs", HERE / "successor.rs")
    for source in modules:
        shutil.copyfile(source, lib.with_name(source.name))
    with lib.open("a") as out:
        out.writelines(f"pub mod {source.stem};\n" for source in modules)
    flags = rank["flags"](verus, boundary, roster)
    flags[flags.index("--num-threads") + 1] = "1"
    partial = [*flags, "--verify-only-module", "successor"]
    if focus:
        code, output = driver.run([*partial, lib], work)
        if code:
            raise ValueError(output[-18000:])
        return output.strip()
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(driver, [*partial, "--verify-function", "count_and_kind", lib],
               work, lib.with_name("successor.rs"), name, "count_and_kind", old, new)
        for name, old, new in (
            ("classify_eof_as_pending", "ret.bytes.len() == 0 => Some(raw::Geometry::Eof),",
             "ret.bytes.len() == 0 => None,"),
            ("discard_a_positive_count", "have: (lane.have + n) as usize, ..lane",
             "have: lane.have, ..lane"),
        )
    ]
    strict = ["--no-cheating", "--compile"]
    count = driver.strict([*flags, *strict, lib], work)
    authenticate()
    return dict(verified=count, strict_flags=strict, toolchain=identity, rejected=rejected,
                inputs_sha256=pins, exports_sha256=previous["exports_sha256"],
                archive_fixture_cuts=cases, live_x86_witness=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-native-stop-successor-") as directory:
        print(json.dumps(check(Path(directory), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         indent=2, sort_keys=True))
