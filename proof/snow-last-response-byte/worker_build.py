"""Retain the original Snow game, scheduler and common-cut driver with a narrow stdin extension."""

import hashlib
import importlib.util
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent


def need(value, why):
    if not value:
        raise ValueError(why)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sub(s, a, b):
    need(s.count(a) == 1, "different upstream fixture anchor")
    return s.replace(a, b)


def driver(root, monitor_pin, packet):
    src = root / "proof/blocked-client-packet-replay/replay.rs"
    need(
        sha(src.read_bytes())
        == packet["inputs_sha256"]["proof/blocked-client-packet-replay/replay.rs"],
        "wrong original worker",
    )
    original = src.read_text()
    monitor = root / "proof/client-access-monitor/monitor.rs"
    need(sha(monitor.read_bytes()) == monitor_pin, "wrong observer code")
    decoder = monitor.read_text().split("pub fn decode(")[1].split("#[derive")[0]
    pairs = [
        (int(pc, 16), int(mark))
        for pc, mark in re.findall(r"(0x[0-9a-f]+) => (\d+),", decoder)
    ]
    guarded = re.findall(r"(0x[0-9a-f]+) => if phase == 10 \{12\} else \{0\}", decoder)
    need(len(guarded) == 1, "missing phase-dependent failure PC")
    pairs.append((int(guarded[0], 16), 12))
    need(
        [m for _, m in pairs] == list(range(1, 13))
        and len(set(p for p, _ in pairs)) == 12,
        "ambiguous monitor phase mapping",
    )
    table = "const PHASE_PC:[u64;13]=[0," + ",".join(hex(p) for p, _ in pairs) + "];"
    s = sub(
        original, "struct Audit {", "struct Audit {\n    deferred_open: Option<String>,"
    )
    log = """        println!("CALL {} {} {:?} {} {kind} {}", c.context, c.session, c.channel,
                 field(input), field(output));"""
    s = sub(
        s,
        log,
        """        let row = format!("CALL {} {} {:?} {} {kind} {}", c.context, c.session, c.channel,
                          field(input), field(output));
        if c.context == 0 && c.channel == Input::InitiatorReceive {
            assert!(self.audit.borrow_mut().deferred_open.replace(row).is_none());
        } else {
            println!("{row}");
        }""",
    )
    s = sub(
        s,
        "        let record = self.opens.last(Call { channel: Input::InitiatorReceive,",
        """        self.publish_after_open(lane);
    }

    fn publish_after_open(&mut self, lane: usize) {
        let record = self.opens.last(Call { channel: Input::InitiatorReceive,""",
    )
    anchor = "    let mut suffix = String::new();"
    need(
        s.count(anchor) == 1 and s.index(anchor) > s.index('println!("CUT");'),
        "cut not flushed before input",
    )
    post = (HERE / "continuation.rs").read_text()
    return (
        s.split(anchor)[0]
        + "    continue_once(&mut replay, &storage);\n}\n"
        + table
        + "\n"
        + post
    )


def build(root, work, packet, observer):
    parent = load(
        root / "proof/blocked-client-packet-replay/check.py", "blocked_packet_parent"
    )
    native, arbiter, snow = parent.audited_parents(root)
    staged = work / "source"
    staged.mkdir()
    program = driver(
        root,
        observer["inputs_sha256"]["proof/client-access-monitor/monitor.rs"],
        packet,
    )
    (staged / "replay.rs").write_text(program)
    # The parent build copies HERE/replay.rs into a fresh offline Cargo sandbox.
    # Other path resolution and all library checks still use the frozen root.
    here = parent.HERE
    try:
        parent.HERE = staged
        binary, meta = parent.build(root, work, arbiter, snow)
    finally:
        parent.HERE = here
    need(meta == packet["build"], "different shared Snow backend or arbiter")
    monitor = parent.monitor_build(root, work, native)
    return binary, monitor, parent, native, sha(program.encode())
