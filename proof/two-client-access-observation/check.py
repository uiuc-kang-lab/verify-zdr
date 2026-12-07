#!/usr/bin/env python3
"""Observe two concurrently live, separately keyed, positive client fixtures."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import select
import socket
import sys
import tempfile

from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MONITOR = "proof/client-access-monitor/evidence.json"
PAUSED = "proof/paused-native-client/evidence.json"
ARCHIVE = "proof/model-decoder/interleaved_peers_evidence.json"
VECTORS = "proof/duplex-application-response/replay.py"
PINS = {
    MONITOR: "8fc599cab1fc8b5120f77cb21cfe16b547df7b37fc4c50305caff5acbc65e5b1",
    PAUSED: "49b6a121ce05bd818f2121241e1e5a9c4059af069dcbae949b707e3a3d583963",
    ARCHIVE: "bd3bcfa58498555e42142486cb7e2497e43fd9e7c13046f4009e5b6bfaeccbe6",
}
VECTOR_SHA = "d473439d6018fb9f9bc29f49b705248a444341599b5c3b8c76b8644358a5b0ea"
SCHEDULE, ACCESS = 0, 1


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def pins(root):
    docs = {}
    for name, sha in PINS.items():
        data = (root / name).read_bytes()
        require(digest(data) == sha, "different parent " + name)
        docs[name] = json.loads(data)
    graph = "proof/client-provider-prefixes/evidence.json"
    require(digest((root / graph).read_bytes()) == docs[MONITOR]["parents_sha256"][graph],
            "different native prefix graph")
    docs[graph] = json.loads((root / graph).read_bytes())
    for name in (MONITOR, PAUSED, graph):
        for group in ("inputs_sha256", "parents_sha256"):
            for path, sha in docs[name][group].items():
                require(digest((root / path).read_bytes()) == sha, "different source " + path)
    require(digest((root / VECTORS).read_bytes()) == VECTOR_SHA, "different public test vectors")
    return docs


def synthetic_session(slot, cpu, archive, vector, held):
    # Reuse both key agreements from existing public paired-ARM observations.
    # This inherited request fixture uses the one-byte body A on its own channel.
    first, second, t1, t2, _, _ = vector.public_fixture("honest", slot)
    def seed(role):
        return hashlib.sha256(f"native paired session honest/{slot}/{role}".encode()).digest()
    responder = vector.X25519PrivateKey.from_private_bytes(seed("static")).public_key()
    offered = responder.public_bytes(vector.Encoding.Raw, vector.PublicFormat.Raw)
    native_inputs = seed("client") + offered + seed("binding")
    request = ChaCha20Poly1305(t1).encrypt(bytes(12), b"\x01" + bytes(8) + b"A", b"")
    response = ChaCha20Poly1305(t2).encrypt(bytes(12), held.PLAIN, b"")
    frames = tuple(map(held.frame, (first, second, request, response, hashlib.sha256(response).digest())))
    role = ("original", "framed")[slot]
    rows = archive["schedules"][cpu]["honest"]["relay"]
    for phase, wire in zip(("first", "second"), frames[:2]):
        prior = [bytes.fromhex(r["frame"]) for r in rows if r.get("read") == role and r.get("phase") == phase]
        require(prior == [wire], "different archived Noise flight")
    return native_inputs, frames


def serve_peer(held, peer, frames):
    first, second, request, response, receipt = frames
    held.matched(peer, first)
    peer.sendall(second)
    held.matched(peer, request)
    peer.sendall(response)
    held.matched(peer, receipt)


class Client:
    """Only the test's 13 watched PCs and debugger control flow enter the recorder."""
    def __init__(self, resources, held, guest_type, work, cpu, slot, args, guest, fixture, watched):
        inputs, self.frames = fixture
        self.peer, self.child, self.fd, self.log, endpoint = resources.enter_context(
            held.session(work, f"{cpu}-{slot}", args.qemu, cpu, guest, inputs, debug=True))
        held.wait_until(endpoint.exists, self.child, "private emulator socket")
        control = resources.enter_context(socket.socket(socket.AF_UNIX))
        control.settimeout(20)
        control.connect(str(endpoint))
        self.stub = guest_type(resources.enter_context(control.makefile("rwb")))
        require("aarch64-core.xml" in self.stub.command("qXfer:features:read:target.xml:0,fff"),
                "wrong QEMU target description")
        require('name="pc" bitsize="64"' in self.stub.command("qXfer:features:read:aarch64-core.xml:0,fff"),
                "wrong PC width")
        self.watched = watched
        for pc in watched:
            self.stub.breakpoint(pc, True)
        self.pc = self.read_pc()
        require(self.pc not in watched, "guest started at a watched address")
        self.done = False

    def read_pc(self):
        raw = bytes.fromhex(self.stub.command("p20"))
        require(len(raw) == 8, "missing AArch64 PC")
        return int.from_bytes(raw, "little")

    def advance_to_watch(self):
        if self.pc in self.watched:
            return True
        response = self.stub.command("c")
        if response == "W00":
            self.pc = None
            self.done = True
            return False
        require(response.startswith("T05"), "unexpected guest termination or signal")
        self.pc = self.read_pc()
        require(self.pc in self.watched, "unrecognized emulator breakpoint")
        return True

    def execute_watch(self, word):
        pc = self.pc
        require(pc in self.watched, "execution did not start at a watched instruction")
        self.stub.breakpoint(pc, False)
        self.stub.stopped("s")
        self.pc = self.read_pc()
        require(self.pc != pc, "step did not leave watched instruction")
        self.stub.breakpoint(pc, True)
        word.append((ACCESS, pc))


def acquire(cpu, work, args, guest, fixtures, watched, addresses, guest_type, held):
    word = []
    samples = []
    endpoints = []
    with ExitStack() as resources:
        clients = [Client(resources, held, guest_type, work, cpu, i, args, guest, fixture, watched)
                   for i, fixture in enumerate(fixtures)]
        require(clients[0].child.pid != clients[1].child.pid, "expected two distinct QEMU processes")
        peers = resources.enter_context(ThreadPoolExecutor(max_workers=2))
        jobs = [peers.submit(serve_peer, held, c.peer, c.frames) for c in clients]
        initial_pc = clients[1].pc
        current = None

        def select_client(slot):
            nonlocal current
            if current != slot:
                word.append((SCHEDULE, slot))
                current = slot
            return clients[slot]

        def arrive(slot, target):
            c = select_client(slot)
            while c.advance_to_watch():
                if c.pc == target:
                    return
                c.execute_watch(word)
            raise ValueError("guest exited before selected public milestone")

        def sample(name, expected, wire_totals):
            # The scheduled guest has acknowledged its stop. Check both actual
            # program counters again while neither guest is given another command to run.
            for i, (pc, totals) in enumerate(zip(expected, wire_totals)):
                c = clients[i]
                if pc is None:
                    continue
                require(c.child.poll() is None and c.read_pc() == c.pc == pc,
                        "wrong live peer at promised hold " + name)
                require(not select.select([c.child.stdout], [], [], 0)[0], "guest result before hold")
                text = c.log.read_text()
                require((sum(held.counts(text, "sendto", c.fd)), sum(held.counts(text, "recvfrom", c.fd))) == totals,
                        "wrong socket totals on the suspended session")
            samples.append({"cut": name, "public_word_length": len(word),
                            "checked_held_pcs": [hex(pc) if pc is not None else None for pc in expected]})

        req, enc, dec = addresses
        before_request = (52, 52)
        before_receipt = (82, 88)
        arrive(0, req)
        clients[0].execute_watch(word)
        arrive(0, enc)
        sample("first encrypt entry before its instruction", (enc, initial_pc), (before_request, (0, 0)))
        clients[0].execute_watch(word)
        sample("first encrypt prologue executed", (enc + 4, initial_pc), (before_request, (0, 0)))
        arrive(1, req)
        clients[1].execute_watch(word)
        arrive(1, enc)
        clients[1].execute_watch(word)
        sample("both encrypt calls outstanding", (enc+4, enc+4), (before_request, before_request))
        arrive(0, dec)
        clients[0].execute_watch(word)
        sample("first decrypt and second encrypt outstanding", (dec+4, enc+4), (before_receipt, before_request))
        arrive(1, dec)
        sample("second decrypt entry before its instruction", (dec+4, dec), (before_receipt, before_receipt))
        clients[1].execute_watch(word)
        sample("both decrypt calls outstanding", (dec+4, dec+4), (before_receipt, before_receipt))
        for slot in (1, 0):
            c = select_client(slot)
            while c.advance_to_watch():
                c.execute_watch(word)
            jobs[slot].result(timeout=20)
            result = held.completed(c.peer, c.child, c.fd, c.log, c.frames)
            endpoints.append({"slot": slot, "public_frame_sha256": [digest(f) for f in c.frames],
                              "client_result": result})
            if slot == 1:
                sample("first decrypt still held after second client exit", (dec+4, None), (before_receipt, None))
    return word, samples, sorted(endpoints, key=lambda r:r["slot"])


def decoded(monitor, exe, word, expected_pcs, pre_request, samples):
    marks = monitor.monitor(exe, 2, word)
    require(len(marks) == len(word), "wrong number of monitor emissions")
    # Reference locations and order are the independently recorded positive case.
    unseen = 13
    phase = [unseen, unseen]
    index = [0, 0]
    history = [phase.copy()]
    slot = None
    for (kind, arg), mark in zip(word, marks):
        if kind == SCHEDULE:
            slot = arg
            require(slot in (0, 1) and mark == 0, "schedule generated a mark")
        else:
            require(kind == ACCESS and slot is not None and index[slot] < len(expected_pcs), "invalid access word")
            n = index[slot]
            require(arg == expected_pcs[n], "missing, duplicated or reordered watched instruction")
            expected_mark = max(0, n - pre_request)
            require(mark == expected_mark, "wrong emission at this live prefix")
            phase[slot] = unseen if n < pre_request else expected_mark
            index[slot] += 1
        history.append(phase.copy())
    require(index == [len(expected_pcs)] * 2 and phase == [11, 11], "incomplete successful sessions")
    expected_phases = [[1, unseen], [2, unseen], [2, 2], [7, 2], [7, 6], [7, 7], [7, 11]]
    require([history[r["public_word_length"]] for r in samples] == expected_phases, "incorrect overlap claims")
    for row, state in zip(samples, expected_phases):
        row["delivered_phases"] = state
        row["outstanding_per_slot"] = [[name for name, issue, ret in (
            ("seal",1,5), ("encrypt",2,3), ("open",6,10), ("decrypt",7,8)) if issue <= phase < ret]
                                       for phase in state]
    return marks


def negative(monitor, exe, word, cuts, marks):
    # Only metadata is changed in these controls. Both guest runs use genuine success inputs.
    at = {s["cut"]:s["public_word_length"] for s in cuts}
    early = at["first encrypt entry before its instruction"]
    late = at["first encrypt prologue executed"]
    require(late == early + 1 and monitor.monitor(exe, 2, word[:early]) == marks[:early] and
            monitor.monitor(exe, 2, word[:late]) == marks[:late] and marks[late-1] == 2,
            "different prefix credit for the pending first encrypt instruction")
    monitor.monitor(exe, 2, word[:early] + word[late:], "inconsistent public prefix")
    switch = word.index((SCHEDULE, 1))
    monitor.monitor(exe, 2, word[:switch] + word[switch+1:], "inconsistent public prefix")
    require(monitor.monitor(exe, 2, word[:-1]) == marks[:-1] and marks[-1] == 11,
            "one absent final accepting instruction got premature credit")
    return {"hide_first_encrypt_entry":"inconsistent public prefix",
            "hide_first_switch_to_slot_1":"inconsistent public prefix",
            "withhold_final_accept":"valid shorter prefix, one fewer acceptance",
            "withhold_instruction_while_stopped_at_encrypt_entry":"valid shorter prefix, one fewer encrypt issue"}


def evidence(args, work):
    root = args.sources.resolve()
    docs = pins(root)
    parent = docs[MONITOR]
    held = load(root / "proof/paused-native-client/check.py", "held_client")
    vector = load(root / VECTORS, "paired_vectors")
    sys.path.insert(0, str(root / "proof/client-access-monitor"))
    monitor = load(root / "proof/client-access-monitor/check.py", "public_monitor")
    import observe
    sys.path.insert(0, str(root / "proof/nsm-issuer"))
    from wire_vectors import Guest

    tools = {name: digest(getattr(args, name).read_bytes()) for name in ("qemu", "clang", "lld")}
    held.checked_inputs(root, tools)
    require(digest(args.client.read_bytes()) == parent["client_sha256"] and tools == parent["native_tools_sha256"],
            "different selected client or tools")
    for name, sha in parent["tools_sha256"].items():
        require(digest((args.verus.parent/name).read_bytes()) == sha, "different verifier " + name)
    verified, _, count = monitor.compile_checker(work, args.verus)
    require(count == parent["strict_verus"], "different monitor verification")
    graph = docs["proof/client-provider-prefixes/evidence.json"]
    _, start, masks, pcs, edges, targets = monitor.native_graph(args.client, graph)
    packet = monitor.serialize(start, masks, pcs, edges)
    require(digest(packet.encode()) == parent["certificate_sha256"] and
            monitor.checked_input(verified, packet) == ["certificate accepted"], "different CFG certificate")
    req = monitor.sites.REQUEST
    watched = set(targets) | {req}
    require(len(watched) == parent["watched_instruction_locations"] == 13, "different watchpoints")
    enc, dec = monitor.control.ENCRYPT, monitor.control.DECRYPT
    require((targets[enc], targets[dec]) == (2, 7), "wrong Snow entry mapping")
    guest, _ = observe.build(args.client, work, args.clang, args.lld, root)
    require(digest(guest.read_bytes()) == docs[PAUSED]["runner_sha256"], "different linked runner")
    profiles = {}
    for cpu in ("max", "cortex-a53"):
        fixtures = [synthetic_session(slot, cpu, docs[ARCHIVE], vector, held) for slot in (0, 1)]
        require(all(a != b for a,b in zip(fixtures[0][1], fixtures[1][1])), "sessions reused public frames")
        word, cuts, clients = acquire(cpu, work, args, guest, fixtures, watched, (req, enc, dec), Guest, held)
        prior = parent["executions"][cpu]["success"]
        expected_pcs = [int(pc, 16) for pc in prior["instruction_locations"]]
        marks = decoded(monitor, verified, word, expected_pcs, prior["pre_request_observations"], cuts)
        tests = negative(monitor, verified, word, cuts, marks)
        profiles[cpu] = {"public_word": word, "emissions": marks, "checkpoints": cuts,
                         "clients": clients, "controls": tests}
    require(profiles["max"] == profiles["cortex-a53"], "different public run across CPU profiles")
    return {"schema": 1, "parents_sha256": PINS, "client_sha256": parent["client_sha256"],
            "runner_sha256": docs[PAUSED]["runner_sha256"], "certificate_sha256": parent["certificate_sha256"],
            "inputs_sha256": {VECTORS:VECTOR_SHA, **{"proof/two-client-access-observation/" + name:
                            digest((HERE / name).read_bytes()) for name in ("check.py", "README.md")}},
            "strict_monitor_obligations": count, "native_tools_sha256": tools, "profiles": profiles,
            "public_word_format": "[0, slot] schedules a guest; [1, pc] records a watched instruction after single-step",
            "scope": {"local_controller_serializes_guest_execution": True, "simultaneously_live_guests_per_cpu": 2,
                      "post_approval_fixture": True, "fresh_nitro_approval": False, "operational_observer_qualified": False}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    for name in ("qemu", "clang", "lld"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--verus", type=Path, default=os.getenv("ZDR_VERUS"))
    parser.add_argument("--sources", type=Path, default=ROOT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or specify --verus")
    for name in ("client", "qemu", "clang", "lld", "verus"):
        setattr(args, name, getattr(args,name).resolve())
    with tempfile.TemporaryDirectory(prefix="twoarm-") as tmp:
        result = json.dumps(evidence(args, Path(tmp)), indent=2, sort_keys=True) + "\n"
    if args.check:
        require(result == (HERE / "evidence.json").read_text(), "different two-client observation")
        print("matched both live ARM64 client schedules and verified monitor emissions")
    else:
        print(result, end="")
