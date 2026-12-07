#!/usr/bin/env python3
"""Verify the adaptive shared-bit scheduler against the concrete NK public query driver."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PACKETS = ROOT / "proof/noise-packets"
sys.path.insert(0, str(PACKETS))
from check_executable_observer import capture, sha, strict
from prepare_dummy_game import generate
from query_resources import underlying

JOINT = HERE / "joint_game_evidence.json"
DRIVER = PACKETS / "query-driver-evidence.json"
PINS = {JOINT: "2f53583720454890682e3726bd58b05328c716314e2529ca6039316b301b2bea",
        DRIVER: "ccc763ce1b36ae09b8f0bb7824bb48aa03a98eade48e956aa6b626a9d81375e2"}
MAIN = HERE / "packet_environment.rs"
SCHEDULE = HERE / "packet_environment_schedule.rs"
ARGUMENTS = HERE / "packet_environment_arguments.rs"
WITNESS = HERE / "packet_environment_witness.rs"
VECTORS = HERE / "packet_environment_vectors.rs"
BOUNDARY = ROOT / "tee/boundary/src/lib.rs"
EXPECTED = "two fixed arms; private adaptive context 0/1; 10 typed routed submissions per arm; silent returns charged; retries refused"

CONTROLS = {
    "discard_private_delivery": (MAIN, "planned_round", "final(port).state()),visible,private)",
                                 "final(port).state()),visible,Seq::empty())"),
    "drop_queue_submission": (MAIN, "dispatch", "queue.submit(call);", ""),
    "submit_twice": (MAIN, "dispatch", "queue.submit(call);", "queue.submit(call); queue.submit(call);"),
    "route_to_root": (MAIN, "dispatch", "let address=call.address();", "let address=Address::Root;"),
    "swap_ciphertext_and_send_tuple": (MAIN, "dispatch", "data.select(call.channel)", "data.select(Input::InitiatorSend)"),
    "suppress_silent_charge": (MAIN, "follow", "Some(packet)=>seq![packet.call]+rest", "Some(packet)=>if rows[0].1.is_none() {rest} else {seq![packet.call]+rest}"),
    "drop_private_history": (MAIN, "follow", "let hist=h.push(Round {signal:cmd.1,public,private});",
                             "let hist=h.push(Round {signal:cmd.1,public,private:Seq::empty()});"),
    "ignore_private_command": (MAIN, "follow", "let (next_s,action)=s.eval(order);", "let (next_s,action)=s.eval(Command::Epoch);"),
}
INPUTS = {
    "c_start": "()", "c_new_context": "()", "c_config_initiator": "()",
    "c_public_prologue": "(prologue:bitstring,challenge:bitstring,offer:bitstring)",
    "c_resp2init_recv": "(E_r_pub_rcvd:G_t,payload2_enc_rcvd:bitstring)",
    "c_init2resp_recv": "(E_i_pub_rcvd:G_t,payload1_enc_rcvd:bitstring)",
    "c_N_init_send_config": "(plaintext_data_0:bitstring,use_original:bool,counter:counter_t)",
    "c_N_resp_send_config": "(plaintext_0:bitstring,use_original:bool,counter:counter_t)",
    "c_N_init_recv": "(counter_rcvd:counter_t,ciphertext_data_rcvd:bitstring)",
    "c_N_resp_recv": "(counter_rcvd:counter_t,ciphertext_data_rcvd:bitstring)",
}


def checked(path, expected):
    if sha(path) != expected:
        raise ValueError("different linked input " + str(path))


def replace_once(source, before, after):
    if source.count(before) != 1:
        raise ValueError("ambiguous staged anchor: " + before)
    return source.replace(before, after)


def stage_driver(target):
    source = (PACKETS / "query_driver.rs").read_text()
    # Strengthen only postconditions and proof blocks. The original mutable
    # operations, branching, labels, counters and feedback code are preserved.
    insert = {
        "ensures s.valid(),s.epochs()==0,": "s.snapshot()==Snapshot::empty(e,c),",
        "ensures b.ok(),b.slots@.len()==0,": "b.slots@==Seq::<Slot>::empty(),",
        "ensures final(self).ok(),final(self).log==old(self).log,":
            "final(self).slots@==old(self).slots@.push(Snapshot::fresh(owner)),",
        "let s=Slot{owner,cell:[Phase::Fresh;5]};": "proof {assert(s.cell =~= Snapshot::fresh(owner).cell);}",
        "final(self).slots@==old(self).slots@.update(id as int,final(self).slots@[id as int]),":
            "final(self).slots@==old(self).slots@.update(id as int,Snapshot::changed(old(self).slots@[id as int],j as nat,phase)),",
        "row.cell[j]=phase;": "proof {assert(row.cell =~= Snapshot::changed(old(self).slots@[id as int],j as nat,phase).cell);}",
    }
    for anchor, extra in insert.items():
        source = replace_once(source, anchor, anchor + extra)
    postconditions = {
        "enroll": ("match epoch { None=>Command::Epoch, Some(e)=>Command::Attempt(e) }", "a"),
        "ask": ("Command::Ask(ch,id)", "a"),
        "feedback": ("Command::Feedback(ch,id,f)", "a"),
        "step": ("cmd", "result"),
    }
    for name, (command, answer) in postconditions.items():
        anchor = "fn " + name + "(&mut self,"
        if source.count(anchor) != 1:
            raise ValueError("changed Driver::" + name)
        pos = source.index("ensures ", source.index(anchor)) + len("ensures ")
        source = source[:pos] + f"old(self).snapshot().eval({command})==(final(self).snapshot(),{answer}),\n            " + source[pos:]
    target.write_text(source + "\n" + SCHEDULE.read_text())


def verify(work, verus, rustc):
    for path, pin in PINS.items():
        checked(path, pin)
    previous = [json.loads(p.read_text()) for p in PINS]
    for report in previous:
        for name, pin in report["inputs_sha256"].items():
            checked(ROOT / name, pin)
    tool_hashes = previous[0]["tools_sha256"]
    for name, pin in tool_hashes.items():
        checked(verus.parent / name, pin)
    if previous[1]["driver"]["tools_sha256"] != tool_hashes:
        raise ValueError("packet and game replay used different tools")
    packet = underlying()
    definition = "".join(generate().split())
    for name, arguments in INPUTS.items():
        if definition.count(f"in({name},{arguments})") != 1:
            raise ValueError("different generated packet input: " + name)

    flags = [verus, "--crate-type", "lib", "--num-threads", "4", "--triggers-mode", "silent", "--out-dir", work]
    imports = []
    counts = {}
    def export(name, source):
        fact = work / (name + ".vir")
        counts[name] = strict([*flags, "--no-cheating", "--compile", "--crate-name", name,
                               "--export", fact, *imports, source], work)
        imports.extend(["--import", f"{name}={fact}", "--extern", f"{name}={work}/lib{name}.rlib"])

    export("confined_boundary", BOUNDARY)
    export("joint_game", HERE / "joint_game.rs")
    staged = work / "query_driver.rs"
    stage_driver(staged)
    export("query_driver", staged)
    args = [*flags, *imports, "-L", f"dependency={work}", "--crate-name", "packet_environment"]
    counts["packet_environment"] = strict([*args, "--no-cheating", "--compile", MAIN], work)
    if counts["confined_boundary"] != previous[0]["strict_boundary"] or counts["joint_game"] != previous[0]["strict_combined_article"]:
        raise ValueError("incomplete predecessor verification")
    capture([rustc, "--edition=2021", "-L", f"dependency={verus.parent}", "-L", f"dependency={work}",
             "--extern", f"packet_environment={work}/libpacket_environment.rlib", "--extern", f"query_driver={work}/libquery_driver.rlib",
             VECTORS, "-o", work / "vectors"], work)
    observed = capture([work / "vectors"], work)[1].strip()
    if observed != EXPECTED:
        raise ValueError("different adaptive, routed packet execution: " + observed)

    for p in (MAIN, ARGUMENTS, WITNESS):
        shutil.copyfile(p, work / p.name)
    rejected = {}
    for label, (source, function, before, after) in CONTROLS.items():
        target = work / source.name
        target.write_text(replace_once(source.read_text(), before, after))
        status, log = capture([*args, "--verify-root", "--verify-function", function, work / MAIN.name], work, ok=False)
        fail = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$", log, re.M)
        if (not status or not fail or not re.search(r"packet_environment\.rs:\d+:\d+", log)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
                or re.search(r"rlimit|resource limit|timeout|timed out|error\[E", log, re.I)):
            raise ValueError(f"{label} failed outside its verification obligation\n{log}")
        rejected[label] = {"function": function, "diagnostic": fail[1]}
        target.write_text(source.read_text())
    inputs = [Path(__file__).resolve(), MAIN, ARGUMENTS, SCHEDULE, WITNESS, VECTORS, *PINS,
              HERE / "joint_game.rs", HERE / "joint_environment.rs", HERE / "joint_routing.rs",
              PACKETS / "query_driver.rs", PACKETS / "query_resources.py", PACKETS / "length-dummy-evidence.json"]
    return {"strict_verified": counts, "generated_game_sha256": packet["game_sha256"], "runtime": observed,
            "staged_driver_sha256": sha(staged), "typed_inputs": INPUTS, "semantic_controls": rejected,
            "inputs_sha256": {str(p.relative_to(ROOT)): sha(p) for p in inputs}, "tools_sha256": tool_hashes,
            "rustc": capture([rustc, "--version"], work)[1].strip(),
            "scope": "Public scheduled invocations, including silent submissions, for any finite adaptive private environment and one fixed packet oracle per arm. The oracle marginals, efficient simulation and computational advantage remain separate."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS", ROOT / ".tools/verus/verus-x86-linux/verus"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as name:
        report = verify(Path(name), args.verus.resolve(), args.rustc)
    text = json.dumps(report, sort_keys=True, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
