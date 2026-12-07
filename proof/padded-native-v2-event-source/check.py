"""Replay addressed V2 notices on archived x86 client and stream mappings."""
from dataclasses import replace
import hashlib
from importlib.metadata import version
from itertools import combinations
import json
import lzma
from pathlib import Path
import runpy

from event_source import (
    CLIENT_SHA256, COMPLETE, PROFILE_POLICY_SHA256, PROMPT, EventSource,
    Launch, LocalCompletion, Mapping, PromptNotice, Stop, load_bias,
)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NATIVE = HERE.parent / "padded-x86-nitro"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def cut_inventory(binary, receipts, inputs):
    prompt_checker = NATIVE / "prompt_acceptance_cut.py"
    client_checker = HERE.parent / "padded-client-completion-native/check.py"
    inputs.extend((prompt_checker, client_checker))
    prompt, completion = receipts
    for evidence, checker in zip(receipts, (prompt_checker, client_checker)):
        path = str(checker.relative_to(ROOT))
        if evidence["client_sha256"] != CLIENT_SHA256 or evidence["inputs_sha256"][path] != sha(checker.read_bytes()):
            raise ValueError("different native cut qualification")
    module = runpy.run_path(str(prompt_checker))
    main = module["disassemble"](binary)
    cuts = {int(row["to"], 16): row["disclosure"] for row in prompt["cuts"]}
    if cuts != PROMPT or len(cuts) != len(prompt["cuts"]):
        raise ValueError("different prompt sites")
    for row in prompt["cuts"]:
        at, target = (int(row[key], 16) for key in ("from", "to"))
        incoming = [pc for pc, op in main.items() if target in module["successors"](op)]
        if incoming != [at]:
            raise ValueError("prompt target admits another incoming edge")
    core = runpy.run_path(str(client_checker))
    deliver = core["decode"](binary)["deliver"]
    at, target = map(lambda pc: int(pc, 16), completion["completion_edge"])
    if target != COMPLETE or (at, target) != core["COMPLETE"]:
        raise ValueError("different completion site")
    incoming = []
    for pc, op in deliver.items():
        if op.mnemonic not in ("ret", "jmp", "int3", "ud2") and pc + op.size == target:
            incoming.append(pc)
        if op.mnemonic.startswith("j") and core["target"](op) == target:
            incoming.append(pc)
    if incoming != [at]:
        raise ValueError("completion target admits another incoming edge")
    return at


def archived_launch(run, index, inputs):
    path = NATIVE / f"native-write-dispatch-{index + 1}" / "maps-and-socket.json"
    data = path.read_bytes()
    inputs.append(path)
    if sha(data) != run["archive_sha256"][path.name]:
        raise ValueError("changed native mapping archive")
    rows = json.loads(data)
    if len(rows) != 3 or any(row != rows[0] for row in rows):
        raise ValueError("mapping or socket changed across the archived dialogue")
    row = rows[0]
    lo, hi = (int(value, 16) for value in row["map_range"].split("-"))
    policy = run["approval"]["offer_receipt"]["policy_sha256"]
    return Launch(object(), index, row["pid"], row["inode"], Mapping(lo, hi, row["map_offset"]), policy)


def stop_for(launch, pc):
    return Stop(launch.instance, launch.pid, launch.pid, launch.socket_inode, pc, True)


def rejects(action, message):
    try:
        action()
    except ValueError as error:
        if str(error) != message:
            raise
    else:
        raise ValueError(f"expected rejection: {message}")


def replay(binary, launches, receipt_pc):
    refusals = [(site,) for site, accepted in PROMPT.items() if not accepted]
    accepted, = (site for site, bit in PROMPT.items() if bit)
    prefixes = [(), *refusals, (accepted,), (accepted, COMPLETE)]
    counts = {"stopped_prefixes": 0, "crossed_process_cases": 0}
    for launch, other in (launches, launches[::-1]):
        bias = load_bias(binary, launch.mapping)
        for prefix in prefixes:
            source = EventSource(binary, launch)
            outputs = []
            for pc in prefix:
                foreign = stop_for(other, pc + bias)
                rejects(lambda: source.observe(foreign), "stop belongs to another session")
                counts["crossed_process_cases"] += 1
                outputs.append(source.observe(stop_for(launch, pc + bias)))
            expected = []
            if prefix:
                expected.append(PromptNotice(launch.address, PROMPT[prefix[0]]))
            if prefix and prefix[-1] == COMPLETE:
                expected.append(LocalCompletion(launch.address))
            if outputs != expected:
                raise ValueError("wrong stopped notices")
            source.close()
            rejects(lambda: source.observe(stop_for(launch, COMPLETE + bias)), "stop is not an armed event")
            counts["stopped_prefixes"] += 1
        source = EventSource(binary, launch)
        positive = stop_for(launch, accepted + bias)
        wrong_session = (replace(positive, instance=object()), replace(positive, pid=positive.pid + 1),
                         replace(positive, tid=positive.tid + 1),
                         replace(positive, socket_inode=other.socket_inode))
        wrong_stop = (replace(positive, hardware_execution_breakpoint=False),
                      stop_for(launch, COMPLETE + bias), replace(positive, pc=positive.pc - bias))
        for trap in wrong_session:
            rejects(lambda: source.observe(trap), "stop belongs to another session")
        for trap in wrong_stop:
            rejects(lambda: source.observe(trap), "stop is not an armed event")
        source.observe(positive)
        rejects(lambda: source.observe(positive), "stop is not an armed event")
        rejects(lambda: source.observe(stop_for(launch, receipt_pc + bias)), "stop is not an armed event")
        complete = stop_for(launch, COMPLETE + bias)
        source.observe(complete)
        rejects(lambda: source.observe(complete), "stop is not an armed event")
    biases = [load_bias(binary, launch.mapping) for launch in launches]
    counts["positive_interleavings"] = 0
    for first_positions in combinations(range(4), 2):
        sources = [EventSource(binary, launch) for launch in launches]
        progress = [0, 0]
        for position in range(4):
            index = 0 if position in first_positions else 1
            phase = progress[index]
            launch = launches[index]
            site = (accepted, COMPLETE)[phase]
            expected = (PromptNotice(launch.address, True), LocalCompletion(launch.address))[phase]
            if sources[index].observe(stop_for(launch, site + biases[index])) != expected:
                raise ValueError("interleaved notice reached the wrong session")
            progress[index] += 1
        counts["positive_interleavings"] += 1
    return counts


def main():
    archive = NATIVE / "nitro-client-x86.xz"
    dispatch = NATIVE / "native-write-dispatch-evidence.json"
    cut_paths = (NATIVE / "prompt-acceptance-cut-evidence.json",
                 HERE.parent / "padded-client-completion-native/evidence.json")
    inputs = [archive, dispatch, *cut_paths, HERE / "event_source.py", Path(__file__).resolve()]
    binary = lzma.decompress(archive.read_bytes())
    evidence = json.loads(dispatch.read_bytes())
    if (sha(binary) != CLIENT_SHA256 or evidence["native_client_sha256"] != CLIENT_SHA256
            or len(evidence["runs"]) != 2):
        raise ValueError("different native client or run roster")
    receipt_pc = cut_inventory(binary, [json.loads(path.read_bytes()) for path in cut_paths], inputs)
    launches = [archived_launch(run, index, inputs) for index, run in enumerate(evidence["runs"])]
    if not all(launch.policy_sha256 == PROFILE_POLICY_SHA256 for launch in launches):
        raise ValueError("different qualified policy")
    counts = replay(binary, launches, receipt_pc)
    wrong_map = replace(launches[0].mapping, offset=launches[0].mapping.offset + 4096)
    rejects(lambda: EventSource(binary, replace(launches[0], mapping=wrong_map)), "different executable mapping")
    rejects(lambda: EventSource(binary, replace(launches[0], policy_sha256="0" * 64)), "unselected launch")
    rejects(lambda: EventSource(binary[:-1], launches[0]), "unselected client image")
    return {
        "client_sha256": CLIENT_SHA256,
        "capstone_package_version": version("capstone"),
        "actual_x86_mappings": len(launches),
        "live_breakpoint_execution": False,
        "unique_prompt_destinations": len(PROMPT),
        "unique_completion_destination": hex(COMPLETE),
        **counts,
        "negative_controls": [
            "different process lifetime, pid, thread or socket", "wrong trap cause or non-relocated PC",
            "completion before acceptance", "duplicate prompt or completion", "receipt-branch condition PC",
            "wrong executable mapping, policy or client",
        ],
        "inputs_sha256": {str(path.relative_to(ROOT)): sha(path.read_bytes()) for path in inputs},
    }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
