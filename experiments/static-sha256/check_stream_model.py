#!/usr/bin/env python3
"""Replay the stream-tail instruction checks on the linked AEAD stream wrapper."""
import json
from pathlib import Path
import sys

import arm_model
import check_primitives as primitives


HERE = primitives.HERE
PATCH = arm_model.HERE / "stream-tail.patch"
LOCK = arm_model.HERE / "stream-lock.json"
SOURCES = [arm_model.HERE / "stream_checks.ml"]
MACHINE = ("ARM_STREAM_UZP1_8B_LANES", "ARM_STREAM_LDR_S_POST")
VALUES = ("ARM_STREAM_TAIL_DECODE", "ARM_STREAM_TAIL_DECODE_BOUNDARIES", "ARM_STREAM_LINKED_CLEANUP_BYTES")

# The shared kernel driver calls these before compilation and after execution.
verify = arm_model.verify


def prepare(source, inventory, work, run):
    target, expected = arm_model.prepare(source, inventory, work, run)
    lock = json.loads(LOCK.read_text())
    if arm_model.sha(arm_model.PATCH) != lock["base_patch_sha256"]:
        raise ValueError("Stream supplement requires the recorded base patch")
    if arm_model.sha(PATCH) != lock["patch_sha256"]:
        raise ValueError("Stream supplement patch differs from lock")
    expected = expected.copy()
    for name, hashes in lock["files"].items():
        if expected.get(name) != hashes["original"]:
            raise ValueError(f"Stream supplement base differs at {name}")
        expected[name] = hashes["patched"]
    run("stream-model-patch", target, ["patch", "--batch", "--forward", "--fuzz=0", "-p1", "-i", str(PATCH)])
    verify(target, expected)
    return target, expected


def replay_suite(artifact, tools, work, expected, fetch, timeout, *, sources, machine, values, extra_inputs=(),
                 symbols=("aead_stream_apply",)):
    integration, native = primitives.integration, primitives.native
    available = json.loads(primitives.LAYOUT.read_text())
    layout = {symbol: available[symbol] for symbol in symbols}
    integration.bind_code(artifact, work, expected, layout)
    inputs = [
        artifact, *(work / (symbol + ".bin") for symbol in symbols), Path(sys.executable).resolve(),
        Path(__file__), Path(primitives.__file__), Path(integration.__file__),
        Path(native.__file__), Path(native.reuse.__file__), Path(native.elf.__file__),
        Path(native.elf.machine.__file__), Path(native.elf.machine.pilot.__file__),
        Path(integration.prepare_reset.__file__), primitives.LAYOUT, Path(arm_model.__file__),
        arm_model.LOCK, arm_model.PATCH, LOCK, PATCH, primitives.ROOT / "proof/crypto-reuse/curves/lock.json",
        *sources, *extra_inputs,
    ]
    files = {str(path): native.sha(path) for path in inputs}
    receipt = integration.replay_kernel(
        tools, work, fetch, timeout, files, sources, (*machine, *values),
        {symbol: "ZDR_CAND_" + symbol.upper() + "_BIN" for symbol in symbols}, sys.modules[__name__],
    )
    for name in machine:
        if receipt["theorems"][name].count("ensures arm") != 1:
            raise ValueError(f"{name} must have one machine execution judgment")
    receipt.update(elf_sha256=expected, layout=layout, arm_model=json.loads(arm_model.LOCK.read_text()),
                   stream_supplement=json.loads(LOCK.read_text()), decoded_instructions=227)
    return receipt


def replay(artifact, tools, work, expected, fetch, timeout):
    return replay_suite(artifact, tools, work, expected, fetch, timeout,
                        sources=SOURCES, machine=MACHINE, values=VALUES)


if __name__ == "__main__":
    sys.exit(primitives.integration.run_cli(replay, __doc__, primitives.ROOT / "target/static-stream-model"))
