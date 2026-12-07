#!/usr/bin/env python3
"""Observe the real Rust attestation adapter constructing and using its SHA-384 provider method."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile

import check_adapter_vectors as adapter

HERE, ROOT, proof = adapter.HERE, adapter.ROOT, adapter.proof
TABLE, JUMPS, SWITCH = 0x5CC260, 0x2F2358, 0x3EBED8
# ID, EVP_MD field offset, PC of the constructor's 64-bit store
FIELDS = ((1,128,0x3EBEEC), (3,144,0x3EBF9C), (4,152,0x3EBF2C),
          (6,176,0x3EBF70), (7,192,0x3EBF84), (15,184,0x3EC000),
          (8,200,0x3EBF58), (11,224,0x3EBF00), (2,136,0x3EBF44))
INIT_METHOD, NEWCTX, GOT_STATE, INIT = 0x3EAE40, 0x3EAE54, 0x3EAE58, 0x3EAE7C
UPDATE, FINAL_METHOD, FINAL = 0x3EB088, 0x3EB1C4, 0x3EB1E8


def sha(data):
    return hashlib.sha256(data).hexdigest()


def binding(data):
    if sha(data) != proof.CLIENT:
        raise ValueError("Unexpected Nitro client ELF")
    elf = proof.native.elf
    callbacks = proof.check_provider(data, elf._symbol_locations(data), json.loads(proof.LAYOUT.read_text()))
    table = elf._linked_data(data, TABLE, 160, 6, relro=True)
    rows = list(struct.iter_unpack("<QQ", table))
    if [key for key, _ in rows] != [key for key, _, _ in FIELDS] + [0]:
        raise ValueError("Unexpected provider registration order")
    jumps = elf._linked_data(data, JUMPS, 16, 4)
    for _, offset, pc in FIELDS:
        # STR X11,[X19,#offset] is unsigned-offset STR X (scaled by eight).
        opcode = 0xF9000000 | ((offset // 8) << 10) | (19 << 5) | 11
        if elf._linked_data(data, pc, 4, 5) != struct.pack("<I", opcode):
            raise ValueError(f"Unexpected native store to EVP_MD offset {offset}")
    return rows, jumps, callbacks


def frames(log):
    for chunk in re.split(r"^ PC=", log, flags=re.M)[1:]:
        pc = int(chunk[:16], 16)
        values = dict((int(reg), int(value, 16))
                      for reg, value in re.findall(r"\bX(\d\d)=([0-9a-f]{16})", chunk))
        if set(values) != set(range(31)):
            raise ValueError("Incomplete guest register trace")
        yield pc, values


def check(frame_list, rows, jumps, size, cpu):
    def require(condition, label):
        if not condition:
            raise ValueError("Incorrect guest trace at " + label)

    selected_cpu = {"cortex-a53": 0x45D490, "max": 0x45E2C0}
    compression_pcs = {pc for pc, _ in frame_list if pc in selected_cpu.values()}
    require(compression_pcs == {selected_cpu[cpu]}, "automatic compression choice")

    sequence = [(pc, x) for pc, x in frame_list if x[24] == TABLE and pc == SWITCH]
    require(len(sequence) == len(rows), "provider constructor switch")
    method = sequence[0][1][19]
    require(method != 0, "allocated method")
    for index, ((_, x), (key, callback)) in enumerate(zip(sequence, rows)):
        require((x[19], x[9], x[10], x[11], x[12], x[13]) ==
                (method, TABLE + 16*index + 8, JUMPS, key, 0x3EBEB4 + 4*jumps[key], jumps[key]),
                "dispatch ID and jump destination")
    constructor = [(pc, x) for pc, x in frame_list if x[24] == TABLE
                   and pc in {store for _, _, store in FIELDS}]
    require(len(constructor) == len(FIELDS), "registered field count")
    for (pc, x), (key, _, store), (table_key, callback) in zip(constructor, FIELDS, rows):
        require((pc, x[19], x[11], key) == (store, method, callback, table_key), "method field store")
    require(sequence[-1][1][8] == 5, "required callback count")
    targets = dict(rows)
    store_pcs = {pc for _, _, pc in FIELDS}
    # Match observed data flow within one allocation and across the actual EVP calls.
    order = [pc for pc, x in frame_list if (x[24] == TABLE and (pc == SWITCH or pc in store_pcs))
             or pc in {INIT_METHOD, NEWCTX, GOT_STATE, INIT, UPDATE, FINAL_METHOD, FINAL,
                       targets[2], targets[3], targets[4]}]
    expected = [p for _, _, store in FIELDS for p in (SWITCH, store)] + [SWITCH, INIT_METHOD, NEWCTX,
                GOT_STATE, INIT, targets[2]]
    if size:
        expected.extend((UPDATE, targets[3]))
    expected.extend((FINAL_METHOD, FINAL, targets[4]))
    require(order == expected, "constructor and application order")

    def at(pc):
        selected = [x for address, x in frame_list if address == pc]
        require(len(selected) == 1, hex(pc))
        return selected[0]

    setup = at(INIT_METHOD)
    ctx = setup[19]
    require(setup[20] == method and ctx != 0, "install fetched method")
    require(at(NEWCTX)[20] == targets[1], "newctx callback")
    native = at(GOT_STATE)[0]
    require(native != 0 and at(GOT_STATE)[19] == ctx, "allocated digest state")
    init, init_entry = at(INIT), at(targets[2])
    require(init[2] == targets[2] and init[0] == init_entry[0] == native, "init state and callback")
    update = [x for pc, x in frame_list if pc == UPDATE]
    require(len(update) == int(size != 0), "nonempty update count")
    if size:
        call, entry = update[0], at(targets[3])
        require((call[9], call[3], call[0], call[2]) == (method, targets[3], native, size)
                and [call[r] for r in (0,1,2,30)] == [entry[r] for r in (0,1,2,30)], "update arguments")
    else:
        require(all(pc != targets[3] for pc, _ in frame_list), "zero-length fast path")
    lookup = at(FINAL_METHOD)
    require(lookup[8] == method and lookup[9] != 0 and lookup[19] == ctx, "final method")
    final, final_entry = at(FINAL), at(targets[4])
    require((final[9], final[0], final[3]) == (targets[4], native, 48)
            and [final[r] for r in (0,1,2,3)] == [final_entry[r] for r in (0,1,2,3)], "final arguments")


def run(artifact, clang, lld, qemu):
    data = artifact.read_bytes()
    rows, jumps, callbacks = binding(data)
    known = json.loads((HERE / "evidence-adapter.json").read_text())
    entries = {key: known["native_entrypoints"][key] for key in ("nitro_hash384", "libc_start")}
    addr = {SWITCH, INIT_METHOD, NEWCTX, GOT_STATE, INIT, UPDATE, FINAL_METHOD, FINAL,
            *(pc for _, _, pc in FIELDS), *(dict(rows)[key] for key in (2,3,4))}
    addr.update((0x45D490, 0x45E2C0))
    filter_arg = ",".join(f"{pc:#x}+4" for pc in sorted(addr))
    inputs = adapter.signing_inputs() | {"empty": b"", "abc": b"abc"}
    results = {}
    controls = []
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        runner = adapter.build_linked_runner(artifact, work, clang, lld, entries,
                                             (HERE / "adapter_fixture.S").read_text(), proof.CLIENT)
        for cpu in ("cortex-a53", "max"):
            results[cpu] = {}
            for name, msg in inputs.items():
                path = work / "guest.log"
                command = [qemu, "-cpu", cpu, "-U", "OPENSSL_armcap", "-one-insn-per-tb", "-d", "cpu,nochain", "-dfilter",
                           filter_arg, "-D", str(path), runner]
                result = subprocess.run(command, input=struct.pack("<I", len(msg))+msg, capture_output=True, timeout=60)
                if result.returncode or result.stdout != hashlib.sha384(msg).digest():
                    raise ValueError(f"Incorrect linked adapter digest for {cpu} {name}")
                observed = list(frames(path.read_text()))
                check(observed, rows, jumps, len(msg), cpu)
                if not controls and name == "abc":
                    for changed_pc, reg in ((SWITCH,12), (FIELDS[1][2],11), (INIT_METHOD,20),
                                            (INIT,0), (UPDATE,3), (FINAL,9)):
                        index = next(i for i,(pc,x) in enumerate(observed) if pc == changed_pc and
                                     (changed_pc not in {SWITCH,FIELDS[1][2]} or x[24] == TABLE))
                        changed = observed.copy()
                        pc, values = changed[index]
                        changed[index] = (pc, values | {reg: values[reg] ^ 4})
                        try:
                            check(changed, rows, jumps, len(msg), cpu)
                        except ValueError:
                            controls.append(f"{pc:#x}:X{reg}")
                        else:
                            raise ValueError("Accepted a modified provider-construction trace")
                results[cpu][name] = result.stdout.hex()
    files = [Path(__file__), Path(adapter.__file__), HERE / "adapter_fixture.S", HERE / "evidence-adapter.json",
             HERE / "layout.json", Path(adapter.check_vectors.__file__), Path(proof.__file__),
             Path(adapter.build_linked_runner.__code__.co_filename), Path(proof.integration.__file__),
             Path(proof.native.__file__), Path(proof.native.elf.__file__), Path(proof.native.elf.machine.__file__),
             Path(proof.native.elf.machine.pilot.__file__), ROOT / "tee/nitro/aws-root.der", adapter.FIXTURE]
    bins = {"python": sys.executable, "clang": clang, "rust_lld": lld, "qemu": qemu}
    return dict(elf_sha256=proof.CLIENT, callbacks=callbacks, jump_table_sha256=sha(jumps),
                linked_digest_results=results, message_bytes={name: len(msg) for name, msg in inputs.items()},
                dispatch_slots={str(key): off for key,off,_ in FIELDS}, rejected_trace_mutations=controls,
                universal_provider_selection_proved=False,
                whole_application_proved=False, inputs_sha256={str(p.resolve().relative_to(ROOT)): sha(p.read_bytes()) for p in files},
                tool_sha256={key: sha(Path(shutil.which(exe)).read_bytes()) for key,exe in bins.items()} |
                            {"cryptography_rust": sha(Path(adapter._rust.__file__).read_bytes())})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    print(json.dumps(run(args.elf, args.clang, args.lld, args.qemu), indent=2))
