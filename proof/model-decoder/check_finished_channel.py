#!/usr/bin/env python3
"""Check the ordinary responder finish path and split-key transport in both released A64 images."""

import argparse
import contextlib
import hashlib
import importlib
import io
import json
import struct
import tempfile
from pathlib import Path

import capstone
from check_decoder import HERE, IMAGES, integration
from finish_byte_machine import NONZERO_CAPACITY, A, FinishMachine, Opaque, octets
from finish_leaf_abi import check as saved_frames
from kv_lifetime_machine import decoded, require

handshake = importlib.import_module("check_handshake_verified")

LAYOUT = HERE / "finished-channel-layout.json"
# The 59 basename->digest entries in the original #96 cold proof receipt.
HANDSHAKE_IMAGES = "c0bc892d96034af696eb4fa70c91dddb090b453dfac24616e7a49f1230435328"
HANDSHAKE_CONSTANTS = "6eb20026fd511df3533060e650cfc84856480713e97bb6564a149fefa4e5ce8a"
FINISH = 0xB0E8B8
READ = 0xB06660
GENERATE = 0xB0EEA4
NSM_FILL = 0xB13AEC
RNG_TABLE = 0xBAC520
WRITE = 0xB06EB8
SPLIT = 0xB07528
DEALLOCATE = 0xB0F1D8
CIPHER_TABLE = 0xBAE4F8
RETURNS = {
    READ: 0xB08AB8,
    NSM_FILL: 0xB0EED4,
    WRITE: 0xB08B0C,
    SPLIT: 0xB08B4C,
    DEALLOCATE: 0xB0E9CC,
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest_map(records):
    return sha(json.dumps(records, sort_keys=True, separators=(",", ":")).encode())


def bind(artifact, work):
    """Validate each relocated symbol, mapped segment and the exact prior proof snapshots."""
    digest = sha(artifact.read_bytes())
    require(digest in IMAGES, "unknown service ELF")
    writer = handshake.writer
    base = json.loads(integration.LAYOUT.read_text())
    prior = base.copy()
    for manifest in (
        handshake.primitives.LAYOUT,
        writer.boundaries.DH_LAYOUT,
        writer.public.LAYOUT,
        handshake.scalar.edwards.LAYOUT,
    ):
        prior.update(json.loads(manifest.read_text()))
    data = integration.bind_code(artifact, work, digest, prior)
    writer.fixed_images(data, work)
    with contextlib.redirect_stdout(io.StringIO()):
        integration.prepare_sha_inputs(artifact, data, work, digest)
    constants = handshake.provider.linked_constants(data, prior)
    snapshots = {p.name: sha(p.read_bytes()) for p in work.glob("*.bin")}
    require(
        len(prior) == 54
        and len(snapshots) == 59
        and digest_map(snapshots) == HANDSHAKE_IMAGES,
        "handshake instruction or immutable-data image differs",
    )
    require(
        len(constants) == 20 and digest_map(constants) == HANDSHAKE_CONSTANTS,
        "handshake fixed constant location or value differs",
    )
    rng_table = integration.native.elf._linked_data(data, RNG_TABLE, 32, 6)
    require(
        sha(rng_table)
        == "6de866fdc69b2ea44f9213924ae86a6f062ff9ead31d593669d5f85ab62c719f"
        and struct.unpack_from("<Q", rng_table, 24)[0] == NSM_FILL,
        "wrong NSM Random vtable slot",
    )
    outer = json.loads(LAYOUT.read_text())
    for row in outer.values():
        row["symbol"] = row.get("symbols_by_elf", {}).get(digest, row["symbol"])
    outer.update({n: base[n] for n in ("read_handshake", "write_handshake", "split")})
    # The complete 396-byte memcpy symbol includes the 188-byte prefix in #96.
    native_dir = work / "outer"
    native_dir.mkdir()
    integration.bind_code(artifact, native_dir, digest, outer)
    code = {}
    for name, entry in outer.items():
        code.update(
            decoded((native_dir / (name + ".bin")).read_bytes(), int(entry["pc"], 16))
        )
    installed = code[0xB13CF4]
    require(
        installed.mnemonic == "adr" and installed.op_str == "x1, #0xbac520",
        "NSM resolved RNG vtable",
    )
    return digest, code


def labels(name, n):
    return tuple((name, i) for i in range(n))


def check_borrows(machine, regions):
    """Writable locals fit above the callee SP; the live borrows do not alias."""
    sp = machine.value("sp")
    for i, (address, size) in enumerate(regions):
        machine.span(address, size)
        require(
            address.region != sp.region or address.offset >= sp.offset,
            "callee borrows overlap its scratch",
        )
        for other, length in regions[:i]:
            require(
                address.region != other.region
                or address.offset + size <= other.offset
                or other.offset + length <= address.offset,
                "callee borrows alias",
            )


def execute(code, alignment, owned, worker=False):
    machine = FinishMachine(alignment)
    origin = A("started")
    first, second, result = A("first"), A("second"), A("result")
    lr = Opaque("incoming LR")
    if worker:
        # These are adjacent, disjoint regions of the same concrete worker frame.
        machine.areas["stack"] = (-4096, 0x820)
        origin, first, second, result = (
            A("stack", i) for i in (0x570, 0x3E0, 0x410, 0x448)
        )
        machine.put("x25", 48)
        pc = 0xB05C14
        while pc != FINISH:
            require(0xB05C14 <= pc <= 0xB05C28, "worker did not enter Started::finish")
            pc = machine.instruction(code[pc])
        lr = 0xB05C2C
        require(
            tuple(machine.value(r) for r in ("x0", "x1", "x2", "x3", "x8", "x30"))
            == (origin, first, 48, second, result, lr),
            "worker finish call arguments",
        )
    else:
        machine.x.update(x0=origin, x1=first, x2=48, x3=second, x8=result, x30=lr)
    machine.write(origin, 8, NONZERO_CAPACITY if owned else 0)
    machine.write(origin.plus(8), 8, A("owned allocation"))
    machine.write(origin.plus(355), 1, 4)
    machine.write(origin.plus(24), 8, A("NSM receiver"))
    machine.write(origin.plus(32), 8, RNG_TABLE)
    machine.absolute_reads[RNG_TABLE + 24, 8] = NSM_FILL
    machine.write(origin.plus(72), 8, CIPHER_TABLE)

    def view(address, n):
        return octets(machine.read(address, n), n)

    def equals(address, expected, label):
        require(view(address, len(expected)) == expected, label)

    saved = machine.x.copy()
    provider = view(origin.plus(24), 56)
    ck0 = view(origin.plus(80), 64)
    private = view(origin.plus(144), 32)
    id_fields = view(origin.plus(176), 64)
    trailer = view(origin.plus(624), 8)
    first_wire = view(first, 48)
    peer = first_wire[:32]
    state1, state2 = labels("reader CK/H", 64), labels("writer CK/H", 64)
    ephemeral, reply = labels("generated private", 32), labels("writer wire", 48)
    t1, t2 = labels("HKDF expand one", 32), labels("HKDF expand two", 32)
    calls, copies = [], []
    expected = [READ, NSM_FILL, WRITE, SPLIT] + ([DEALLOCATE] if owned else [])
    adapter = state = None
    pc = FINISH
    for steps in range(1200):
        if pc == lr:
            break
        if pc == GENERATE:
            require(
                machine.value("x0") == adapter and machine.value("x30") == 0xB08ADC,
                "randomness provider",
            )
        if pc == 0xB8D220:
            copies.append(machine.value("x2"))
        if pc not in RETURNS:
            require(pc in code, f"unmodelled native PC {pc}")
            pc = machine.instruction(code[pc])
            continue
        require(
            calls == expected[: len(calls)]
            and len(calls) < len(expected)
            and pc == expected[len(calls)],
            "caller selected incorrect leaf",
        )
        calls.append(pc)
        x = machine.x
        require(x["x30"] == RETURNS[pc], "incorrect native leaf return PC")
        if pc == READ:
            adapter, state = x["x1"], x["x2"]
            check_borrows(
                machine,
                [(x["x0"], 33), (adapter, 56), (state, 64), (x["x3"], 32), (first, 48)],
            )
            equals(adapter, provider, "reader provider bytes")
            equals(state, ck0, "reader chaining key or transcript")
            equals(x["x3"], private, "reader static private key")
            require(
                (x["x4"], x["x5"]) == (first, 48),
                "reader first message pointer or length",
            )
            machine.write(x["x0"], 1, 1)
            machine.write(x["x0"].plus(1), 32, peer)
            machine.write(state, 64, state1)
        elif pc == NSM_FILL:
            require(
                x["x0"] == A("NSM receiver") and x["x1"] == x["sp"] and x["x2"] == 32,
                "wrong NSM randomness destination or length",
            )
            check_borrows(machine, [(x["x1"], 32)])
            equals(x["x1"], (0,) * 32, "uninitialized NSM randomness destination")
            machine.write(x["x1"], 32, ephemeral)
        elif pc == WRITE:
            check_borrows(
                machine,
                [
                    (x["x0"], 56),
                    (x["x1"], 64),
                    (x["x2"], 32),
                    (x["x3"], 32),
                    (x["x4"], 48),
                ],
            )
            require(
                (x["x0"], x["x1"]) == (adapter, state),
                "writer adapter or state pointer",
            )
            equals(adapter, provider, "writer provider bytes")
            equals(state, state1, "writer input chaining key or transcript")
            equals(x["x2"], ephemeral, "writer did not use generated private key")
            equals(x["x3"], peer, "writer did not use authenticated peer")
            machine.write(state, 64, state2)
            machine.write(x["x4"], 48, reply)
        elif pc == SPLIT:
            check_borrows(machine, [(x["x0"], 64), (x["x1"], 56), (x["x2"], 64)])
            require(x["x1"] == adapter, "split adapter pointer")
            equals(x["x1"], provider, "split provider bytes")
            require(x["x3"] == 0, "split responder role")
            equals(x["x2"], state2, "split chaining state")
            machine.write(x["x0"], 64, t2 + t1)
            machine.write(x["x2"], 64, 0)
        else:
            require(
                (x["x0"], x["x1"], x["x2"])
                == (A("owned allocation"), NONZERO_CAPACITY, 1),
                "incorrect owned allocation release",
            )
        leaf = pc
        pc = machine.external_return(leaf)
        if leaf == NSM_FILL:
            machine.put("w0", 255)
        if leaf == WRITE:
            machine.put("w0", 1)
    else:
        raise ValueError("finish instruction budget exceeded")
    require(calls == expected, "finish omitted a native leaf")
    require(
        machine.value("sp") == saved["sp"]
        and all(machine.value(f"x{i}") == saved[f"x{i}"] for i in range(19, 31)),
        "original return ABI",
    )
    equals(result, t2, "returned responder send key")
    equals(result.plus(32), t1, "returned responder receive key")
    equals(result.plus(64), id_fields, "returned endpoint identities")
    equals(result.plus(128), first_wire, "returned first handshake packet")
    equals(result.plus(176), reply, "returned second handshake packet")
    equals(result.plus(224), provider, "returned provider object or vtable")
    equals(result.plus(280), (0, 0, 0, 1), "returned channel flags or success tag")
    equals(result.plus(288), trailer, "returned application trailer")
    equals(second, reply, "emitted second handshake packet")
    equals(first, first_wire, "first packet was modified")
    if worker:
        snapshot = view(result, 288)
        pc = lr
        for _ in range(200):
            if pc == 0xB05C50:
                break
            if pc == 0xB8D220:
                require(
                    (machine.value("x0"), machine.value("x1"), machine.value("x2"))
                    == (origin, result, 288),
                    "worker channel copy arguments",
                )
                copies.append(288)
            require(
                pc in code
                and (0xB05C2C <= pc <= 0xB05C4C or 0xB8D220 <= pc < 0xB8D3AC),
                "worker did not accept returned channel",
            )
            pc = machine.instruction(code[pc])
        else:
            raise ValueError("worker channel copy budget exceeded")
        equals(origin, snapshot, "worker 288-byte channel")
        equals(origin, t2 + t1, "worker installed split keys")
        equals(
            origin.plus(264),
            provider[40:56],
            "worker installed cipher receiver and vtable",
        )
        equals(second, reply, "worker retained outbound handshake packet")
    return steps, copies


# Mutations run after the hash check, through the same A64 decoder and semantics.
CONTROLS = (
    (
        "short NSM request",
        0xB0EEC4,
        "02048052",
        "02028052",
        "wrong NSM randomness destination or length",
    ),
    ("initiator split", 0xB08B38, "e3031f2a", "23008052", "split responder role"),
    (
        "permuted writer key halves",
        0xB08B30,
        "e00713ad",
        "e10313ad",
        "split chaining state",
    ),
    (
        "skip first split key",
        0xB08B5C,
        "e1231491",
        "e1a31491",
        "returned responder send key",
    ),
    (
        "cipher object in vtable slot",
        0xB08B58,
        "e8c340f9",
        "e8bf40f9",
        "returned provider object or vtable",
    ),
    (
        "permuted reply blocks",
        0xB08510,
        "a00600ad",
        "a10200ad",
        "emitted second handshake packet",
    ),
    (
        "wrong success tag",
        0xB0E998,
        "956e0439",
        "9f6e0439",
        "returned channel flags or success tag",
    ),
    (
        "writer clobbers protected spill",
        0xB06F4C,
        "e00702ad",
        "e08709ad",
        "body store overwrites callee save band",
    ),
    (
        "split restores swapped registers",
        0xB07764,
        "f44f50a9",
        "f35350a9",
        "callee original ABI restoration",
    ),
    (
        "worker copies 256 bytes",
        0xB05C48,
        "02248052",
        "02208052",
        "worker channel copy arguments",
    ),
)


def controls(code):
    result = {}
    for name, pc, before, after, check in CONTROLS:
        require(
            code[pc].bytes.hex() == before,
            "control original encoding mismatch: " + name,
        )
        changed = {**code, **decoded(bytes.fromhex(after), pc)}
        try:
            if pc == 0xB06F4C or pc == 0xB07764:
                saved_frames(changed)
            else:
                execute(changed, 8, True, worker=pc == 0xB05C48)
        except ValueError as error:
            require(
                str(error) == check, f"{name} failed at an unrelated assertion: {error}"
            )
        else:
            raise ValueError("accepted semantic mutation: " + name)
        result[name] = check
    return result


def verify(artifact):
    with tempfile.TemporaryDirectory() as tmp:
        digest, code = bind(artifact, Path(tmp))
        frame = saved_frames(code)
        trace_lengths = set()
        for alignment in range(16):
            for owned in (False, True):
                length, copies = execute(code, alignment, owned)
                trace_lengths.add(length)
        for owned in (False, True):
            _, worker_copies = execute(code, 8, owned, worker=True)
        return {
            "elf_sha256": digest,
            "finish_cases": 32,
            "worker_cases": 2,
            "finish_steps_including_leaf_transitions": sorted(trace_lengths),
            "native_copy_lengths": copies,
            "worker_native_copy_lengths": worker_copies,
            "callee_spills": frame,
            "rejected_mutations": controls(code),
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", nargs="+", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    results = [verify(elf) for elf in args.elf]
    evidence = {
        "decoder": "capstone " + capstone.__version__,
        "checker_sources_sha256": {
            n: sha((HERE / n).read_bytes())
            for n in (
                "check_finished_channel.py",
                "finish_byte_machine.py",
                "finish_leaf_abi.py",
                "kv_lifetime_machine.py",
                "transition.py",
                "finished-channel-layout.json",
            )
        },
        "handshake_image_count": 59,
        "handshake_symbol_count": 54,
        "handshake_constant_count": 20,
        "handshake_images_sha256": HANDSHAKE_IMAGES,
        "handshake_constants_sha256": HANDSHAKE_CONSTANTS,
        "images": results,
    }
    data = json.dumps(evidence, indent=2) + chr(10)
    if args.output:
        args.output.write_text(data)
    print(data, end="")


if __name__ == "__main__":
    main()
