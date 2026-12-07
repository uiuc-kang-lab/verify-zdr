"""Verify the revised ARM64 client's native order width and big-endian ECDSA inputs."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
IMPORT = PROOF / "client-p384-import"
ORDER = PROOF / "client-p384-order"


def load_checker(name, directory):
    sys.path.insert(0, str(directory))
    spec = importlib.util.spec_from_file_location(name, directory / "check.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


bn = load_checker("unsigned_import", IMPORT)
order = load_checker("order_width", ORDER)
import binding
import curve_route
import dispatch
import triton
import width

ARCHIVE = "4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
CLIENT = "bd93ed4e2708748e61ffcb55ec767df8a203c7a731226e7c3b6e0ca2abd061fa"
PINS = {
    IMPORT / "evidence.json": "3dae8fc081ab686233e295532df5b682a4a5246256472926ee568cb638c7733c",
    ORDER / "evidence.json": "155e81afa8796e3cc5410f3ca2d7dd6985ec4d0ba5eb7dce312ca79b80a67882",
    HERE / "scalar-products.json": "2509e8ff51966edf2608310066f99bdda3f4ea328e8ab1111185af0a0a01fe0f",
    HERE / "cose-message.json": "764dd228127e7a636454d38fbc14f2885215231c39948c4bd210967dce5504d1",
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_file(path, expected):
    if digest(path.read_bytes()) != expected:
        raise ValueError(f"different proof input: {path}")


def order_functions(archive, image):
    # Resolve the historical proof's full function inventory by name on the
    # revised ELF. Both ELF readers check executable segment extents.
    _, known, _ = order.known(archive)
    _, aliases, _ = dispatch.selected(archive)
    elf = dispatch.integration.native.elf
    symbols, _ = elf.machine.symbols(image)
    functions = {}
    for name in known:
        full = aliases.get(name, name)
        row, = [s for s in symbols if s["symbol"] == full]
        pc = row["address"]
        functions[name] = pc, elf._linked_data(image, pc, row["size"], 5)
    return functions


def order_width(archive, image, solver):
    functions = order_functions(archive, image)
    route = curve_route.check(image, solver)
    curve_table, params, km, gm = (int(route[k], 16) for k in ("curve_list", "parameters", "key_method", "group_method"))
    elf = dispatch.integration.native.elf
    block = elf._linked_data(image, params, 324, 4)
    record = order.cuts(functions, block)
    top_word = int.from_bytes(record[:8], "big")
    if dispatch.relro(image, gm, 1)[0] & 2:
        raise ValueError("group method skips order copy")
    code = order.code_map(functions, [
        "BN_num_bits", "BN_bin2bn", "bin2bn", "BN_copy", "ossl_ecdsa_simple_verify_sig",
        "EC_GROUP_new_by_curve_name_ex", "EC_GROUP_set_generator", "EC_GROUP_dup", "EC_GROUP_copy",
        "EC_KEY_set_group", "EC_GROUP_get_curve_name", "EC_KEY_get0_group", "EC_GROUP_get0_order",
    ])
    origin = binding.constructor(code, functions, curve_table, dispatch.relro(image, curve_table, 82 * 32), params, block)
    clone = binding.duplicate(code, functions, km, dispatch.relro(image, km, 48), gm, dispatch.relro(image, gm, 48), params + 16)
    callback = binding.callback(code, functions)
    copies = [binding.copy_order(code, functions, flag, grow) for flag in (False, True) for grow in (False, True)]
    order_input = binding.import_order(code, functions, params + len(block) - 48, record)
    widths = {
        "ordinary": width.prefix(code, False, top_word), "flagged_prefix": width.prefix(code, True, top_word),
        "loop": {case: width.iteration(code, case, top_word) for case in ("before", "top", "after")},
        "flagged_suffix": width.ending(code),
    }
    # The comparison must detect a 47-byte digest in the callback even when
    # every individual byte is otherwise imported correctly.
    alternate = dict(code)
    alternate[0x3cbbe8] = (0x528005e1).to_bytes(4, "little")
    try:
        binding.callback(alternate, functions)
    except width.Counterexample:
        pass
    else:
        raise ValueError("lost callback length check")
    return {
        "order_hex": record.hex(), "construction": origin, "key_group_copy": clone, "copy_paths": copies,
        "order_input": order_input, "order_width": widths, "callback": callback, "route": route,
        "short_digest_control": "counterexample",
    }


def verify(args):
    if not __debug__:
        raise ValueError("enable Python proof assertions")
    for path, pin in PINS.items():
        check_file(path, pin)
    original, historical_order, products, signed_message = [json.loads(p.read_bytes()) for p in PINS]
    check_file(args.archive, ARCHIVE)
    check_file(args.client, CLIENT)
    if (original["client_sha256"] != ARCHIVE or historical_order["client_sha256"] != ARCHIVE
            or products["client_sha256"] != CLIENT or signed_message["client_sha256"] != CLIENT):
        raise ValueError("different proofs or artifact selection")
    check_file(args.solver, original["solver_sha256"])
    for report, field in ((original, "inputs_sha256"), (historical_order, "sources_sha256"), (products, "inputs_sha256")):
        for rel, pin in report[field].items():
            if Path(rel).suffix in (".py", ".c", ".S"):
                check_file(ROOT / rel, pin)
    image = args.client.read_bytes()
    functions, targets = bn.linked(image)
    callback_paths = bn.verify_calls(image, functions, targets)
    cleared = bn.cleared_returns(functions)
    domains, visited = bn.universal(args.solver, functions, targets)
    negatives = bn.controls(args.solver, functions, targets)
    native = bn.replay(args.client, image, functions, args, ROOT, CLIENT)
    order_proof = order_width(args.archive, image, args.solver)
    if (domains != {"new": 49, "grow": 49, "reuse": 49} or native != original["native_vectors"]
            or callback_paths != products["scalar_checks"]["callback_paths"] or order_proof["route"] != products["default_curve_dispatch"]):
        raise ValueError("different import coverage or curve route")
    # LLVM is consulted through ctypes by the instruction interpreter.
    maps = (line.split(maxsplit=5) for line in Path("/proc/self/maps").read_text().splitlines())
    llvm, = {Path(parts[5]) for parts in maps if len(parts) == 6 and Path(parts[5]).name == "libLLVM.so.19.1"}
    tools = {name: digest(path.read_bytes()) for name, path in {
        "llvm": llvm, "triton": Path(triton.__file__), "solver": args.solver,
        **{n: Path(shutil.which(str(getattr(args, n)))) for n in ("clang", "lld", "qemu")},
    }.items()}
    files = set(PINS) | {
        Path(__file__).resolve(), IMPORT / "fixture.c", PROOF / "client-p384/fixture.S",
        ROOT / "experiments/arm64-client/profiles.json", Path(dispatch.integration.native.elf.machine.__file__),
    }
    for mod in list(sys.modules.values()) + [bn, order]:
        file = getattr(mod, "__file__", None)
        if file:
            path = Path(file).resolve()
            if path.suffix == ".py" and path.is_relative_to(ROOT) and "target" not in path.parts:
                files.add(path)
    return {
        "archive_client_sha256": ARCHIVE, "client_sha256": CLIENT, "tools_sha256": tools,
        "inputs_sha256": {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in sorted(files)},
        "import_functions": {name: {"address": hex(pc), "bytes": len(code), "sha256": digest(code)}
                             for name, (pc, code) in functions.items()},
        "order_binding": order_proof, "callback_paths": callback_paths, "cleared_context_returns": cleared,
        "import_domains": domains, "visited_import_instruction_addresses": visited, "semantic_controls": negatives,
        "linked_import_vectors": native,
        "scope": "Unsigned signature components and digest on the revised P-384 verification path. The zero-input fast return preserves the destination sign. Assumes stable source bytes, valid live nonoverlapping storage, stated helper contracts and the ordinary P-384 group.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("client", type=Path)
    parser.add_argument("solver", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    print(json.dumps(verify(parser.parse_args()), indent=2, sort_keys=True))
