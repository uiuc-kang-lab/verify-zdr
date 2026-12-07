"""Verify the revised ARM64 client's order-inverse call, error exits and exponentiation graph."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROOF = HERE.parent
INVERSE = PROOF / "client-p384-inverse"
WINDOW = PROOF / "client-p384-inverse-window"
CONTRACT = PROOF / "client-p384-native-contract"
sys.path[:0] = [str(INVERSE), str(PROOF / "client-p384")]
import routing
import curve_route
import dispatch
import ordinary

CLIENT = "bd93ed4e2708748e61ffcb55ec767df8a203c7a731226e7c3b6e0ca2abd061fa"
PINS = {
    HERE / "scalar-import.json": "6f0de901640eba18303ac1e50cd7abcd31ad4da7157cfa72c9d4ce3d651b2332",
    INVERSE / "evidence.json": "d91f4ebad7a471d4146266d43d1ebe5c998e5ad4fb950f4dbcbf239f6239d249",
    CONTRACT / "evidence.json": "446869b47dff461516bbfa13fc745e1628257191744522e023300b34e2b495d3",
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(args):
    require(__debug__, "enabled assertions required")
    for path, pin in PINS.items():
        require(sha(path.read_bytes()) == pin, f"different predecessor: {path.name}")
    prior = json.loads((INVERSE / "evidence.json").read_bytes())
    contract = json.loads((CONTRACT / "evidence.json").read_bytes())
    inputs = json.loads((HERE / "scalar-import.json").read_bytes())
    require(sha(args.solver.read_bytes()) == inputs["tools_sha256"]["solver"], "different solver")
    require(sha(args.elf.read_bytes()) == inputs["client_sha256"] == CLIENT, "different revised client")
    for report in (prior, contract):
        for rel, expected in report["inputs_sha256"].items():
            require(sha((ROOT / rel).read_bytes()) == expected, "different proof dependency " + rel)

    image = args.elf.read_bytes()
    route = curve_route.check(image, args.solver)
    elf = dispatch.integration.native.elf
    symbols, _ = elf.machine.symbols(image)
    def linked(name):
        row, = [s for s in symbols if s["symbol"] == name]
        return row["address"], elf._linked_data(image, row["address"], row["size"], 5)

    callback = linked("ossl_ecdsa_simple_verify_sig")
    require(callback[0] == int(route["callback"], 16), "different signature callback")
    method = int(route["group_method"], 16)
    override, = struct.unpack("<Q", dispatch.relro(image, method + 400, 8))
    require(override == 0, "group overrides order inversion")
    source = {name: linked(name) for name in (*routing.NAMES, *routing.SETUP)}
    dispatch.words(callback, 0x3cbba4, "f9400682 aa1503e0 aa1a03e1 aa1303e3")
    dispatch.bl(callback, 0x3cbbb4, source[routing.INV][0])
    paths = routing.run(source, dispatch.N, override)
    setup_instructions = routing.setup(source)
    controls = routing.controls(source, dispatch.N, override)
    require(paths["executions"] == prior["machine"]["executions"]
            and controls == prior["semantic_controls"], "different inverse paths or mutation diagnoses")

    window_record = WINDOW / "evidence.json"
    require(sha(window_record.read_bytes()) == contract["parents_sha256"][str(window_record.relative_to(ROOT))],
            "different fixed-window predecessor")
    previous_window = json.loads(window_record.read_bytes())
    sys.path.insert(0, str(WINDOW))
    spec = importlib.util.spec_from_file_location("inverse_window", WINDOW / "check.py")
    window = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(window)
    routines, rom = window.linked(image)
    decoded = window.code(routines)
    # Exercise each failing conversion/product return at its reached call site.
    schedule = window.Runner(decoded, routines, dispatch.N, rom, 0).verify()
    require(schedule == previous_window["schedule"], "different successful or failed fixed-window routes")
    window_controls = window.controls(routines, rom)
    require(window_controls == previous_window["semantic_controls"], "different fixed-window counterexamples")

    # Use a fresh interpreter for the graph extractor and its distinct module search path.
    output = subprocess.check_output([sys.executable, "-B", CONTRACT / "circuit.py", ROOT, args.elf], timeout=240)
    graph = json.loads(output)
    for name, pin in graph["inputs"].items():
        require(contract["inputs_sha256"].get(name) == pin, "unbound graph input " + name)
    edges = graph["program"]
    edge_hash = sha(json.dumps(edges, separators=(",", ":")).encode())
    expected = contract["graph"]
    require(graph["order"] == dispatch.N and edge_hash == expected["ordered_edges_sha256"]
            and len(edges) == expected["core_calls"] and graph["result"] == expected["result_node"]
            and len(graph["digits"]) == expected["gathers"], "different ordered exponentiation graph")
    require(graph["substituted_last_operand"] == contract["semantic_controls"]["final_table_operand_as_one"],
            "different graph control")
    with tempfile.TemporaryDirectory(prefix="revised-order-inverse-") as tmp:
        native = ordinary.replay(args, ROOT, Path(tmp), image, CLIENT, dispatch.N)
    require(native == prior["native"], "different public inverse vectors")
    tools = {name: sha(Path(shutil.which(str(getattr(args, name)))).read_bytes())
             for name in ("clang", "lld", "qemu", "solver")}
    tools["llvm"] = graph["llvm_sha256"]
    require(all(inputs["tools_sha256"][key] == val for key, val in tools.items()), "different native tools")
    files = set(PINS) | {window_record, WINDOW / "check.py", Path(__file__).resolve(), INVERSE / "fixture.c", PROOF / "client-p384/fixture.S",
                         ROOT / "experiments/arm64-client/profiles.json", *(ROOT / rel for rel in graph["inputs"])}
    for module in tuple(sys.modules.values()):
        origin = getattr(module, "__file__", None)
        if origin:
            path = Path(origin).resolve()
            if path.suffix == ".py" and path.is_relative_to(ROOT) and "target" not in path.parts:
                files.add(path)
    return {"client_sha256": CLIENT, "callback": hex(callback[0]), "inverse_call": "0x3cbbb4",
            "default_group_method": hex(method), "inverse_method_slot": 400, "inverse_method_value": override,
            "order_hex": hex(dispatch.N), "exponent_hex": hex(dispatch.N-2), "wrapper_paths": paths,
            "montgomery_setup": {"paths": 8, "distinct_instructions": setup_instructions},
            "graph": {"ordered_edges_sha256": edge_hash, "core_calls": len(edges), "gathers": len(graph["digits"]),
                      "result_node": graph["result"], "stack_mod_64": expected["stack_mod_64"]},
            "fixed_window": {k: schedule[k] for k in ("failed_wrapper_or_conversion_returns",
                                                       "distinct_instruction_addresses", "operand_aliases")},
            "semantic_controls": controls | window_controls | {"final_table_operand_as_one": graph["substituted_last_operand"]},
            "linked_inverse_symbols": {name: {"pc": hex(pc), "bytes": len(code), "sha256": sha(code)}
                                       for name, (pc, code) in source.items()},
            "native": native, "tools_sha256": tools,
            "inputs_sha256": {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in sorted(files)}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("solver", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    print(json.dumps(verify(parser.parse_args()), indent=2, sort_keys=True))
