"""Check ECDSA's scalar products on the ARM64 client exercised by the V2 hardware test."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

import capstone

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
sys.path[:0] = [str(PROOF / name) for name in
                ("client-p384-products", "client-p384-wide-remainder", "client-p384-remainder")]
import binding
import driver
import kernel
import layout
import words
import scalars
from equation import equation
from dispatch import N, integration
import curve_route

CLIENT = "bd93ed4e2708748e61ffcb55ec767df8a203c7a731226e7c3b6e0ca2abd061fa"
PRODUCTS = PROOF / "client-p384-products/evidence.json"
WIDE = PROOF / "client-p384-wide-remainder/evidence.json"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def decoder_digest():
    library = Path(capstone._cs._name)
    if not library.is_absolute():
        paths = {line.split(maxsplit=5)[-1] for line in Path("/proc/self/maps").read_text().splitlines()}
        library, = [Path(path) for path in paths if path.startswith("/")
                    and Path(path).name.split(".so")[0] == "libcapstone"]
    return digest(library.read_bytes())


def decode(image, names):
    elf = integration.native.elf
    symbols, _ = elf.machine.symbols(image)
    decoder = capstone.Cs(capstone.CS_ARCH_ARM64, capstone.CS_MODE_ARM)
    entries, code = {}, {}
    for name in sorted(names):
        symbol, = [s for s in symbols if s["symbol"] == name]
        pc, size = symbol["address"], symbol["size"]
        data = elf._linked_data(image, pc, size, 5)
        entries[name] = {"pc": hex(pc), "bytes": size, "sha256": digest(data)}
        decoded = list(decoder.disasm(data, pc))
        if len(decoded) * 4 != size:
            raise ValueError(f"incomplete decode of {name}")
        for i, ins in enumerate(decoded):
            if ins.address != pc + 4 * i or ins.size != 4:
                raise ValueError(f"wrong instruction extent in {name}")
            code[ins.address] = (ins.mnemonic, ins.op_str)
    return entries, code


def proof_inputs():
    root = PROOF.parent
    files = {PRODUCTS, WIDE, root / "experiments/arm64-client/profiles.json"}
    for module in tuple(sys.modules.values()):
        path = getattr(module, "__file__", None)
        if path:
            source = Path(path).resolve()
            if source.suffix == ".py" and any(source.is_relative_to(p) for p in (PROOF, root / "experiments")):
                files.add(source)
    return {str(p.relative_to(root)): digest(p.read_bytes()) for p in sorted(files)}


def verify(client, solver):
    image = client.read_bytes()
    if not __debug__ or digest(image) != CLIENT:
        raise ValueError("expected the V2 development client and enabled proof assertions")
    products = json.loads(PRODUCTS.read_text())
    wide = json.loads(WIDE.read_text())
    if (digest(solver.read_bytes()) != wide["solver_sha256"]
            or digest(PRODUCTS.read_bytes()) != wide["parents_sha256"]["proof/client-p384-products/evidence.json"]):
        raise ValueError("solver or predecessor mismatch")
    names = set(products["linked_symbols"]) | set(wide["linked_symbols"])
    entries, code = decode(image, names)
    route = curve_route.check(image, solver)
    scalar_code = scalars.routines(image)
    scalar_checks = {"comparison": scalars.comparison(solver, scalar_code),
                     "range": scalars.range_query(solver, scalar_code),
                     "callback_paths": equation(scalar_code)}
    sites = binding.callback(code, entries)
    binding.algebra(solver)
    binding.narrow(solver, code, entries, N)
    for add, name in ((False, "bn_mul_words"), (True, "bn_mul_add_words")):
        pc = int(entries[name]["pc"], 16)
        for width in range(1, 7):
            words.row(solver, code, pc, width, add)
            words.polynomial(solver, width, add)
    normalizations = layout.normalize(solver, code, int(entries["bn_correct_top"]["pc"], 16))
    routes = 0
    for left in range(7):
        for right in range(7):
            for alias in (False, True):
                layout.layout(solver, code, entries, N, left, right, alias)
                routes += 1

    driver.product_leaf_layout(code, words.A, words.D)
    kernel.udiv_lemma(solver)
    kernel.rewrite_mul(solver)
    kernel.half_join(solver)
    kernel.math_digit(solver)
    kernel.next_window_bound(solver)
    kernel.callback_products(solver)
    path_counts = {name: kernel.paths(solver, code, name) for name in ("half_hi", "half_lo")}
    estimates = [kernel.paths(solver, code, "estimate", offset) for offset in range(7)]
    for add in (False, True):
        driver.leaf(solver, code, add)
        driver.row_algebra(solver, add)
    windows = []
    for width in range(13):
        expected = kernel.recurrence(solver, width)
        if driver.schedule(solver, code, entries, width) != expected:
            raise ValueError(f"wrong division schedule for {width} limbs")
        windows.append(expected)
    # The existing counterclaims find satisfiable witnesses for a carry off by
    # one and a reversed product-row weight on the actual instruction paths.
    words.row(solver, code, int(entries["bn_mul_words"]["pc"], 16), 3, False, wrong=True)
    layout.layout(solver, code, entries, N, 3, 3, True, wrong=True)
    return {"default_curve_dispatch": route, "scalar_checks": scalar_checks,
            "client_sha256": CLIENT, "solver_sha256": wide["solver_sha256"],
            "decoder": capstone.__version__, "decoder_library_sha256": decoder_digest(),
            "product_call_sites": sites, "product_width_alias_routes": routes,
            "normalization_classes": normalizations, "half_word_paths": path_counts,
            "estimate_paths_by_offset": estimates, "quotient_windows_by_width": windows,
            "inputs_sha256": proof_inputs()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("solver", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.client, args.solver), indent=2))
