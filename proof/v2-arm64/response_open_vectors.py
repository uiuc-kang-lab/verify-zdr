"""Run the archived RFC 8439 response vectors on the revised ARM64 client method."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import sys
import tempfile

from cryptography import __version__ as cryptography_version


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DECODER = HERE.parent / "model-decoder"
REVISED = "bd93ed4e2708748e61ffcb55ec767df8a203c7a731226e7c3b6e0ca2abd061fa"
STOCK = "ca67ce14c0ef058c086db2e25ad57742c716a0da8a1bb2131abb8d52c4a87828"
PATHS = "a2f79d92005bb469d649dacaf77cd350565b38e490dcbc8ab1f0923d2385351f"
REVISED_OPEN = "18f9acdb04e1afea91d64f102f7cbc6ab4a6c388b85a3b26d1c241e480f6aeb5"
VTABLE = 0x5f0d70


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(test, message):
    if not test:
        raise ValueError(message)


def pinned_json(path, expected):
    blob = path.read_bytes()
    require(digest(blob) == expected, "different evidence " + str(path))
    return json.loads(blob)


def tool_path(name):
    path = shutil.which(name)
    if path is None:
        raise ValueError("missing tool " + name)
    return Path(path).resolve()


def run(client, clang, lld, qemu):
    stock = pinned_json(DECODER / "client_response_open_evidence.json", STOCK)
    paths = pinned_json(HERE / "response-open-paths.json", PATHS)
    require(paths["client_sha256"] == REVISED and paths["stock_open_sha256"] == STOCK
            and paths["checker_sha256"] == digest((HERE / "response_open_paths.py").read_bytes()),
            "different revised response-open article")
    for name, expected in stock["input_sha256"].items():
        require(digest((ROOT / name).read_bytes()) == expected, "different archived input " + name)
    tools = {name: digest(path.read_bytes())
             for name, path in (("clang", clang), ("lld", lld), ("qemu", qemu))}
    require(tools == stock["tool_sha256"], "different native tools")
    image = client.read_bytes()
    require(digest(image) == REVISED, "different revised client")

    sys.path.insert(0, str(DECODER))
    # check_decoder selects the original repository ELF reader and linked runner.
    import check_decoder
    import check_integration

    require(check_decoder.ROOT == ROOT, "different native proof checkout")
    read = check_integration.native.elf._linked_data
    row = json.loads((DECODER / "client-second-layout.json").read_bytes())["client_open"]
    require(row == stock["symbols"]["client_open"], "different original public method")
    require(row["pc"] == "0x5137d0" and row["bytes"] == 248, "different open entry or extent")
    row["sha256"] = digest(read(image, int(row["pc"], 16), row["bytes"], 5))
    require(row["sha256"] == REVISED_OPEN, "different revised public method")
    for offset, pc in ((32, 0x514518), (48, 0x514534)):
        target = int.from_bytes(read(image, VTABLE + offset, 8, 6), "little")
        require(target == pc, "different revised cipher method")

    with tempfile.TemporaryDirectory() as directory:
        stage = Path(directory)
        asm = (DECODER / "client_response_open_fixture.S").read_text()
        old = "    mov x10, #0x0d50\n    movk x10, #0x005f, lsl #16"
        require(asm.count(old) == 1, "different fixture vtable load")
        asm = asm.replace(old, old.replace("#0x0d50", "#0x0d70"))
        (stage / "client_response_open_fixture.S").write_text(asm)
        (stage / "client-second-layout.json").write_text(json.dumps({"client_open": row}))
        runner = stage / "client_response_open_vectors.py"
        shutil.copyfile(DECODER / runner.name, runner)
        spec = importlib.util.spec_from_file_location("revised_open_vectors", runner)
        vectors = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(vectors)
        # The original validator builds and checks all ELF load segments, then
        # consumes every output record from both QEMU processes to exact EOF.
        executed = vectors.run(client, stage, clang, lld, qemu, REVISED)
    require(executed == stock["executed"], "different response vector coverage")
    return {
        "checker_sha256": digest(Path(__file__).read_bytes()),
        "client_sha256": REVISED,
        "stock_open_evidence_sha256": STOCK,
        "revised_open_paths_sha256": PATHS,
        "revised_method": row,
        "cipher_vtable": hex(VTABLE),
        "staged_fixture_sha256": digest(asm.encode()),
        "vector_source_sha256": stock["input_sha256"]["proof/model-decoder/client_response_open_vectors.py"],
        "cryptography_version": cryptography_version,
        "tool_sha256": tools,
        "executed": executed,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("--clang", default="clang-19")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    evidence = run(args.client.resolve(), *(tool_path(name) for name in (args.clang, args.lld, args.qemu)))
    print(json.dumps(evidence, sort_keys=True, indent=2))
