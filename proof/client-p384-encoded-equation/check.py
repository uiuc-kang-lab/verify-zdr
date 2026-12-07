"""Join the exact linked ECDSA callback with the P-384 SEC1 mathematical decoder."""

import argparse
import inspect  # noqa: F401 -- preload stdlib before historical ELF tooling adds a local inspect.py.
import json
import os
import sys
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROOF = HERE.parent
for name in ("client-p384", "client-p384-equation", "client-p384-point-double"):
    sys.path.append(str(PROOF / name))
from dispatch import CLIENT, REV, bl, integration, selected, words
from kernel import main as replay_kernel
from native_join import execute

PARENTS = {
    "client-p384-equation": "b45e4e97b2b03bdcd22dd6a5e9716c85a53c76ef325f634a3a4af0f97d382f6a",
    "client-p384-sec1-math": "fa040bc8684eb4604854bf2d90a33d8ac30fde22b801e1a13a99f801b688caa4",
    "client-p384-import": "3dae8fc081ab686233e295532df5b682a4a5246256472926ee568cb638c7733c",
    "client-p384-key-copy": "216cfa137fbdf91320aba9b2c87312ec10d3dad38cbb79ae93ff3c756cb5d557",
}
CLAIMS = [
    "WIRE_KEY_DECODE",
    "P384_SIGNATURE_WITNESS_UNIQUE",
    "P384_CALLBACK_UNIQUE_WITNESS",
    "ENCODED_ES384_REJECTS",
    "ENCODED_ES384_ACCEPTS_IFF",
    "ENCODED_ES384_NATIVE_ROWS",
    "ES384_SPLIT_APPEND",
    "ES384_SPLIT_POSITION",
    "RAW_ES384_REJECTS_LENGTH",
    "RAW_ES384_ACCEPTS_IFF",
]


def digest(data):
    return sha256(data).hexdigest()


def check(args):
    parents = {}
    for name, expected in PARENTS.items():
        data = (PROOF / name / "evidence.json").read_bytes()
        receipt = json.loads(data)
        if digest(data) != expected or receipt["client_sha256"] != CLIENT:
            raise ValueError("different image or proof parent " + name)
        source_map = receipt["inputs_sha256"] if name == "client-p384-import" else receipt["sources_sha256"]
        for path, pin in source_map.items():
            if digest((ROOT / path).read_bytes()) != pin:
                raise ValueError("different proof input " + path)
        parents[name] = receipt
    callback, generated = execute(args.elf)
    if json.loads(json.dumps(callback)) != parents["client-p384-equation"]["callback"]:
        raise ValueError("the recovered native expression differs from the certified callback")
    clone = parents["client-p384-key-copy"]["caller_route"]
    if clone["coordinates"] != list("xyz") or clone["callback_public_point"] != "0x3cb98c":
        raise ValueError("different key material in the callback")
    imports = parents["client-p384-import"]
    splitter = imports["native_functions"]["p384_signature10components"]
    pc = int(splitter["address"], 16)
    raw_elf, _, img = selected(args.elf)
    body = integration.native.elf._linked_data(raw_elf, pc, splitter["bytes"], 5)
    if digest(body) != splitter["sha256"] or imports["signature_import_calls"] != ["0x38f6a4", "0x38f6e4"]:
        raise ValueError("different native signature split or imports")
    # The caller tests the result of components(). On success its returned
    # slices are (base,48) and (base+48,48); wrong length stores a null option.
    bl(img["nitro"], 0x38F424, pc)
    words(
        (pc, body),
        pc,
        "f101803f 540000e1 52800609 9100c00a f9000100 a900a909 f9000d09 d65f03c0 f900011f d65f03c0",
    )
    articles = [PROOF / "client-p384-sec1-math" / name for name in ("curve.ml", "bytes.ml")] + [
        HERE / "encoded.ml",
        HERE / "raw_signature.ml",
    ]
    extra = generated + "\n".join(path.read_text() for path in articles)
    extra += (
        "\nList.iter (fun th -> if hyp th <> [] || frees(concl th) <> [] then "
        'failwith "open encoded ECDSA theorem"; print_thm th) [' + ";".join(CLAIMS) + "];;\n"
    )
    # This is the unmodified #341 runner. It reconstructs its original numerical
    # article, then loads these additional theorems and checks the total axiom set.
    replay = replay_kernel(args, extra)
    sources = [
        *articles,
        Path(__file__).resolve(),
        PROOF / "client-p384-equation/native_join.py",
        PROOF / "client-p384-equation/kernel.py",
        PROOF / "client-p384-equation/equation.ml",
        PROOF / "client-p384-equation/schedule.ml",
        PROOF / "client-p384-inverse/inverse.ml",
        PROOF / "client-p384-point-mul/horner.ml",
        PROOF / "client-p384-point-double/algebra.py",
        PROOF / "client-p384/dispatch.py",
        PROOF / "client-p384/equation.py",
        PROOF / "client-p384/scalars.py",
    ]
    return {
        "schema": 1,
        "client_sha256": CLIENT,
        "client_source_revision": REV,
        "parents_sha256": {f"proof/{k}/evidence.json": h for k, h in PARENTS.items()},
        "sources_sha256": {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in sources},
        "generated_callback_article_sha256": digest(generated.encode()),
        "callback_pc": callback["callback"],
        "callback_cutpoints_replayed": callback["paths"],
        "key_getter_return": clone["callback_public_point"],
        "wire_signature_splitter": splitter,
        "ordered_component_imports": imports["signature_import_calls"],
        "closed": CLAIMS,
        "hol": replay,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument(
        "--hol", type=Path, default=os.environ.get("HOLLIGHT_DIR"), required="HOLLIGHT_DIR" not in os.environ
    )
    parser.add_argument("--hol-fifo", type=Path)
    parser.add_argument("--hol-include", type=Path, action="append", default=[])
    parser.add_argument("--hol-shared", type=Path)
    print(json.dumps(check(parser.parse_args()), sort_keys=True, indent=2))
