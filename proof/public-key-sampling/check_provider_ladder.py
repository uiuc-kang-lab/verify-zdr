"""Produce a stock HOL Light replay of the field-level public projection in the Noise driver."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys

import check_public_class as public
import provider_ladder as provider

HERE, ROOT = provider.HERE, provider.ROOT
NATIVE = ROOT / "experiments/static-sha256"
ARTICLE = HERE / "rfc7748_public_provider.ml"
EXPORTS = [
    "DALEK_PUBLIC_SOURCE_STEP", "DALEK_PUBLIC_ORIENTED_STEP", "DALEK_PUBLIC_LADDER_BIT",
    "DALEK_PUBLIC_PREFIX_STEP", "DALEK_PUBLIC_FOUR_BITS", "DALEK_PUBLIC_INVERSION",
    "DALEK_PUBLIC_AFFINE", "DALEK_PUBLIC_PROJECTION", "DALEK_PUBLIC_ROUTER_MEMBERSHIP",
]
CONTROLS = {
    "scalar": ("caller", "[true, false, false, false]", "[true, false, false, true]"),
    "coefficient": (provider.CONSTANTS, "[121666, 0, 0, 0, 0]", "[121665, 0, 0, 0, 0]"),
    "inverse": (provider.FIELD, "let t20 = t19.pow2k(5);", "let t20 = t19.pow2k(4);"),
    "branch": (provider.MONT, "(prev_bit ^ cur_bit) as u8", "(prev_bit & cur_bit) as u8"),
}
PARTS = [
    (NATIVE / "dalek_ladder_loop.ml", ["dalek_select_pair"]),
    (HERE / "rfc7748_canonical_peer.ml", ["DALEK_PEER_DIFF_SYM", "DALEK_PEER_LADDER_ZERO"]),
    (HERE / "rfc7748_public_class.ml", [
        "noise_public_decode", "noise_public_class", "noise_public_double", "noise_public_project",
        "NOISE_PUBLIC_DOUBLE", "NOISE_PUBLIC_INITIAL_PAIR", "NOISE_PUBLIC_LADDER_EIGHT",
        "NOISE_PUBLIC_PROJECT_PAIR", "NOISE_PUBLIC_THREE_DOUBLINGS"]),
    (NATIVE / "dalek_pow_chain.ml", ["dalek_field_power", "DALEK_POWER_MUL", "DALEK_POWER_SQR"]),
    (NATIVE / "dalek_quotient.ml", ["DALEK_INVERSE_POWER", "DALEK_AFFINE_QUOTIENT"]),
]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def article(control=None):
    package, checksum, sources = provider.package()
    caller = provider.PROJECTOR.read_text()
    qualified = sources | {"caller": caller}
    if control:
        key, old, new = CONTROLS[control]
        if qualified[key].count(old) != 1:
            raise ValueError("ambiguous mutation site " + control)
        qualified[key] = qualified[key].replace(old, new)
    extracted, cost = provider.extract(qualified, qualified["caller"])
    parts = ['let DALEK_PRIME_FIELD = REWRITE_RULE[P_25519] PRIME_P25519;;']
    for path, names in PARTS:
        for name in names:
            matches = re.findall(r"^let " + name + r" =.*?;;", path.read_text(), re.M | re.S)
            if len(matches) != 1:
                raise ValueError("changed declaration " + name)
            parts.append(matches[0])
    parts.append(extracted)
    proof = ARTICLE.read_text()
    if re.findall(r"^let (DALEK_PUBLIC_\w+) = prove", proof, re.M) != EXPORTS:
        raise ValueError("changed provider theorem inventory")
    for name in EXPORTS:
        proof = proof.replace("let " + name + " = prove", f'print_endline "Checking {name}";;\nlet {name} = prove')
    parts.append(proof)
    parts.append("""
if not (aconv (concl DALEK_PUBLIC_PROJECTION)
    `!wire. dalek_public_projection wire = noise_public_class wire`) ||
   not (aconv (concl DALEK_PUBLIC_ROUTER_MEMBERSHIP)
    `!wire stored. MEM (dalek_public_projection wire) (MAP dalek_public_projection stored) <=>
         ?prior. MEM prior stored /\\ noise_public_class wire = noise_public_class prior`)
then failwith "unexpected projection or membership statement";;
""")
    parts.append('List.iter (fun th -> if frees (concl th) <> [] then failwith "free theorem variable") ['
                 + "; ".join(EXPORTS) + "];;")
    parts.append(public.integration.native.proof_footer(EXPORTS))
    text = "\n\n".join(parts)
    paths = [p for p, _ in PARTS] + [ARTICLE, Path(__file__), Path(provider.__file__), provider.PROJECTOR,
                                     ROOT / "tee/Cargo.lock", ROOT / "proof/native-wipe/check.py",
                                     HERE / "public-class-evidence.json", ROOT / "proof/noise-packets/flight-history-evidence.json"]
    return text, {
        "crate": package, "archive_sha256": checksum,
        "crate_sources_sha256": {p: digest(s.encode()) for p, s in sources.items()},
        "inputs_sha256": {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in paths},
        "extracted_field_model_sha256": digest(extracted.encode()), "operations_per_projection": cost,
        "article_sha256": digest(text.encode()),
    }


def qualify(logs):
    source, inputs = article()
    trailer = "BOUNDARY KERNEL JOB PASSED\n"
    expected_failure = {"scalar": "DALEK_PUBLIC_FOUR_BITS", "coefficient": "DALEK_PUBLIC_SOURCE_STEP",
                        "inverse": "DALEK_PUBLIC_INVERSION"}
    if set(logs) != {"qualified", *expected_failure} or not logs["qualified"].endswith(trailer):
        raise ValueError("incomplete provider kernel transcript")
    good = logs["qualified"].removesuffix(trailer)
    if re.findall(r"^Checking (\w+)$", good, re.M) != EXPORTS:
        raise ValueError("changed provider verification order")
    statements = public.integration.native.validate_log(good, EXPORTS)
    controls = {}
    for label, theorem in expected_failure.items():
        bad, _ = article(label)
        lines = logs[label].splitlines()
        checks = [line.removeprefix("Checking ") for line in lines if line.startswith("Checking ")]
        if (checks != EXPORTS[:EXPORTS.index(theorem)+1] or not lines[-1].startswith("Dynlink.Error ")
                or "Failure(" not in lines[-1] or "KERNEL JOB PASSED" in logs[label]
                or "ZDR_END_THEOREM" in logs[label]):
            raise ValueError("wrong negative-control failure: " + label)
        controls[label] = {"article_sha256": digest(bad.encode()), "failed_at": theorem}
    try:
        article("branch")
    except ValueError as exc:
        if str(exc) != "changed public bit iterator or swap order":
            raise
        controls["branch"] = {"source_rejection": str(exc)}
    else:
        raise ValueError("changed swap order accepted")
    return {
        **inputs, "closed_statements_sha256": {n: digest(t.encode()) for n, t in statements.items()},
        "stock_curve_kernel": json.loads((HERE / "public-class-evidence.json").read_bytes())["curve_library"],
        "staged_ocaml_source_sha256": digest(("open Hol_lib;;open Curveup;;\n" + source).encode()),
        "transcript_sha256": {key: digest(value.encode()) for key, value in logs.items()},
        "negative_controls": controls, "whole_application_proved": False,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--control", choices=sorted(CONTROLS), help="build a negative control")
    parser.add_argument("--inputs", action="store_true", help="print identities of the selected proof inputs")
    parser.add_argument("--check-evidence", action="store_true", help="validate the recorded kernel replay and input hashes")
    args = parser.parse_args()
    if args.check_evidence:
        if args.control or args.inputs:
            parser.error("--check-evidence inspects the entire recorded replay")
        logs = json.loads(gzip.decompress((HERE / "provider-ladder-kernel.json.gz").read_bytes()))
        if qualify(logs) != json.loads((HERE / "provider-ladder-evidence.json").read_bytes()):
            raise ValueError("current inputs or kernel results differ from the receipt")
        print(f"{len(EXPORTS)} closed provider theorems and {len(CONTROLS)} negative controls")
        sys.exit(0)
    text, inputs = article(args.control)
    if args.inputs:
        print(json.dumps(inputs, indent=2, sort_keys=True))
    else:
        sys.stdout.write('needs "EC/x25519.ml";;\n' + text)
