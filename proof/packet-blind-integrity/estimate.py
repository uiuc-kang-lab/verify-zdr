"""Transfer exactly the zero-encryption integrity leaves to ChaCha20 block zero."""
import argparse
from fractions import Fraction
from hashlib import sha256
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
GAME_SHA = "9027c2584ff9a1e7f012b659d84ab288f9209d18fc4bfc82f19a4eaf64931215"
FRONTIER_SHA = "04c9530ff174321e1d384d4efc646b0e0a18a2785399f73f97fe73b72a0def22"
MODULUS = 2**128
LEAVES = (0, 23, 24, 25, 26)
GAME = "ChaCha20-IETF-20-rounds/block-counter-0/first-32-bytes/256-bit-uniform-key/96-bit-nonce-RF"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def frontier(root):
    base = root / "proof/packet-resource-frontier"
    receipt = (base / "evidence.json").read_bytes()
    require(sha256(receipt).hexdigest() == FRONTIER_SHA, "unrecognized signed resource frontier")
    expected = json.loads(receipt)["inputs_sha256"]
    path = base / "risk_calls.py"
    require(sha256(path.read_bytes()).hexdigest() == expected["proof/packet-resource-frontier/risk_calls.py"], "changed parent calculator")
    spec = importlib.util.spec_from_file_location("blind_frontier", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def plan(root, workload, source):
    sheet = source.template(workload, root)
    require(sheet["game_sha256"] == GAME_SHA, "different packet game")
    rows = []
    exposed = []
    for row in sheet["leaves"]:
        if row["primitive"] != "P_encctxt":
            continue
        time, enc, dec, plain, wire, ead, dad = row["arguments"]
        require(enc["kind"] == dec["kind"] == "integer", "unknown AEAD query limit")
        if enc["value"]:
            exposed.append({"leaf": row["leaf"], "coefficient": row["coefficient"]})
            continue
        require(plain["kind"] == ead["kind"] == "absent" and
                wire["kind"] == dad["kind"] == "bytes" and time["kind"] == "time",
                "zero-encryption signature or byte domain changed")
        q = dec["value"]
        ad, limit = dad["upper"], wire["upper"]
        # Malformed short candidates can be rejected without an oracle query.
        # Each full candidate authenticates two padded sections and one length block.
        blocks = None if limit is None else (0 if limit < 16 else (ad+15)//16 + (limit-16+15)//16 + 1)
        calls = 0 if blocks == 0 else q
        ideal = Fraction(min(calls, MODULUS), MODULUS)
        row_scope = {
            "frontier_leaf_scope_sha256": row["scope_sha256"], "primitive": GAME,
            "inherited_time": time, "received_wire": wire, "associated_data": dad,
            "block_zero_queries_at_most": calls, "max_mac_blocks": None if blocks is None else q*blocks,
            "full_tag_compares_at_most": calls, "length_checks_at_most": q,
        }
        stamp = sha256(json.dumps(row_scope, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        rows.append({"leaf": row["leaf"], "coefficient": row["coefficient"], "original_call": row["original_call"],
                     "decrypt_queries": q, "ideal_upper": str(ideal), "domain_sha256": stamp, **row_scope})
    require(tuple(x["leaf"] for x in rows) == LEAVES, "changed zero-encryption leaf identities")
    known = Fraction(source.evaluate(workload,root)["known_upper_subtotal"])
    ideal_total = sum((r["coefficient"]*Fraction(r["ideal_upper"]) for r in rows), Fraction())
    return {"schema": "packet-blind-integrity-v1", "selected_game_sha256": GAME_SHA, "scope_sha256": sheet["scope_sha256"],
            "rows": rows, "encryption_exposed_integrity": exposed, "parent_game_terms": str(known),
            "weighted_ideal_tag_upper": str(ideal_total), "conditional_subtotal": str(known+ideal_total),
            "block_zero_advantages": None, "deployment_bound": None}


def blank(plan):
    return {"scope_sha256": plan["scope_sha256"], "primitive": GAME, "bounds": [
        {"leaf": r["leaf"], "domain_sha256": r["domain_sha256"], "advantage_upper_including_simulation": None}
        for r in plan["rows"]]}


def transfer(root, workload, source, block_certificate, existing=None):
    description = plan(root, workload, source)
    template = blank(description)
    source.fields(block_certificate, template, "ChaCha20 block-zero certificate")
    require(block_certificate["scope_sha256"] == template["scope_sha256"] and
            block_certificate["primitive"] == GAME, "different block-zero game or workload")
    incoming = block_certificate["bounds"]
    require(type(incoming) is list and len(incoming) == len(LEAVES), "missing or extra block-zero leaf")
    sheet = source.template(workload, root)
    original = existing if existing is not None else source.assumptions(sheet)
    source.evaluate(workload, root, original)
    cert = {**original, "bounds": [r.copy() for r in original["bounds"]]}
    parent_rows = {r["leaf"]:r for r in cert["bounds"]}
    for supplied, expected, row in zip(incoming, template["bounds"], description["rows"]):
        source.fields(supplied, expected, "block-zero leaf")
        require(type(supplied["leaf"]) is int and supplied["leaf"] == expected["leaf"] and
                supplied["domain_sha256"] == expected["domain_sha256"], "changed block-zero leaf or scope")
        risk = supplied["advantage_upper_including_simulation"]
        advantage = None
        if risk is not None:
            require(type(risk) in (str,int), "expected an exact advantage")
            advantage = Fraction(risk)
            require(0 <= advantage <= 1, "advantage outside the probability domain")
        if row["block_zero_queries_at_most"] == 0:
            advantage = Fraction()
        elif advantage is None:
            continue
        dst = parent_rows[row["leaf"]]
        upper = min(Fraction(1), advantage+Fraction(row["ideal_upper"]))
        if dst["upper"] is not None:
            upper = min(upper,Fraction(dst["upper"]))
        dst["upper"] = str(upper)
    return {"frontier_assumptions": cert, "application": source.evaluate(workload, root, cert)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=("inspect","assumptions","transfer"))
    parser.add_argument("workload",type=Path)
    parser.add_argument("--sources",type=Path,default=HERE.parents[1])
    parser.add_argument("--block-certificate",type=Path)
    parser.add_argument("--frontier-certificate",type=Path)
    args = parser.parse_args()
    root = args.sources.resolve()
    source = frontier(root)
    workload = source.read(args.workload)
    description = plan(root, workload, source)
    if args.mode == "transfer":
        cert = source.read(args.block_certificate) if args.block_certificate else blank(description)
        result = transfer(root,workload,source,cert,source.read(args.frontier_certificate) if args.frontier_certificate else None)
    else:
        require(args.block_certificate is None and args.frontier_certificate is None, "certificates require transfer")
        result = description if args.mode == "inspect" else blank(description)
    print(json.dumps(result,sort_keys=True,indent=2))


if __name__ == "__main__":
    main()
