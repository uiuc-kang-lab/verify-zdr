"""Check exact upper envelopes for the selected bounded packet policy."""
import argparse
from fractions import Fraction
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
GAME = "9027c2584ff9a1e7f012b659d84ab288f9209d18fc4bfc82f19a4eaf64931215"
PINS = {
    "packet-blind-work": "afc6910112d7648e58a4ea80b6b72a0ee5ed48139715c6adfa7bf92b74cfaf53",
    "packet-exposed-tester-work": "7df90828e48211d3cd603eade50e702f1447f0ead4350ced65e1bc86f93650be",
    "packet-uniform-size-guard": "18ec66930e6e171eb239b65fc90358cb12a3b3bca15e065762a01ff530ea00a0",
    "packet-resource-frontier": "04c9530ff174321e1d384d4efc646b0e0a18a2785399f73f97fe73b72a0def22",
    "packet-exposed-integrity": "8ead72efe1ccc38d692d5cb4cfe035c02305a015b964c9802baade553efa564b",
}
BLIND = (0, 23, 24, 25, 26)
EXPOSED = (19, 21, 22, 30)
BLOCK0 = "ChaCha20-IETF-block-zero-low32-vs-random"
BLOCK = "ChaCha20-IETF-full-block-vs-random"

def need(condition, explanation):
    if not condition:
        raise ValueError(explanation)

def fields(x, keys):
    need(type(x) is dict and set(x) == set(keys), "unexpected fields; expected " + ", ".join(keys))

def natural(x):
    need(type(x) is int and x >= 0, "expected an exact natural number")
    return x

def rational(x):
    need(type(x) in (int, str), "expected an integer or rational string")
    n = Fraction(x)
    need(n >= 0, "negative upper bound")
    return n

def probability(x):
    n = rational(x)
    need(n <= 1, "probability exceeds one")
    return n

def digest(x):
    return sha256(json.dumps(x, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()).hexdigest()

def identifier(x):
    need(type(x) is str and re.fullmatch(r"[a-f0-9]{64}", x), "expected lowercase SHA-256")
    return x

def load_json(path):
    def unique(pairs):
        out = {}
        for k, v in pairs:
            need(k not in out, "duplicate JSON field " + k)
            out[k] = v
        return out
    def inexact(_):
        raise ValueError("use exact rational strings")
    return json.loads(path.read_bytes(), object_pairs_hook=unique, parse_float=inexact, parse_constant=inexact)

def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj

def predecessors(root):
    proof = root / "proof"
    for name, pin in PINS.items():
        source = proof / name / "evidence.json"
        need(sha256(source.read_bytes()).hexdigest() == pin, "changed parent " + name)
        receipt = load_json(source)
        need(receipt["selected_game_sha256"] == GAME, "different packet process")
        for path, expected in receipt["inputs_sha256"].items():
            need(sha256((root / path).read_bytes()).hexdigest() == expected, "changed predecessor source " + path)
    sys.path.insert(0, str(proof / "packet-blind-work"))
    bw = module("certificate_blind_work", proof / "packet-blind-work/work.py")
    exposed = module("certificate_exposed_work", proof / "packet-exposed-tester-work/estimate_work.py")
    source = bw.api(root).frontier(root)
    integrity = module("certificate_exposed_integrity", proof / "packet-exposed-integrity/bounds.py")
    return bw, exposed, source, integrity

def environment(root, scenario):
    fields(scenario, ("subject_sha256", "time_unit", "workload"))
    identifier(scenario["subject_sha256"])
    need(type(scenario["time_unit"]) is str and scenario["time_unit"].strip(), "missing common time unit")
    bw, ew, source, integrity = predecessors(root)
    workload = scenario["workload"]
    sheet = source.template(workload, root)
    blind = bw.bounds(workload, root)
    exposed = ew.report(root, workload, "source_sized")
    terms = integrity.report(root, workload)
    need(sheet["game_sha256"] == blind["selected_game_sha256"] == exposed["game_sha256"] == GAME,
         "work/primitives refer to different processes")
    need([r["leaf"] for r in blind["rows"]] == list(BLIND) and
         [r["leaf"] for r in exposed["rows"]] == [r["leaf"] for r in terms["rows"]] == list(EXPOSED),
         "different nine-leaf partition")
    return {"root":root, "scenario":scenario, "source":source, "sheet":sheet, "bw":bw, "ew":ew,
            "blind":blind, "exposed":exposed, "terms":terms, "domain":digest([PINS, GAME, scenario])}

def fees(env):
    unit = env["scenario"]["time_unit"]
    return {"domain_sha256":env["domain"],
            "blind":{"scope_sha256":env["blind"]["scope_sha256"], "units":unit, "basis":"",
                     "rate_upper":dict.fromkeys(env["bw"].BASIS)},
            "exposed":{"work_scope_sha256":env["exposed"]["work_scope_sha256"], "unit":unit, "basis":"",
                       "rates":dict.fromkeys(env["ew"].FEES)}}

def priced_times(env, costs):
    if costs is None:
        return {}
    fields(costs, ("domain_sha256", "blind", "exposed"))
    need(costs["domain_sha256"] == env["domain"], "rates belong to another subject")
    unit = env["scenario"]["time_unit"]
    times = {}
    if costs["blind"] is not None:
        out = env["bw"].price(env["blind"], costs["blind"])
        need(out["units"] == unit, "blind rates use different time units")
        times.update({r["leaf"]:(r["original_alias"], r["total_upper"]) for r in out["conditional"]})
    if costs["exposed"] is not None:
        out = env["ew"].price(env["exposed"], costs["exposed"])
        need(out["unit"] == unit, "exposed rates use different time units")
        times.update({r["leaf"]:(r["alias"], r["total_upper"]) for r in out["per_leaf"]})
    return times

def axes_original(row):
    out = []
    for c in row["arguments"]:
        if c["kind"] in ("time", "bytes", "integer"):
            val = c["value"] if c["kind"] == "integer" else c["upper"]
            out.append({"argument":c["argument"], "kind":c["kind"], "required":val})
        else:
            need(c["kind"] in ("absent", "clamped_exponent"), "unknown signed argument kind")
    return out

def plan(env, costs=None):
    times = priced_times(env, costs)
    rows = {}
    for r in env["blind"]["rows"]:
        i = r["leaf"]; q = r["decryption_cap"]; alias = r["inherited_time"]["argument"]
        rows[i] = (BLOCK0, q, min(Fraction(1), Fraction(q, 2**128)), alias, r["weight"])
    for r, t in zip(env["exposed"]["rows"], env["terms"]["rows"]):
        i = r["leaf"]; alias = r["signed_time"]["argument"]
        need(t["leaf"] == i and r["opens"] == t["dec"] and r["weight"] == t["weight"] and t["enc"] == 1,
             "changed exposure, decryption count or coefficient")
        ideal = Fraction(t["source_sized"]["ideal_units"], 2**106)
        rows[i] = (BLOCK, r["full_block_query_cap"], min(Fraction(1), ideal), alias, r["weight"])
    domain = digest([env["domain"], costs])
    leaves = []
    for r in env["sheet"]["leaves"]:
        i = r["leaf"]
        if r["source_value"] is not None:
            continue
        if i in rows:
            primitive, q, ideal, alias, w = rows[i]
            need(r["primitive"] == "P_encctxt" and r["coefficient"] == w and r["arguments"][0]["argument"] == alias,
                 "different original integrity call")
            time_label, total = times.get(i, (alias, None))
            need(time_label == alias, "incorrect inherited time")
            axes = [{"argument":alias+" + tester", "kind":"time", "required":total},
                    {"argument":"block_queries", "kind":"integer", "required":q}]
        else:
            need(r["primitive"] != "P_encctxt", "unmatched integrity coefficient")
            primitive, ideal, axes = r["primitive"], Fraction(0), axes_original(r)
        if i in BLIND and rows[i][1] == 0:
            # With no decryptions the blind experiment returns false without querying its oracle.
            automatic = "0"
        else:
            automatic = "1" if ideal == 1 else None
        anchor = digest([domain, r["scope_sha256"], primitive, str(ideal), automatic, axes])
        leaves.append({"leaf":i, "original_call":r["call"], "coefficient":r["coefficient"],
                       "primitive":primitive, "ideal":str(ideal), "axes":axes,
                       "automatic":automatic, "domain_sha256":anchor})
    return {"domain_sha256":domain, "time_unit":env["scenario"]["time_unit"], "leaves":leaves,
            "first_refusal_domains":{arm:digest([env["domain"],"original_first_refusal",arm]) for arm in ("real","dummy")}}

def blank(p):
    return {"domain_sha256":p["domain_sha256"], "claims":[
        {"leaf":r["leaf"], "domain_sha256":r["domain_sha256"], "primitive":r["primitive"], "claim":None}
        for r in p["leaves"]], "original_first_refusal":None}

def accepted(claim, row):
    axes = row["axes"]
    fields(claim, ("evidence_sha256", "domain_sha256", "orientations", "upper", "through"))
    need(claim["domain_sha256"] == row["domain_sha256"] and claim["orientations"] == "both_signed_orientations",
         "claim does not cover this leaf in both orientations")
    identifier(claim["evidence_sha256"])
    vals = claim["through"]
    need(type(vals) is list and len(vals) == len(axes), "different resource dimension")
    for x, v in zip(axes, vals):
        cap = x["required"]; k = x["kind"]
        fields(v, ("argument", "maximum"))
        need(v["argument"] == x["argument"], "different resource coordinate")
        supplied = v["maximum"]
        if k == "bytes" and supplied == "all_byte_lengths":
            continue
        need(cap is not None, "finite claim on unresolved "+x["argument"])
        high = rational(supplied) if k == "time" else natural(supplied)
        need(high >= Fraction(cap), "insufficient coverage for "+x["argument"])
    return probability(claim["upper"])

def first_refusals(cuts, domains):
    if cuts is None:
        return None
    fields(cuts, ("real", "dummy"))
    out = []
    for arm in ("real", "dummy"):
        item = cuts[arm]
        fields(item, ("domain_sha256", "evidence_sha256", "total_weight", "first_refusal_weight_upper"))
        need(item["domain_sha256"] == domains[arm], "first-refusal evidence belongs to a different arm or subject")
        identifier(item["evidence_sha256"])
        total = natural(item["total_weight"]); weight = natural(item["first_refusal_weight_upper"])
        need(total > 0 and weight <= total, "invalid original first-refusal mass")
        out.append(Fraction(weight, total))
    return out

def evaluate(env, costs, certificate, target):
    target = probability(target)
    p = plan(env, costs)
    expected = blank(p)
    incoming = expected if certificate is None else certificate
    fields(incoming, expected)
    need(incoming["domain_sha256"] == p["domain_sha256"], "different subject, workload or rates")
    src = env["source"]; sheet = env["sheet"]; src_cert = src.assumptions(sheet)
    ys = incoming["claims"]
    need(type(ys) is list and len(ys) == len(p["leaves"]), "missing, duplicate or extra leaf")
    partial = sum((r["coefficient"] * Fraction(r["source_value"]) for r in sheet["leaves"]
                   if r["source_value"] is not None), Fraction(0))
    unresolved = []
    charges = []
    for r, y, dst in zip(p["leaves"], ys, src_cert["bounds"]):
        fields(y, ("leaf","domain_sha256","primitive","claim"))
        need(type(y["leaf"]) is int and y["leaf"] == r["leaf"] == dst["leaf"]
             and y["domain_sha256"] == r["domain_sha256"] and y["primitive"] == r["primitive"],
             "different leaf, reduction or resource envelope")
        ideal, w = Fraction(r["ideal"]), r["coefficient"]
        upper = None if y["claim"] is None else accepted(y["claim"], r)
        leaf = (Fraction(r["automatic"]) if r["automatic"] is not None else
                (None if upper is None else min(Fraction(1), ideal+upper)))
        if leaf is None and w:
            unresolved.append((r["leaf"],w))
        if leaf is not None:
            dst["upper"] = str(leaf)
        partial += w * (ideal if leaf is None else leaf)
        charges.append({"leaf":r["leaf"], "weight":w, "primitive_upper":None if upper is None else str(upper),
                        "signed_leaf_upper":None if leaf is None else str(leaf)})
    # Use the original 38-position signed assignment and ticket arithmetic once.
    app = src.evaluate(env["scenario"]["workload"], env["root"], src_cert)
    need(app["unresolved_active_leaves"] == [i for i,_ in unresolved], "original frontier disagrees on active coverage")
    cuts = first_refusals(incoming["original_first_refusal"],p["first_refusal_domains"])
    weights = sum(w for _,w in unresolved)
    guard = min(Fraction(1),partial) if not unresolved else None
    budget = target-partial
    out = {"domain_sha256":p["domain_sha256"],"selected_game_sha256":GAME,"strict_packet_target":str(target),
           "conditional_guarded_intercept":str(partial),"unresolved_active_leaves":[i for i,_ in unresolved],
           "unresolved_coefficient_sum":weights,"guarded_residual_to_target":str(budget),
           "common_missing_advantage_strict_upper":str(budget/weights) if budget>0 and weights else None,
           "guarded_packet_upper":None if guard is None else str(guard),
           "guarded_strict_target_certified":guard is not None and guard<target,
           "guarded_application":app if guard is not None else None,"leaf_charges":charges,
           "original_packet_upper":None,"original_residual_to_target":None,"original_strict_target_certified":False,
           "original_first_refusal_upper":None,"original_conditional_guess_upper":None,
           "original_packet_allowance":None,"deployment_inputs_verified":False}
    if guard is not None:
        need(Fraction(app["known_upper_subtotal"]) == partial,"weighted substitution differs from original expression")
    if cuts is not None:
        overhead = sum(cuts,Fraction(0))
        out["original_first_refusal_upper"] = [str(x) for x in cuts]
        out["original_residual_to_target"] = str(budget-overhead)
        if guard is not None:
            original = min(Fraction(1),guard+overhead)
            a = env["scenario"]["workload"]["application"]
            eps = (original*a["W"]).__floor__()
            before = app["before_packet_numerator"]
            guess = min(Fraction(1), Fraction(before+a["A"]*a["B"]*eps,app["fair_guess_denominator"]))
            out.update(original_packet_upper=str(original),original_strict_target_certified=original<target,
                       original_packet_allowance=eps,original_conditional_guess_upper=str(guess))
    return out

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("fees","inspect","certificate","evaluate"))
    parser.add_argument("scenario", type=Path)
    parser.add_argument("--sources",type=Path,default=HERE.parents[1])
    parser.add_argument("--fees",type=Path); parser.add_argument("--certificate",type=Path)
    parser.add_argument("--target",default="1/"+str(2**80))
    args = parser.parse_args()
    env = environment(args.sources.resolve(), load_json(args.scenario))
    rates = load_json(args.fees) if args.fees else None
    if args.mode=="fees":
        need(rates is None,"fees template takes no prices"); out = fees(env)
    elif args.mode=="evaluate":
        cert = load_json(args.certificate) if args.certificate else None
        out = evaluate(env,rates,cert,args.target)
    else:
        p = plan(env,rates); out = p if args.mode=="inspect" else blank(p)
    need(not args.certificate or args.mode=="evaluate","use the certificate with evaluate")
    print(json.dumps(out,indent=2,sort_keys=True))

if __name__=="__main__":main()
