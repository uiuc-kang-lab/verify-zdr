"""Measure the two stock padded operands and re-evaluate the four guarded ideal leaves."""
import hashlib
import importlib.util
import json
import os
import re
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
import tempfile

from cryptography.hazmat.primitives.ciphers import Cipher, algorithms
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
METER = PROOF / "packet-resource-frontier/metered-example.json"
GAME = "9027c2584ff9a1e7f012b659d84ab288f9209d18fc4bfc82f19a4eaf64931215"


def need(value, message):
    if not value:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def receipt(name):
    data = json.loads((PROOF / name / "evidence.json").read_bytes())
    for path, pin in data.get("inputs_sha256", data.get("source_sha256", {})).items():
        need(digest(ROOT / path) == pin, path)
    return data


def check_totals(actual):
    expected = dict(full_block_queries=2440, poly1305_blocks=9738, mac_input_bytes=155718,
                    payload_bytes=155718, wire_bytes=155782, framed_bytes=155798)
    need(actual == expected, "different four-tester totals")


def senders(work, exports):
    stock = load("work_stock", PROOF / "padded-stock-operands/check.py")
    qualified = stock.replay(exports, work)
    need(qualified == receipt("padded-stock-operands"), "different stock operands proof")
    replay = receipt("padded-routed-replay")
    args = [subprocess.check_output(["rustup","which","rustc"], text=True).strip(), "--edition=2021",
            "-L", f"dependency={Path(os.environ['ZDR_VERUS']).parent}", "-L", f"dependency={exports}",
            "--extern", f"stock_operands={work}/libstock_operands.rlib", HERE/"operands.rs", "-o", work/"operands"]
    subprocess.run(args, check=True)
    subprocess.run([work/"operands", work, replay["returned_text"]], check=True)
    tester = load("work_traffic", PROOF/"packet-traffic-privacy/tester.py")
    auth = load("work_auth", PROOF/"packet-exposed-tester-work/tester.py")
    nonce, ad = bytes(12), b""
    rows, totals, controls = {}, {}, []
    for role, key, old_cap, cap in [("request",bytes(range(32)),16401,16405),
                                     ("response",bytes(range(32,64)),61450,61454)]:
        for side in ("real", "alternate"):
            path = work / f"{role}.{side}"
            plain = path.read_bytes()
            query = (nonce, ad, plain)
            counters = []
            def block(n, c):
                counters.append(c)
                return Cipher(algorithms.ChaCha20(key,c.to_bytes(4,"little")+n),None).encryptor().update(bytes(64))
            def run(limit):
                return tester.run(auth, block, lambda:query, lambda q,wire:wire, False, limit)
            try:
                run(old_cap)
            except ValueError as e:
                need("outside the admitted plaintext domain" in str(e) and not counters, "old-cap rejection")
            else:
                raise ValueError("legacy guard accepted new operand")
            controls.append(f"{role}.{side}: legacy cap rejected before oracle call")
            wire, stats = run(cap)
            need(len(plain)==cap and wire==ChaCha20Poly1305(key).encrypt(nonce,plain,ad), "AEAD mismatch")
            need(counters==list(range(1+(cap+63)//64)), "wrong counter trace")
            need(stats["poly1305_blocks"]==1+(cap+15)//16, "wrong MAC trace")
            stats["framed_bytes"] = 4 + len(wire)
            need(stats["framed_bytes"]==replay["complete_frame_bytes"][role], "different routed width")
            for name, value in stats.items():
                totals[name] = totals.get(name, 0) + value
            rows[path.name] = dict(plaintext_sha256=digest(path), wire_sha256=hashlib.sha256(wire).hexdigest(),
                                   implementation_work=stats)
    check_totals(totals)
    for k in totals:
        try:
            check_totals({**totals,k:totals[k]-1})
        except ValueError:
            controls.append("understate "+k)
        else:
            raise ValueError("accepted incorrect "+k)
    return rows, totals, controls


def guarded_widths(rows):
    staged = load("work_guard", PROOF/"padded-packet-guard/check.py").adapt()
    matches = re.findall(r"Input::(InitiatorSend|ResponderSend|InitiatorReceive|ResponderReceive)=>n==(\d+),", staged)
    need(len(matches)==len(dict(matches))==4, "missing typed fixed width")
    fixed = {name:int(width) for name,width in matches}
    for role,send,receive in [("request","InitiatorSend","ResponderReceive"),("response","ResponderSend","InitiatorReceive")]:
        for side in ("real","alternate"):
            cost = rows[f"{role}.{side}"]["implementation_work"]
            need((fixed[send],fixed[receive])==(cost["payload_bytes"],cost["wire_bytes"]), "guard/tester length mismatch")
    return {19:(fixed["InitiatorSend"],fixed["ResponderReceive"]),
            21:(fixed["ResponderSend"],fixed["InitiatorReceive"]),22:(0,16),30:(0,16)}


def exposed(widths):
    frontier = load("work_estimate", PROOF/"packet-blind-integrity/estimate.py").frontier(ROOT)
    sheet = frontier.template(json.loads(METER.read_bytes()), ROOT)
    bounds = load("work_poly", PROOF/"packet-exposed-integrity/bounds.py")
    need(sheet["game_sha256"]==GAME==bounds.GAME, "different signed game")
    dated = receipt("packet-exposed-integrity")
    need(dated["selected_game_sha256"]==GAME, "different CryptoVerif binder record")
    result = []
    for slot in sheet["leaves"]:
        if slot["primitive"] != "P_encctxt" or not slot["arguments"][1]["value"]:
            continue
        i = slot["leaf"]
        g, plain, wire, port, _, _, ad = bounds.SLOTS[i]
        time, enc, dec, pc, wc, ead, dad = slot["arguments"]
        need(enc["value"]==1 and ead["upper"]==dad["upper"]==ad and
             (pc["argument"],wc["argument"])==(f"maxlength(game {g}: {plain})",f"maxlength(game {g}: {wire})"),
             "wrong signed leaf")
        need(dated["cv_bindings"][str(i)]["game"]==g, "wrong saved binder")
        p, w = widths[i]
        result.append(dict(leaf=i,game=g,port=port,time=time["argument"],opens=dec["value"],
                           coefficient=slot["coefficient"], **bounds.envelope(p,w,ad,dec["value"])))
    need([r["leaf"] for r in result]==list(widths), "different active exposed leaves")
    total = sum(r["ideal_units"]*r["coefficient"] for r in result)
    need(total==156336 and bounds.R==2**106, "different ideal subtotal")
    return dict(rows=result,weighted_ideal_units=total,denominator=bounds.R,
                weighted_ideal_upper=str(Fraction(total,bounds.R)))


def main(exports):
    for parent in ["packet-traffic-privacy","packet-exposed-tester-work"]:
        need(receipt(parent)["selected_game_sha256"]==GAME, "different primitive interpretation")
    with tempfile.TemporaryDirectory() as tmp:
        rows, totals, controls = senders(Path(tmp), exports)
    guard = receipt("padded-packet-guard")
    pins = [HERE/"check.py",HERE/"operands.rs",METER,PROOF/"packet-blind-integrity/estimate.py"]
    for name in ("packet-traffic-privacy","packet-exposed-tester-work","packet-exposed-integrity",
                 "padded-stock-operands","padded-routed-replay","padded-packet-guard"):
        pins.append(PROOF/name/"evidence.json")
    ideal = exposed(guarded_widths(rows))
    domain = {"game":GAME, "driver":guard["staged_driver_sha256"], "meter":digest(METER),
              "stock_operands":digest(PROOF/"padded-stock-operands/evidence.json"),"leaves":ideal["rows"]}
    return dict(domain_sha256=hashlib.sha256(json.dumps(domain,sort_keys=True).encode()).hexdigest(),schema="experimental-stock-padded-packet-work/v1",game_sha256=GAME,rows=rows,
                four_tester_totals=totals,guard_driver_sha256=guard["staged_driver_sha256"],
                exposed_ideal=ideal,controls=controls,
                inputs_sha256={str(p.relative_to(ROOT)):digest(p) for p in pins})


if __name__=="__main__":
    print(json.dumps(main(Path(sys.argv[1]).resolve()),sort_keys=True,indent=2))
