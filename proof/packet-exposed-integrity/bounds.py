"""Select the four one-encryption local integrity games and compute their ideal terms."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

GAME = "9027c2584ff9a1e7f012b659d84ab288f9209d18fc4bfc82f19a4eaf64931215"
MASK = 0x0ffffffc0ffffffc0ffffffc0fffffff
P = 2**130 - 5
M = 2**128
R = 2**106
PROVIDER_MAX = 64 * (2**32 - 1) - 1

# Sender, receiver and each SSA binder are checked in the replayed intermediate games.
SLOTS = {
    19: (78, "plaintext_4", "ciphertext_data_rcvd_3", "c_N_resp_recv", 16401, 16417, 0),
    21: (85, "plaintext_7", "ciphertext_data_rcvd_2", "c_N_init_recv", 61450, 61466, 0),
    22: (90, "payload2_1", "payload2_enc_rcvd_1", "c_resp2init_recv", 0, 16, 32),
    30: (114, "payload1_1", "payload1_enc_rcvd_1", "c_init2resp_recv", 0, 16, 32),
}
SENDS = {
    19: ["c_N_init_send_config(plaintext_data_0_0: bitstring, use_original_2: bool, counter_2: counter_t) :=",
         "plaintext_data_1: bitstring <- if_fun(use_original_2, plaintext_data_0_0, dummy_request(Zero(plaintext_data_0_0)));",
         "plaintext_4: bitstring <- if_fun(secret_bit, plaintext_data_0_0, plaintext_data_1);"],
    21: ["c_N_resp_send_config(plaintext_0_2: bitstring, use_original_3: bool, counter_3: counter_t) :=",
         "plaintext_6: bitstring <- if_fun(use_original_3, plaintext_0_2, dummy_response(Zero(plaintext_0_2)));",
         "plaintext_7: bitstring <- if_fun(secret_bit, plaintext_0_2, plaintext_6);"],
    22: ["payload2_1: bitstring <- empty_bitstring;"],
    30: ["payload1_1: bitstring <- empty_bitstring;"],
}


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def clamp_counts():
    rows = []
    for mask in MASK.to_bytes(16, "little"):
        fibres = Counter(x & mask for x in range(256))
        cardinalities = set(fibres.values())
        require(len(cardinalities) == 1, "biased clamp byte populations")
        rows.append((len(fibres), cardinalities.pop()))
    from math import prod
    support, fibre = (prod(p[i] for p in rows) for i in (0, 1))
    require((support, fibre) == (R, 2**22) and support*fibre == M, "incorrect clamped law")
    return {"mask_hex": f"{MASK:032x}", "support": support, "preimages_each": fibre,
            "per_byte_support_and_preimages": rows}


def bindings(text):
    marks = list(re.finditer(r"^Game (\d+) is\n", text, re.M))
    require(len(marks) == 140 and len({m[1] for m in marks}) == 140, "different CV proof game tree")
    games = {int(m[1]): text[m.end():marks[k+1].start() if k+1 < len(marks) else len(text)] for k,m in enumerate(marks)}
    expected_counts = {19:(3,1), 21:(1,3), 22:(2,1), 30:(1,1)}
    out = {}
    for leaf, (game, plain, recv, port, *_) in SLOTS.items():
        send_lines = SENDS[leaf]
        seen = Counter()
        for line in games[game].splitlines():
            line = line.strip()
            for expected in send_lines:
                name, = re.findall(r"(\w+): bitstring", expected)
                if re.search(r"\b"+name+r"\s*(?::\s*bitstring\b|<-|:=)", line):
                    require(line == expected, "different sender input or conditional plaintext")
                    seen[line] += 1
        typ = "counter_rcvd_\\d+: counter_t" if leaf in (19,21) else "E_[ri]_pub_rcvd_\\d+: G_t"
        pattern = port+r"\("+typ+", "+recv+r": bitstring\) :="
        received = [s.strip() for s in games[game].splitlines() if re.search(r"\b"+recv+r"\s*(?::\s*bitstring\b|<-|:=)",s)]
        sends, recvs = expected_counts[leaf]
        require(all(seen[s] == sends for s in send_lines) and len(received) == recvs
                and all(re.fullmatch(pattern,s) for s in received), "incomplete sender/receiver binder coverage")
        out[str(leaf)] = {"game":game,"sender_definitions":dict(seen), "receiver_definitions":received}
    return out


def replay(root, where):
    sys.path.insert(0, str(root/"proof/noise-packets"))
    import query_resources as resources
    orig = resources.underlying()
    game = where/"packet.cv"
    proof = where/"proof.txt"
    game.write_text(resources.generate())
    require(digest(game) == GAME == orig["game_sha256"], "different signed process")
    cv = root/".tools/formal/cryptoverif2.13"
    tool, lib = cv/"cryptoverif", cv/"examples/noiseNK/mylib.cvl"
    require(digest(tool) == orig["tool_sha256"] and digest(lib) == orig["library_sha256"], "different CV library/tool")
    subprocess.run([tool, "-lib",lib.with_suffix(""), "-o",where,"-oproof",proof,game], cwd=where,
                   stdout=subprocess.DEVNULL,stderr=subprocess.STDOUT,check=True)
    text = proof.read_text()
    require(orig["bit_secrecy"] in text and all("RESULT "+n+" = "+rhs in text for n,rhs in orig["time_aliases"].items()),
            "different signed result or runtime")
    return bindings(text), text


def envelope(plain, wire, ad, q):
    require(all(type(x) is int and x >= 0 for x in (plain,wire,ad,q)) and plain <= PROVIDER_MAX
            and wire <= PROVIDER_MAX+16 and ad < 2**64, "outside supported byte encoding")
    degree = (ad+15)//16 + (max(plain,max(0,wire-16))+15)//16 + 1
    # A whole output block is queried for each distinct required input in the reduction.
    # Repeated calls to an input of the RF use the same block.
    block_queries = 1 + (plain+63)//64 + q
    return {"plaintext_max":plain, "candidate_wire_max":wire, "ad_bytes":ad,
            "degree":degree, "block_query_upper":block_queries, "ideal_units":8*degree*q}


def report(root, workload):
    from estimate import frontier
    source = frontier(root)
    sheet = source.template(workload, root)
    require(sheet["game_sha256"] == GAME, "changed resource game")
    rows = []
    for row in sheet["leaves"]:
        if row["primitive"] != "P_encctxt" or not row["arguments"][1]["value"]:
            continue
        i = row["leaf"]
        game,plain,recv,port,pc,wc,ad = SLOTS[i]
        time,enc,dec,p,w,e,a = row["arguments"]
        require(enc["value"] == 1 and type(dec["value"]) is int and e["upper"] == a["upper"] == ad
                and (p["argument"],w["argument"]) == (f"maxlength(game {game}: {plain})",f"maxlength(game {game}: {recv})"),
                "requires one encryption and matching source coordinates")
        q = dec["value"]
        rows.append({"leaf":i,"weight":row["coefficient"],"enc":1,"dec":q,"time":time["argument"],"port":port,
                     "source_sized":envelope(pc,wc,ad,q),
                     "provider_sized":envelope(0 if ad else PROVIDER_MAX,PROVIDER_MAX+16,ad,q)})
    require([r["leaf"] for r in rows] == list(SLOTS), "different exposed leaves")
    totals = {}
    for mode in ("source_sized","provider_sized"):
        units = sum(r["weight"]*r[mode]["ideal_units"] for r in rows)
        totals[mode] = {"weighted_ideal_units":units,"ideal_upper":str(Fraction(units,R)),
                        "denominator":R,"computational_weights":[r["weight"] for r in rows]}
    return {"scope_sha256":sheet["scope_sha256"],"rows":rows,"totals":totals}
