"""Replay the stopped blind-integrity reduction and its signed packet call selection."""
import argparse
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile
import tomllib

import cases
import estimate as e

HERE = Path(__file__).resolve().parent
PREFIX = "proof/packet-blind-integrity/"
PARENTS = {
    "proof/packet-resource-frontier/evidence.json": e.FRONTIER_SHA,
    "proof/duplex-traffic-keys/evidence.json":"d51019c5cf156b84c844d59d55c8c53cb8c7ee8b6971962bdd1a30a35c09c068",
    "proof/model-decoder/transport-open-complete-evidence.json":"4905e5fa73b7849daf2bf0761d6ef7a412d69fa4be5d2fd17bc8fff03c21e6d8",
}
TRAFFIC = "proof/duplex-traffic-keys/traffic.rs"
LIB = "3d296561d972b20cf443ca4acc2280e4c19f558f8233cd204cec47a915a5df94"
RS = ("blind","wire","radix","reduction","primitive")
LIBRARY_FILES = {"chacha20poly1305":("0.10.1","src/cipher.rs"),
                 "poly1305":("0.8.0","src/backend/soft.rs")}
MUTATIONS = {
    "truncate_uniform_pad":("blind","(h(c) + pads[c.nonce as int]) % m",
                            "(h(c) + pads[c.nonce as int] % 2) % m"),
    "free_last_guess":("blind","terminal))<=q*size(m,n)","terminal))<=((q-1) as nat)*size(m,n)"),
    "discard_later_acceptance":("reduction","(tail.0,tail.1+","(false,tail.1+"),
    "erase_computational_cost":("reduction","den*m*b + (m*t+den*q)*keys","den*m*b + den*q*keys"),
    "read_multiplier_as_pad":("wire","src::le(src::block(key,0).subrange(16,32))","src::le(src::block(key,0).take(16))"),
    "drop_ad_mac_section":("primitive","c.ad+fill(c.ad.len())+c.text","c.text"),
    "reverse_nonce_high_words":("primitive","((nonce/u)%u) as u32,((nonce/u/u)%u) as u32",
                                "((nonce/u/u)%u) as u32,((nonce/u)%u) as u32"),
    "drop_high_radix_digit":("radix","digit(m,t/m,(i-1) as nat)","digit(m,t,(i-1) as nat)"),
}


def sha(data):
    return sha256(data).hexdigest()


def digest(path):
    return sha(path.read_bytes())


def stable(data):
    return json.dumps(data,sort_keys=True,indent=2)+"\n"


def source_inputs(root, library, cache, source):
    receipts = {}
    for name, pin in PARENTS.items():
        path = root/name
        e.require(digest(path)==pin,"changed pinned parent "+name)
        receipts[name] = json.loads(path.read_bytes())
    risk,_ = source.modules(root)
    original = risk.resources.underlying()
    game = risk.resources.generate()
    e.require(sha(game.encode())==e.GAME_SHA==original["game_sha256"],"changed generated packet process")
    e.require("crypto int_ctxt(enc) *;" in game and "int_ctxt_corrupt" not in game and "expand AEAD_nonce(" in game,
              "different integrity primitive or corrupt oracle")
    e.require(digest(library)==LIB==original["library_sha256"],"changed CryptoVerif library")
    document = library.read_text()
    macro = document.split("def AEAD_nonce_all_args(",1)[1].split("def AEAD_nonce(",1)[0]
    integrity = macro.split("equiv(int_ctxt(enc))",1)[1].split("equiv(int_ctxt_corrupt(enc))",1)[0]
    compact = " ".join(integrity.split())
    for text in ("k <-R key;", "foreach i <= N do Oenc", "foreach i3 <= N3 do Odec",
                 "return(dec(y,c_d,k,c_n))", "find j <= N suchthat defined(x[j],d[j],n[j],r[j])",
                 "r[j] = y && d[j] = c_d && n[j] = c_n", "return(injbot(x[j])) else return(bottom)",
                 "Pencctxt(time, N, N3, maxlength(x), maxlength(y), maxlength(d), maxlength(c_d))"):
        e.require(text in compact,"changed CryptoVerif zero-encryption comparison")
    numerical = receipts["proof/duplex-traffic-keys/evidence.json"]
    e.require(digest(root/TRAFFIC)==numerical["inputs_sha256"][TRAFFIC],"changed transport tag definition")
    lock = tomllib.loads((root/"tee/Cargo.lock").read_text())["package"]
    selected = {}
    for name,(version,filename) in LIBRARY_FILES.items():
        package, = [p for p in lock if p["name"]==name and p["version"]==version]
        candidates = list(cache.rglob(f"{name}-{version}.crate"))
        e.require(candidates,"missing locked Cargo archive "+name)
        archive = candidates[0]
        e.require(digest(archive)==package["checksum"],"Cargo archive changed")
        with tarfile.open(archive,"r:gz") as tar:
            raw = tar.extractfile(f"{name}-{version}/{filename}").read()
        selected[name] = {"version":version,"cargo_archive_sha256":package["checksum"],"path":filename,"member_sha256":sha(raw)}
        text = raw.decode()
        checks = (["cipher.apply_keystream(&mut *mac_key);","cipher.seek(BLOCK_SIZE as u64);",
                   "self.mac.update_padded(associated_data);","self.mac.update_padded(buffer);",
                   "self.authenticate_lengths(associated_data, buffer)?;","if self.mac.verify(tag).is_ok()"]
                  if name=="chacha20poly1305" else ["key[16..20]","key[28..32]","(h + pad) % (2^128)"])
        e.require(all(s in text for s in checks),"different provider tag construction")
    for name, phrase in [("tee/Cargo.toml",'features = ["default-resolver", "use-chacha20poly1305"'),
                         ("tee/vendor/snow/src/resolvers/default.rs","copy_slices!(nonce.to_le_bytes(), &mut nonce_bytes[4..]);")]:
        e.require(phrase in (root/name).read_text(),"different source provider or nonce format")
    manifest = {n:digest(root/n) for n in (TRAFFIC,"tee/Cargo.toml","tee/Cargo.lock","tee/vendor/snow/src/resolvers/default.rs")}
    return {"primitive_library_sha256":LIB,"integrity_equivalence_body_sha256":sha(integrity.encode()),
            "provider_crates":selected,"input_files":manifest,"tools_sha256":receipts["proof/packet-resource-frontier/evidence.json"]["tools_sha256"]}


def stage(root, where):
    raw = (root/TRAFFIC).read_text()
    snippet = raw[raw.index("pub open spec fn le("):raw.index("pub proof fn first_packet(")]
    (where/"lib.rs").write_text('pub mod wire_source { use vstd::prelude::*; verus! {\n'+snippet+
        '} include!("zero.rs"); }\n'+"".join(f"pub mod {n};\n" for n in RS))
    for name in (*RS,"zero"):
        shutil.copyfile(HERE/(name+".rs"),where/(name+".rs"))
    return sha(snippet.encode())


def verifier(verus, cwd, module=None):
    cmd = [str(verus),"--no-cheating","--crate-type","lib","--num-threads","1","--triggers-mode","silent","--rlimit","25"]
    result = subprocess.run(cmd+["lib.rs"],cwd=cwd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if module:
        e.require(result.returncode!=0 and "verification results::" in result.stdout and
                  "resource limit" not in result.stdout and "timed out" not in result.stdout and
                  re.search(r"[1-9]\d* errors?",result.stdout) and
                  ("assertion failed" in result.stdout or "precondition not satisfied" in result.stdout or
                   "postcondition not satisfied" in result.stdout), "control didn't reach rejected proof "+str(module)+"\n"+result.stdout)
        return
    match = re.search(r"verification results:: (\d+) verified, 0 errors",result.stdout)
    e.require(result.returncode==0 and match,"strict theorem failure\n"+result.stdout)
    return int(match.group(1))


def example(root, source):
    w = source.read(root/"proof/packet-resource-frontier/metered-example.json")
    plan = e.plan(root,w,source); rows = plan["rows"]
    public = Fraction(354,2**251)+Fraction(6,2**256)
    rates = [(r["leaf"],r["coefficient"],r["decrypt_queries"],r["associated_data"]["upper"]) for r in rows]
    e.require(rates==[(0,4,4,32),(23,2,1,32),(24,2,1,0),(25,2,1,32),(26,2,1,0)],"different metered calls")
    weight = sum(r["coefficient"] for r in plan["encryption_exposed_integrity"])
    e.require(weight==18 and Fraction(plan["conditional_subtotal"])==public+Fraction(24,2**128),"wrong weighted residual")
    absent = e.transfer(root,w,source,e.blank(plan))
    e.require(all(i in absent["application"]["unresolved_active_leaves"] for i in e.LEAVES),"implicit zero ChaCha assumption")
    conditional = e.blank(plan)
    for item in conditional["bounds"]:
        item["advantage_upper_including_simulation"]="1/"+str(2**100)
    illustrated = e.transfer(root,w,source,conditional)["application"]
    e.require(Fraction(illustrated["known_upper_subtotal"])==Fraction(plan["conditional_subtotal"])+Fraction(12,2**100),
              "wrong transfer to the original signed risk expression")
    # An independently supplied 64-byte wire ceiling bounds the tester's
    # work; it is deliberately not part of the actual metered workload.
    trial = deepcopy(w)
    trial["lengths"] = {r["received_wire"]["argument"]:64 for r in rows}
    work = e.plan(root,trial,source)
    e.require([r["max_mac_blocks"] for r in work["rows"]]==[24,6,4,6,4],"wrong padded MAC work")
    small = deepcopy(trial)
    small["lengths"] = {k:15 for k in trial["lengths"]}
    small_plan = e.plan(root,small,source)
    e.require(all(r["block_zero_queries_at_most"]==0 and r["ideal_upper"]=="0" for r in small_plan["rows"]),
              "short ciphertexts queried the primitive")
    for control in ("swap_calls","boolean_leaf","unrelated_workload","unknown_primitive","free_runtime_advantage"):
        bad = deepcopy(conditional)
        if control=="swap_calls": bad["bounds"][1:3] = bad["bounds"][1:3][::-1]
        if control=="boolean_leaf": bad["bounds"][0]["leaf"]=False
        if control=="unrelated_workload":bad["bounds"][0]["domain_sha256"]=work["rows"][0]["domain_sha256"]
        if control=="unknown_primitive":bad["primitive"]="generic hash random oracle"
        if control=="free_runtime_advantage":bad["bounds"][0]["advantage_upper_including_simulation"]=True
        try:e.transfer(root,w,source,bad)
        except ValueError:pass
        else:raise ValueError("accepted control "+control)
    return {"leaf_coefficient_queries_ad_bytes":rates,"encryption_exposed_coefficient":weight,
            "block_zero_coefficient":sum(r["coefficient"] for r in rows),
            "tag_units":24,"tag_denominator":e.MODULUS,
            "weighted_ideal_upper":plan["weighted_ideal_tag_upper"],"conditional_subtotal":plan["conditional_subtotal"],
            "remaining_strict_sum_for_example_target":str(Fraction(1,2**20)-Fraction(plan["conditional_subtotal"])),
            "illustrative_max64_mac_blocks":[r["max_mac_blocks"] for r in work["rows"]],
            "illustrative_block_advantage":"1/"+str(2**100),
            "illustrative_total_with_block_bounds":illustrated["known_upper_subtotal"],
            "remaining_original_coefficient":illustrated["unresolved_coefficient_sum"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources",type=Path,default=HERE.parents[1])
    parser.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    parser.add_argument("--library",type=Path)
    parser.add_argument("--crate-cache",type=Path,default=Path(os.getenv("CARGO_HOME",Path.home()/".cargo"))/"registry/cache")
    parser.add_argument("--check",action="store_true")
    args = parser.parse_args()
    root = args.sources.resolve(); v = args.verus.resolve() if args.verus else None
    e.require(v is not None,"pass --verus or set ZDR_VERUS")
    library = args.library or root/".tools/formal/cryptoverif2.13/examples/noiseNK/mylib.cvl"
    source = e.frontier(root)
    domain = source_inputs(root,library,args.crate_cache,source)
    tools = {n:digest(v.parent/n) for n in ("verus","rust_verify","z3","vstd.vir")}
    e.require(tools==domain.pop("tools_sha256"), "different verifier from the packet resource frontier")
    with tempfile.TemporaryDirectory(prefix="packet-blind-") as d:
        work = Path(d); snippet = stage(root,work); count = verifier(v,work)
        for label,(module,before,after) in MUTATIONS.items():
            p = work/(module+".rs"); old = p.read_text()
            e.require(old.count(before)==1,"ambiguous control "+label)
            p.write_text(old.replace(before,after))
            verifier(v,work,module)
            p.write_text(old)
    result = {"schema":"packet-blind-integrity-v1","source_revision":"dae3a14d4127450168540d3ba01689b4b132a961",
        "selected_game_sha256":e.GAME_SHA,"parents_sha256":PARENTS,"tools_sha256":tools,"primitive":e.GAME,
        "strict_verus_obligations":count,"semantic_controls":sorted(MUTATIONS),
        "input_controls":["swap_calls","boolean_leaf","unrelated_workload","unknown_primitive","free_runtime_advantage"],
        "source_domain":domain,"staged_numeric_excerpt_sha256":snippet,"worked":example(root,source),
        "finite":cases.cases(),"rfc8439":cases.rfc(),
        "scope":{"encrypt_queries":0,"tag_bits":128,"nonce_bits":96,"uniform_key_bits":256,"key_corruption":False,
                 "block_counter":0,"block_bytes_used":32,"adaptive_repeated_nonce_and_early_stop":True,
                 "exact_transport_join":"first nonce zero, empty AD, original numeric open","source_method_cross_prover":True,
                 "block_zero_prf_advantage":None,"deployment_laws_and_time_costs":None},
        "inputs_sha256":{PREFIX+n:digest(HERE/n) for n in sorted(["README.md","estimate.py","check.py","cases.py","tester.py"]+
                                                       [n+".rs" for n in (*RS,"zero")])}}
    text = stable(result)
    if args.check:e.require(text==(HERE/"evidence.json").read_text(),"receipt differs from replay")
    print(text,end="")


if __name__=="__main__":
    main()
