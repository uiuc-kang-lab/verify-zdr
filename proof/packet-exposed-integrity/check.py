"""Replay the one-encryption Poly1305 source, field and signed-resource checks."""
import argparse
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tarfile
import tempfile

import bounds
from bounds import digest, require
import finite_checks
import kernel

HERE = Path(__file__).resolve().parent
PREFIX = "proof/packet-exposed-integrity/"
BLIND = "proof/packet-blind-integrity/evidence.json"
WORK = "proof/packet-blind-work/evidence.json"
FRONTIER = "proof/packet-resource-frontier/evidence.json"
PARENTS = {BLIND:"dbdf19b99744b6a400390bc84c63a3bdb7a628583ea75a773f3f95a9757229a0",
           WORK:"afc6910112d7648e58a4ea80b6b72a0ee5ed48139715c6adfa7bf92b74cfaf53",
           FRONTIER:"04c9530ff174321e1d384d4efc646b0e0a18a2785399f73f97fe73b72a0def22"}
SEMANTIC = {
    "reverse_block_order": ("polynomial","width()+src::le(chunk(b,(n-i) as nat))","width()+src::le(chunk(b,(i-1) as nat))"),
    "truncate_lift_range": ("polynomial","ensures exists|j:int| 0<=j<8 && h as int-g as int==#[trigger] lift","ensures exists|j:int| 0<=j<7 && h as int-g as int==#[trigger] lift"),
    "ignore_observed_tag": ("polynomial","(u as int-h as int)%width() as int","(-h as int)%width() as int"),
    "drop_replay_plaintext": ("observer","vote(p,k,t,h.push(Reply::Plain(seen.unwrap().input.plaintext)),seen",
                               "vote(p,k,t,h.push(if ordinary {Reply::Bottom} else {Reply::Plain(seen.unwrap().input.plaintext)}),seen"),
    "omit_later_checks": ("observer","seq![Check{seen,candidate:c}]+path(p,k,t,h.push(Reply::Bottom),seen,(q-1) as nat,(steps-1) as nat)",
                           "seq![Check{seen,candidate:c}]"),
    "read_unpublished_authenticator": ("observer","path(p,k,t,h.push(Reply::Bottom),seen,(q-1) as nat,(steps-1) as nat)",
        "path(p,k,t,h.push(if valid(c,t) {Reply::Plain(c.text)} else {Reply::Bottom}),seen,(q-1) as nat,(steps-1) as nat)"),
}


def load(name, path):
    s = importlib.util.spec_from_file_location(name,path)
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


def tools(root, verus, blind):
    for name,h in blind["tools_sha256"].items():
        require(digest(verus.parent/name) == h, "changed verifier "+name)
    for p,h in blind["inputs_sha256"].items():
        require(digest(root/p) == h, "changed predecessor proof input "+p)
    sys.path.insert(0,str(root/"proof/packet-blind-integrity"))
    return load("exposed_blind_parent", root/"proof/packet-blind-integrity/check.py")


def verify_verus(root, where, parent, verus):
    parent.stage(root, where)
    modules = ("observer","polynomial")
    with (where/"lib.rs").open("a") as f:
        for name in modules:
            f.write("pub mod "+name+";\n")
            shutil.copyfile(HERE/(name+".rs"), where/(name+".rs"))
    count = parent.verifier(verus,where)
    for label,(module,old,new) in SEMANTIC.items():
        path = where/(module+".rs")
        original = path.read_text()
        require(original.count(old)==1, "nonunique mutation "+label)
        path.write_text(original.replace(old,new))
        try:
            parent.verifier(verus,where,label)
        finally:
            path.write_text(original)
    return count


def hol_kernel(root, args):
    stage = root/"proof/client-p384-point-double/algebra.py"
    require(digest(stage)=="b1582ea19c64ca84ffb785444925bd6b4cfb9bd8dbe9fa542ed9b5c1f2476f96","different kernel startup helper")
    helper = load("exposed_kernel",stage)
    body = (HERE/"roots.ml").read_text()
    require(not re.search(r"\b(new_axiom|mk_thm|admit|sorry)\b",body), "extra kernel assumption")
    for name,value in (("p",bounds.P),("m",bounds.M)):
        require(re.findall(r"poly1305_"+name+r":int = &(\d+)",body)==[str(value)], "different HOL field/tag modulus")
    numeric = (root/"proof/duplex-traffic-keys/traffic.rs").read_text()
    require(f"pub open spec fn high_bit() -> nat {{ {bounds.M}nat }}" in numeric
            and "pub open spec fn field() -> nat { (4 * high_bit() - 5) as nat }" in numeric
            and bounds.P==4*bounds.M-5,"different Verus field/tag modulus")
    n = kernel.run(args,helper,kernel.article_with_control(body))
    return {"p":bounds.P,"tag_modulus":bounds.M,"pinned_hol_files":n,"runner_sha256":digest(stage),
            "article_theorems":re.findall(r"^let (POLY1305_[A-Z_]+) =",body,re.M)}


def source_domain(root, cache, blind):
    crate = blind["source_domain"]["provider_crates"]["chacha20poly1305"]
    name = "chacha20poly1305-"+crate["version"]
    matches = list(cache.rglob(name+".crate"))
    require(matches and digest(matches[0]) == crate["cargo_archive_sha256"],"different provider archive")
    with tarfile.open(matches[0],"r:gz") as t:
        data = t.extractfile(name+"/"+crate["path"]).read()
    require(sha256(data).hexdigest()==crate["member_sha256"],"different packet provider")
    s = data.decode()
    require("const MAX_BLOCKS: usize = core::u32::MAX as usize;" in s and
            s.count("if buffer.len() / BLOCK_SIZE >= MAX_BLOCKS {\n            return Err(Error);")==2
            and "const BLOCK_SIZE: usize = 64;" in s, "changed provider refusal boundary")
    fp = root/"proof/noise-packets/application_frame.rs"
    lp = root/"proof/noise-packets/application_lane.rs"
    require(digest(fp)=="9ced4096b9045ed01a560f8c4e4a060557c1379138ea34c56c36591fd778c858"
            and digest(lp)=="46239d694980153725f50affa7519e1ea7d24317447e1420edbd9599cbc80bc1",
            "different source limits")
    frame,lane = fp.read_text(),lp.read_text()
    require("pub const REQUEST_BODY: usize = 16 * 1024 + 8;" in frame and "pub const RESPONSE_BODY: usize = 60 * 1024;" in frame
            and "9 <= n <= frame::REQUEST_BODY + 9" in lane and "10 <= n <= frame::RESPONSE_BODY + 10" in lane,
            "changed source record-size projection")
    return {"provider_archive_sha256":crate["cargo_archive_sha256"],"provider_member_sha256":crate["member_sha256"],
            "provider_max_body":bounds.PROVIDER_MAX,"application_frame_sha256":digest(fp),"application_lane_sha256":digest(lp),
            "checked_clamp":bounds.clamp_counts()}


def record(args):
    root = args.sources.resolve()
    for path,h in PARENTS.items():
        require(digest(root/path) == h,"different parent "+path)
    blind = json.loads((root/BLIND).read_text())
    parent = tools(root,args.verus,blind)
    domain = source_domain(root,args.cargo_cache,blind)
    with tempfile.TemporaryDirectory(prefix="exposed-check-") as tmp:
        w = Path(tmp); v = w/"verus"; v.mkdir()
        count = verify_verus(root,v,parent,args.verus)
        cv = w/"cv";cv.mkdir()
        binds,text = bounds.replay(root,cv)
        for old,new in (("plaintext_4: bitstring <- if_fun(secret_bit, plaintext_data_0_0, plaintext_data_1);","plaintext_4: bitstring <- plaintext_data_1;"),
                        ("c_N_init_recv(counter_rcvd_2: counter_t, ciphertext_data_rcvd_2: bitstring) :=",
                         "c_N_resp_recv(counter_rcvd_2: counter_t, ciphertext_data_rcvd_2: bitstring) :=")):
            try:
                bounds.bindings(text.replace(old,new))
            except ValueError:
                pass
            else:
                raise ValueError("accepted substituted CV source")
    require(digest(root/"proof/packet-resource-frontier/metered-example.json")=="515278d9a08f83bf7d90b729712e63c50b2f3cfe4ae93af32298d8a4ddf15a85","different metered vector")
    worked = bounds.report(root,json.loads((root/"proof/packet-resource-frontier/metered-example.json").read_text()))
    require(worked["totals"]["source_sized"]["weighted_ideal_units"]==156336,"different metered result")
    require(domain["checked_clamp"]["mask_hex"] in (root/"proof/packet-blind-integrity/primitive.rs").read_text(),
            "mask differs from actual MAC")
    return {"schema":"packet-exposed-integrity-v1","selected_game_sha256":bounds.GAME,
            "parents_sha256":PARENTS,"inputs_sha256":{PREFIX+p.name:digest(p) for p in sorted(HERE.iterdir())
                if p.is_file() and p.suffix in (".py",".ml",".rs",".md")},
            "source_domain":domain,"tools_sha256":blind["tools_sha256"],"verus_obligations":count,
            "hol":hol_kernel(root,args),"worked":worked,"cv_bindings":binds,"finite":finite_checks.populations(),
            "verus_controls":sorted(SEMANTIC),"hol_control":"seven_lifts","cv_controls":["crossed_receiver","different_sender"],
            "scope":{"challenge":"one uniformly keyed IETF ChaCha20 block function versus one random function of nonce and counter",
                "encryption_queries_per_local_key":1,"public_tag_bits":128,"middle_packet_terms":1,
                "joint_block_distinguisher_advantages":None,"deployment_time":None,"production_advantage":None,
                "source_caps_in_all_hybrids_required":True,"provider_encoding_and_supported_encryptions_required":True}}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sources",type=Path,default=HERE.parents[1]);p.add_argument("--verus",type=Path,required=True)
    p.add_argument("--cargo-cache",type=Path,required=True);p.add_argument("--hol",type=Path,required=True)
    p.add_argument("--hol-fifo",type=Path);p.add_argument("--hol-include",type=Path,action="append",default=[])
    p.add_argument("--hol-shared",type=Path);p.add_argument("--write",action="store_true")
    a=p.parse_args();data=json.dumps(record(a),indent=2,sort_keys=True)+"\n";out=HERE/"evidence.json"
    if a.write:out.write_text(data)
    else:require(out.read_text()==data,"different exposed-integrity receipt")
    print(digest(out))

if __name__=="__main__":
    main()
