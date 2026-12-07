"""Replay the two-input transcript collision reduction and the signed packet proof."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile
import price_hash as a
import vectors

HERE=Path(__file__).resolve().parent
PREFIX="proof/packet-hash-collision/"
NATIVE="experiments/static-sha256/client-initial-sha-evidence.json"
MODEL="experiments/static-sha256/sha256_spec.ml"
DUMMY="proof/noise-packets/length-dummy-evidence.json"
PARENTS={a.PARENT:a.PIN,NATIVE:"8896557c9eb4952896375599a044cf953875cba61997b663b93834e2e02a7850",
         DUMMY:"170b38cb626aa53671bc028cfe872e290af9ece16ffe76f19d1f2a6967626150"}
FINGERPRINT="a00714cf9582e97b11fe876fbab538952aa4f83540e4f9f5c440276fbef9ed12"
MUTATIONS={
    "drop_length_strengthening":("reduction.rs","finite::bytes(8*n,8)","finite::bytes(0,8)"),
    "miss_spill_block":("reduction.rs","(n+72)/64","(n+71)/64"),
    "allow_equal_compression_inputs":("reduction.rs","{u!=v && c(u)==c(v)}","{c(u)==c(v)}"),
    "assign_draw_on_cached_query":("ideal.rs","slot(log,j)\n} else {fresh","fresh(log,i as nat)\n} else {fresh"),
    "omit_validator_from_budget":("ideal.rs","(prior+path(c,iv,x)+path(c,iv,y)).len()==prior.len()+md::count(md::message(x).len())+md::count(md::message(y).len())","(prior+path(c,iv,x)+path(c,iv,y)).len()==prior.len()+md::count(md::message(x).len())"),
    "lose_signed_hash_weight":("signed.rs",")))+2*(", ")))+1*("),
}

CHECKS={"drop_length_strengthening":"padding","miss_spill_block":"padding","allow_equal_compression_inputs":"merge_sound",
        "assign_draw_on_cached_query":"unique","omit_validator_from_budget":"work","lose_signed_hash_weight":"positions"}

def verify(root,v,w,records):
    where=root/"proof/packet-hkdf-prf";sys.path.insert(0,str(where))
    h=a.module("hash_stage",where/"check.py")
    out=h.stage(root,w,h.a.verify_inputs(root))
    tools={k:a.sha(v.parent/k) for k in ("verus","rust_verify","vstd.vir","z3")}
    a.need(tools==records[a.PARENT]["strict"]["tools_sha256"],"different verifier")
    flags=[v,"--no-cheating","--num-threads","1","--rlimit","25","--triggers-mode","silent","--crate-type","lib"]
    count=h.verify(flags+["--crate-name","hkdf_base","--compile","--export","base.vir","base.rs"],w)
    cmd=flags+["--extern","hkdf_base="+str(w/"libhkdf_base.rlib"),"--import","hkdf_base="+str(w/"base.vir"),"article.rs"]
    (w/"article.rs").write_text("pub use hkdf_base::{noise,finite,signed_expression};pub mod reduction;pub mod ideal;pub mod signed;\n")
    for name in ("reduction","ideal","signed"):shutil.copyfile(HERE/(name+".rs"),w/(name+".rs"))
    article=h.verify(cmd,w);print("verified",count,article,flush=True)
    for name,(target,old,new) in MUTATIONS.items():
        p=w/target;s=p.read_text();a.need(s.count(old)==1,"missing mutation "+name);p.write_text(s.replace(old,new))
        try:h.verify([v for v in cmd[:-1] if v!="--no-cheating"]+["--verify-only-module",p.stem,"--verify-function","*"+CHECKS[name],cmd[-1]],w,name)
        finally:p.write_text(s)
        print("rejected",name,flush=True)
    return dict(out,tools_sha256=tools,source_obligations=count,article_obligations=article,rejected=list(MUTATIONS))

def sites(text):
    g=None;out={};odh=[]
    for line in text.splitlines():
        game=re.fullmatch(r"Game (\d+) is",line)
        if game:g=int(game[1])
        if not line.startswith("Applying "):continue
        for alias in re.findall(r"P_hash\((time_\d+)\)",line):
            a.need(g not in out,"duplicate game collision step")
            out[g]=(alias,line.split(" [probability ")[0][9:])
        if "pPRF_ODH" in line:odh.append((g,line))
    result={}
    for i,(g,n) in a.ROWS.items():
        action="expand" if g in (11,92,116) else "simplify (non-expanded game)" if g in (10,27,31,54,91,115) else "simplify"
        a.need(out.pop(g,None)==(f"time_{n}",action),"different CV collision step")
        result[str(i)]={"game":g,"time":f"time_{n}","step":action}
    a.need(not out and odh==[(9,"Applying equivalence prf_odh(HKDF8) with variables: E_i_priv_2 -> a, S_r_priv_2 -> b. [probability #c_config_initiator * n_C * pPRF_ODH(time_1, n_S + 2, 1 + n_S)]")],"different PRF-ODH step")
    return result

def cv(root,w,records):
    old=a.module("hash_cv_replay",root/"proof/packet-exposed-integrity/bounds.py");_,t=old.replay(root,w);result=sites(t)
    vectors.reject(lambda:sites(t.replace("Applying expand [probability P_hash(time_22)","Applying expand [probability P_hash(time_23)")),"different CV collision")
    vectors.reject(lambda:sites(t.replace("pPRF_ODH(time_1, n_S + 2, 1 + n_S)","pPRF_ODH(time_1, n_S + 1, 1 + n_S)")),"different PRF-ODH")
    g=(w/"packet.cv").read_text()
    lib=root/".tools/formal/cryptoverif2.13/examples/noiseNK/mylib.cvl";s=lib.read_text()
    for fragment in ["expand mmPRF_ODH(","expand CollisionResistant_hash_2(","new key_hash: hashkey_t;","out(c_public_hash,key_hash);",
                     "hash_oracle(key_hash)","hash(key_hash, prev_hash, G_to_bitstring(value)).","hash(key_hash, prev_hash, value)."]:
        a.need(g.count(fragment)==1,"different public game "+fragment)
    for src in ["collision k <-R key; forall x1:input1, x2:input2, y1:input1, y2:input2;",
                "return(f(k, x1, x2) = f(k, y1, y2)) <=(Phash(time))=> return((x1 = y1) && (x2 = y2)).",
                "in(ch1, ());\n    out(ch2, k).","in time t with n queries to the PRF (prf(g^ab, m))"]:
        a.need(src in s,"different primitive declaration")
    h=[l.strip() for l in g.splitlines() if re.match(r"\s*let H_[ir][1-5]: hashoutput_t = mix_hash_",l)]
    a.need(len(h)==10 and len(set(h))==10,"different role transcript hashes")
    packet=records[DUMMY]["packet"]
    return {"games":len(re.findall(r"^Game \d+ is\n",t,re.M)),"selected":result,
            "role_definitions":h,"rejected":["wrong_collision_time","different_odh_oracle_quota"],
            "library_sha256":a.sha(lib),"tool_sha256":packet["tool_sha256"],
            "signed_aliases_sha256":{name:sha256(packet["time_aliases"][name].encode()).hexdigest()
                 for name in ["time_"+str(n) for _,n in a.ROWS.values()]+["time_1"]}}

def source(root,records):
    s=(root/"tee/boundary/src/noise_nk.rs").read_text()
    for x in ("let h=p.hash(&name,prologue); let h=p.hash(h.bytes(),remote);",
              "let state=initialize", "let h=p.hash(state.h.bytes(),&public);","let h=p.hash(h.bytes(),&tag);",
              "let mut tag=[0u8;16];","if packet.len()!=48 {return None;}",
              "let h=p.hash(state.h.bytes(),&peer);","let h=p.hash(h.bytes(),&packet[32..]);",
              "binding:&[u8;32]"):
        if x=="let state=initialize":a.need("state=initialize(&mut p,binding," in s,"different role binding")
        else:a.need(x in s,"different transcript source "+x)
    pinned=records[a.PARENT]["parents_sha256"]
    handoff="proof/noise-packets/source_transport_handoff_evidence.json"
    a.need(a.sha(root/handoff)==pinned[handoff],"different source handoff")
    ref=json.loads((root/handoff).read_bytes())["input_sha256"]
    adapter="tee/src/noise.rs";resolver="tee/vendor/snow/src/resolvers/default.rs"
    for name in (adapter,resolver):a.need(a.sha(root/name)==ref[name],"different SHA-256 adapter")
    sa=(root/adapter).read_text();sr=(root/resolver).read_text()
    a.need("self.hash.reset();\n        self.hash.input(left);\n        self.hash.input(right);" in sa
           and "resolve_hash(&HashChoice::SHA256)" in sa and "self.hash.result(&mut result[..]);" in sa
           and "self.hasher.update(data);" in sr and "let mut hash = self.hasher.finalize_reset();" in sr,
           "different primitive implementation")
    c=records[NATIVE]
    return {"adapter_sha256":{f:ref[f] for f in (adapter,resolver)},"source_role": {"field_bytes":[32,32,32,16,32,16],"hash_calls":6,"submitted_bytes":352,"compression_calls":10},
            "original_client_sha256":c["artifact_sha256"],"original_client_initial_words":c["statement_sha256"]["CANDIDATE_CLIENT_INITIAL_SHA_WORDS"],
            "transcript_statement_sha256":c["statement_sha256"]["CANDIDATE_CLIENT_INITIAL_TRANSCRIPT"],
            "original_client_fixture_calls":c["executable_tests"]["original_client_initiator_entries"],"compression_spec_sha256":FINGERPRINT}

def main():
    if not __debug__:raise ValueError("keep assertions enabled")
    c=argparse.ArgumentParser(description=__doc__);c.add_argument("--sources",type=Path,default=HERE.parents[1])
    c.add_argument("--verus",type=Path,required=True);c.add_argument("--write",action="store_true");args=c.parse_args();root=args.sources.resolve()
    records={}
    for f,digest in PARENTS.items():
        a.need(a.sha(root/f)==digest,"different parent "+f);records[f]=json.loads((root/f).read_bytes())
    a.predecessor(root);a.need(a.sha(root/MODEL)==FINGERPRINT,"different SHA-256 specification")
    with tempfile.TemporaryDirectory(prefix="packet-hash-") as d:
        w=Path(d);strict=verify(root,args.verus.resolve(),w,records);games=cv(root,w,records)
    result={"schema":"packet-hash-collision-v1","selected_game_sha256":a.GAME,"parents_sha256":PARENTS,
            "strict":strict,"cv":games,"source":source(root,records),"runtime":vectors.source(root),"pricing":vectors.pricing(root),
            "scope":{"public_key_representation_external":True,"valid_FIPS_domain_external":True,"complete_adversary_query_budget_external":True,
                     "real_fixed_compression_upper":None,"real_to_ideal_collision_transfer":None,"mmPRF_ODH_upper":None,"production_estimate":None},
            "inputs_sha256":{**{PREFIX+n:a.sha(HERE/n) for n in ("README.md","check.py","reduction.rs","ideal.rs","signed.rs","vectors.py","price_hash.py","tester.py")},MODEL:FINGERPRINT}}
    data=json.dumps(result,indent=2,sort_keys=True)+"\n";dst=HERE/"evidence.json"
    if args.write:dst.write_text(data)
    else:a.need(dst.read_text()==data,"changed receipt")
    print(sha256(data.encode()).hexdigest())
if __name__=="__main__":main()
