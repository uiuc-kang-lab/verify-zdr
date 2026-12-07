"""Replay the local PRF-ODH game decomposition and the selected original CryptoVerif application."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile
import cases
import price_odh as a

HERE=Path(__file__).resolve().parent
PREFIX="proof/packet-odh-extract/"
H="proof/packet-hkdf-prf/evidence.json"
PARENTS={a.PARENT:a.PIN,H:"63c1309a029d875c45717836b088b8db1bd903943c5ecda5a6745551ed4858d7"}
MUTATIONS={
    "reverse_extract_key_and_message":("experiment","order","Game::ExtractReal=>kdf::extract(h,|_:nat,s:Bytes|h(s,z))","Game::ExtractReal=>kdf::extract(h,|_:nat,s:Bytes|h(z,s))"),
    "reuse_wrong_exponent_for_second_lane":("experiment","side_answer","Lane::B=>(self.dh)(k.b,y)","Lane::B=>(self.dh)(k.a,y)"),
    "allow_target_through_side_filter":("experiment","filtering","Mode::Primitive=>Route::Filtered","Mode::Primitive=>Route::Related(l,y,s)"),
    "overwrite_repeated_salt":("experiment","cached","Some(v)=>(Reply::Answer(v),z.cache)","Some(v)=>(Reply::Answer(o(z.cache.len(),s@)),z.cache)"),
    "lose_original_public_query_tag":("forwarding","one","view:z.raw.view.push((q,w.view.last().1))","view:z.raw.view.push((forward(g,q),w.view.last().1))"),
    "omit_last_signed_weight_factor":("probability","selected","+(2*q[4]*q[7])*p.reduced()","+(2*q[4])*p.reduced()"),
}
def strict(root,w,v,records):
    src=root/"proof/packet-hkdf-prf";sys.path.insert(0,str(src));base=a.module("odh_strict_pre",src/"check.py")
    s=base.stage(root,w,base.a.verify_inputs(root))
    tools={name:a.sha(v.parent/name) for name in ("verus","rust_verify","vstd.vir","z3")}
    a.need(tools==records[H]["strict"]["tools_sha256"],"different verifier")
    flags=[v,"--no-cheating","--num-threads","1","--rlimit","25","--triggers-mode","silent","--crate-type","lib"]
    first=base.verify(flags+["--crate-name","hkdf_base","--compile","--export","base.vir","base.rs"],w)
    imp=["--extern","hkdf_base="+str(w/"libhkdf_base.rlib"),"--import","hkdf_base="+str(w/"base.vir")]
    second=base.verify(flags+["--crate-name","odh_hkdf","--compile","--export","hkdf.vir"]+imp+["article.rs"],w)
    imp+=["-L","dependency="+str(w),"--extern","odh_hkdf="+str(w/"libodh_hkdf.rlib"),"--import","odh_hkdf="+str(w/"hkdf.vir")]
    (w/"odh.rs").write_text("pub use odh_hkdf::{accounting,reduction};pub use hkdf_base::{finite,signed_expression,noise};pub mod experiment;pub mod probability;pub mod forwarding;\n")
    for name in ("experiment","probability","forwarding"):shutil.copyfile(HERE/(name+".rs"),w/(name+".rs"))
    count=base.verify(flags+imp+["odh.rs"],w);print("strict",first,second,count,flush=True)
    for name,(mod,method,old,new) in MUTATIONS.items():
        f=w/(mod+".rs");s0=f.read_text();a.need(s0.count(old)==1,"missing control "+name);f.write_text(s0.replace(old,new))
        try:base.verify([x for x in flags if x!="--no-cheating"]+imp+["--verify-only-module",mod,"--verify-function","*"+method,"odh.rs"],w,name)
        finally:f.write_text(s0)
        print("rejected",name,flush=True)
    return dict(s,tools_sha256=tools,parent_obligations=[first,second],article_obligations=count,rejected=list(MUTATIONS))
def cv(root,w,records):
    b=a.module("odh_actual_cv",root/"proof/packet-exposed-integrity/bounds.py");_,t=b.replay(root,w)
    g=(w/"packet.cv").read_text()
    p=root/".tools/formal/cryptoverif2.13/examples/noiseNK/mylib.cvl";s=p.read_text()
    macro=s[s.index("def mmPRF_ODH("):s.index("(* msPRF-ODH",s.index("def mmPRF_ODH("))]
    def validate(src,log):
        for fragment in ["expand mmPRF_ODH(","HKDF0(y, G8_to_G(x)) = HKDF8(x,y).","HKDF8(x,k) = HKDF1(k,x) [manual]."]:
            a.need(src.count(fragment)==1,"changed PRF-ODH function or type")
        game=None;events=[]
        for ln in log.splitlines():
            m=re.fullmatch(r"Game (\d+) is",ln)
            if m:game=int(m[1])
            if ln.startswith("Applying ") and "pPRF_ODH" in ln:events.append((game,ln))
        a.need(events==[(9,"Applying equivalence prf_odh(HKDF8) with variables: E_i_priv_2 -> a, S_r_priv_2 -> b. [probability #c_config_initiator * n_C * pPRF_ODH(time_1, n_S + 2, 1 + n_S)]")],"different selected reduction")
    validate(g,t)
    for side,exp,pair,key in [("a","a","b","ia"),("b","b","a","ib")]:
        a.need(f"return(prf(exp(m{side}1, {exp}), x{side}1))" in macro,"different full related oracle")
    for fragment in ["exp'(ma1,a) = exp'(g, mult(a,b[j']))","exp'(mb1,b) = exp'(g, mult(a[j'],b))",
                     "get[unique] prf_dh_val(=ia, =j', =xa1, c) in return(c)","get[unique] prf_dh_val(=j', =ib, =xb1, c) in return(c)",
                     "return(prf(exp'(ma1, a), xa1))","return(prf(exp'(mb1, b), xb1))","na1 + nb1 + na2 + nb2 + na3 + nb3,",
                     "na1 + nb1 + na3 + nb3)","optim-if na3+nb3 = 0 then 0 else na * nb * PCollKey1"]:
        a.need(fragment in macro,"changed table consistency, matching or quota")
    cases.reject(lambda:validate(g,t.replace("n_S + 2, 1 + n_S)","n_S + 2, n_S)")),"different selected")
    cases.reject(lambda:validate(g.replace("HKDF0(y, G8_to_G(x)) = HKDF8(x,y).","HKDF0(y, G8_to_G(x)) = HKDF8(y,x)."),t),"changed PRF-ODH")
    prev=records[a.PARENT];need=prev["cv"];assert a.sha(p)==need["library_sha256"] and need["games"]==140
    return {"games":140,"source_game":9,"leaf":18,"operation":"prf_odh(HKDF8)","exponents":["E_i_priv_2","S_r_priv_2"],
            "time_1_sha256":need["signed_aliases_sha256"]["time_1"],"library_sha256":a.sha(p),"tool_sha256":need["tool_sha256"],
            "mmPRF_ODH_macro_sha256":sha256(macro.encode()).hexdigest(),"rejected":["reduced_side_quota","reverse_HKDF8"]}
def main():
    if not __debug__:raise ValueError("enable Python assertions")
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument("--sources",type=Path,default=HERE.parents[1]);cli.add_argument("--verus",type=Path,required=True)
    cli.add_argument("--write",action="store_true");c=cli.parse_args();root=c.sources.resolve()
    a.predecessor(root);records={}
    for name,pin in PARENTS.items():
        a.need(a.sha(root/name)==pin,"different parent "+name);records[name]=json.loads((root/name).read_bytes())
    with tempfile.TemporaryDirectory(prefix="packet-odh-") as scratch:
        w=Path(scratch);strict_result=strict(root,w,c.verus.resolve(),records);cv_result=cv(root,w,records)
    out={"schema":"packet-odh-caller-salt-extract-v1","selected_game_sha256":a.GAME,"parents_sha256":PARENTS,"strict":strict_result,
         "cv":cv_result,"pricing":cases.pricing(root),"runtime":cases.vectors(),"scope":{"remaining":a.EXTRACT,"hmac":a.HMAC,
              "side_oracles":"both, real complete HKDF on non-equivalent shared points","preserved_signed_time":True,"actual_dh_extract_upper":None,
              "actual_hmac_advantages":None,"real_uniform_exponent_source":None,"original_packet_upper":None},
         "inputs_sha256":{PREFIX+n:a.sha(HERE/n) for n in ("README.md","experiment.rs","probability.rs","forwarding.rs","tester.py","price_odh.py","cases.py","check.py")}}
    data=json.dumps(out,indent=2,sort_keys=True)+"\n";dst=HERE/"evidence.json"
    if c.write:dst.write_text(data)
    else:a.need(dst.read_text()==data,"changed receipt")
    print(sha256(data.encode()).hexdigest(),flush=True)
if __name__=="__main__":main()
