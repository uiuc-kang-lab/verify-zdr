"""Strictly replay the nonempty signed privacy reductions and executable pricing."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import price_traffic as a
import cases

HERE=Path(__file__).resolve().parent
PREFIX="proof/packet-traffic-privacy/"
MUTATIONS={
    "alter_authentication_key":("if 64<=j<64+x.len() {x[j-64]} else {0}","if j<64 {1} else if 64<=j<64+x.len() {x[j-64]} else {0}"),
    "use_block_zero_for_payload":("ensures (q.nonce,i as u32)!=(q.nonce,j as u32)","ensures (i==0 && j==1) ==> (q.nonce,i as u32)==(q.nonce,j as u32)"),
    "mask_the_wrong_world":("if zero {0} else {x[i]}","if zero {x[i]} else {x[i]}"),
    "drop_authentication_query":("calls(op).len()<=1+(n+63)/64","calls(op).len()<=(n+63)/64"),
}
MUTATIONS["drop_zero_prf_term"]=("dist(raw,ref_raw)+dist(zero,ref_zero),","dist(raw,ref_raw),")

def verifier(args,w,negative=None):
    result=subprocess.run([str(x) for x in args],cwd=w,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=600)
    s=result.stdout
    if negative:
        a.need(result.returncode and re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",s)
               and re.search(r"error: (postcondition not satisfied|precondition not satisfied|assertion failed)",s)
               and all(x not in s for x in ("error[E","resource limit","timed out")),negative+"\n"+s)
        return
    m=re.search(r"verification results:: (\d+) verified, 0 errors",s)
    a.need(result.returncode==0 and m,"strict verifier\n"+s)
    return int(m[1])

def strict(root,v,w,rec):
    pred=root/"proof/packet-exposed-tester-work"
    sys.path.insert(0,str(pred))
    old=a.module("privacy_full_block_stage",pred/"check.py");old.stage(root,w)
    tool={k:a.sha(v.parent/k) for k in ("verus","rust_verify","vstd.vir","z3")}
    a.need(tool==rec["packet-exposed-tester-work"]["tools_sha256"],"changed verifier")
    flags=[v,"--no-cheating","--num-threads","1","--rlimit","30","--triggers-mode","silent","--crate-type","lib"]
    base=verifier(flags+["--crate-name","privacy_base","--compile","--export","base.vir","lib.rs"],w)
    a.need(base==rec["packet-exposed-tester-work"]["strict_verus_obligations"],"different strict prerequisite count")
    cert=root/"proof/packet-primitive-certificates";sys.path.insert(0,str(cert))
    arithmetic=a.module("traffic_arithmetic_stage",cert/"strict.py")
    signed_hash,_=arithmetic.stage(root,w)
    a.need(signed_hash==rec["packet-empty-handshake-privacy"]["strict"]["signed_source_sha256"],"different signed arithmetic")
    raw=(w/"base.rs").read_text()
    extracted=raw[raw.index("pub open spec fn reported("):raw.index("pub proof fn selected(q:Seq<nat>,v:Seq<nat>)")]
    (w/"signed_expression.rs").write_text("use vstd::prelude::*;\nverus! {\n"+extracted+"}\n")
    shutil.copyfile(HERE/"signed.rs",w/"signed.rs")
    entry=w/"privacy.rs"
    entry.write_text("pub use privacy_base::{blocks,observer,primitive,wire,wire_source,blind,work};\npub mod signed_expression;\npub mod traffic;\npub mod signed;\n")
    cmd=flags+["--extern","privacy_base="+str(w/"libprivacy_base.rlib"),"--import","privacy_base="+str(w/"base.vir"),entry]
    target=w/"traffic.rs";body=(HERE/"traffic.rs").read_text();target.write_text(body)
    count=verifier(cmd,w)
    print("strict article",count,flush=True)
    for label,(before,after) in MUTATIONS.items():
        a.need(body.count(before)==1,"ambiguous semantic control "+label)
        target.write_text(body.replace(before,after))
        verifier(cmd,w,label)
        print("rejected",label,flush=True)
    target.write_text(body)
    path=w/"signed.rs";signed=path.read_text()
    before="(2*q[5])*j*(response.hop(false)+response.hop(true)),"
    a.need(signed.count(before)==1,"ambiguous coefficient")
    path.write_text(signed.replace(before,"(2*q[4])*j*(response.hop(false)+response.hop(true)),"))
    verifier(cmd,w,"wrong_signed_response_weight")
    return {"signed_source_sha256":signed_hash,"signed_expression_sha256":hashlib.sha256(extracted.encode()).hexdigest(),"parent_obligations":base,"article_obligations":count,"tools_sha256":tool,"rejected":list(MUTATIONS)+["wrong_signed_response_weight"]}

def projected(text):
    rows={}
    for i,(g,binder,t,role) in a.ROWS.items():
        chunk=text.split("Game "+str(g)+" is\n")[1].split("Game "+str(g+1)+" is\n")[0]
        if i==34:
            port,raw,alt,u,counter,slot,loop,k,key,ad,n,c="c_N_init_send_config","plaintext_data_0_0","plaintext_data_1","use_original_2","counter_2","u_36","u_39","T_i_send_7","T_i_send_7[u_91]","d","n_8","r_10"
        else:
            port,raw,alt,u,counter,slot,loop,k,key,ad,n,c="c_N_resp_send_config","plaintext_0_2","plaintext_6","use_original_3","counter_3","u_18","u_21","T_i_recv_7","T_i_recv_7","d_1","n_9","r_11"
        expected=[
            f"{port}({raw}: bitstring, {u}: bool, {counter}: counter_t) :=",
            f"if {counter} = counter_0 then",
            f"find {slot} = {loop} <= n_M suchthat defined({binder}[{loop}]) then","yield","else",
            f"{alt}: bitstring <- if_fun({u}, {raw}, dummy_{role.split('_')[0]}(Zero({raw})));",
            f"{binder}: bitstring <- if_fun(secret_bit, {raw}, {alt});",f"{ad}: bitstring <- empty_bitstring;",
            f"{n}: nonce_t <- nonce_0;",f"{c}: bitstring <- enc({binder}, {ad}, {key}, {n});",
            f"return({counter}, {c}, packet_frame({c}))"]
        lines=[s.strip() for s in chunk.splitlines()]
        at=lines.index(expected[0])
        need=a.need
        need(lines[at:at+len(expected)]==expected and lines.count(f"{k} <-R key_t;")==1,"different local key or complete sender")
        cost=f"#c_init2resp_recv * P_enc({t}, n_M, maxlength(game {g}: {binder}))"
        abort=f"repeated_nonce_{5+i-34}"
        change=f"Applying equivalence ind_cpa(enc) [probability {cost} + Pr[event {abort} in game {g+1} with public variables secret_bit]]"
        mentions=[s for s in lines if re.search(r"\b"+binder+r"\b",s)]
        need(mentions==[expected[j] for j in (2,6,9)]+[change],"different sender occurrences or privacy replacement")
        rows[str(i)]={"game":g,"time":t,"cipher_binder":binder,"nonce":"nonce_0","associated_data_bytes":0,
                     "actual_result":"counter, ciphertext, framed ciphertext","event":abort,"signed_coefficient":"2 * #c_init2resp_recv"}
    return rows

def cv(root,w,rec):
    parent=root/"proof/packet-empty-handshake-privacy"
    sys.path.insert(0,str(parent))
    prior=a.module("traffic_macro_prior",parent/"check.py")
    e=a.module("privacy_cv_bindings",root/"proof/packet-exposed-integrity/bounds.py")
    _,text=e.replay(root,w)
    lib=root/".tools/formal/cryptoverif2.13/examples/noiseNK/mylib.cvl"
    macro=prior.selected_macro(lib.read_text())
    ref=rec["packet-empty-handshake-privacy"]["cv"];a.need(macro==ref["macro_normalized_sha256"],"different privacy macro")
    out=projected(text)
    for old,new,why in [
        ("d: bitstring <- empty_bitstring;","d: bitstring <- other;","different local key or complete sender"),
        ("T_i_recv_7 <-R key_t;","T_i_recv_7 <- k_r4;","different local key or complete sender"),
        ("P_enc(time_36, n_M, maxlength(game 127: plaintext_7))","P_enc(time_36, 2, maxlength(game 127: plaintext_7))","different sender occurrences"),
    ]:
        cases.rejects(lambda:projected(text.replace(old,new)),why)
    return {"games":ref["games"],"library_sha256":a.sha(lib),"macro_normalized_sha256":macro,
            "cryptoverif_sha256":ref["cryptoverif_sha256"],"leaves":out,"rejected":["nonempty_sender_AD","reused_local_key","second_encryption"]}

def main():
    if not __debug__:raise ValueError("keep Python assertions enabled")
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--sources",type=Path,default=HERE.parents[1]);cli.add_argument("--verus",type=Path,required=True)
    cli.add_argument("--write",action="store_true");args=cli.parse_args()
    root=args.sources.resolve();rec=a.parents(root)
    with tempfile.TemporaryDirectory(prefix="traffic-privacy-") as temp:
        w=Path(temp);strict_result=strict(root,args.verus.resolve(),w,rec)
        games=cv(root,w,rec)
    fixture=cases.runtime(root);pricing=cases.pricing(root)
    assert pricing["nine_integrity_tester_weight"]==30 and pricing["four_privacy_tester_weight"]==16
    assert pricing["unpriced_weight"]-sum(r["weight"] for r in pricing["rows"])-30==pricing["other_unpriced_weight"]
    result={"schema":"packet-traffic-privacy-v1","selected_game_sha256":a.GAME,
            "parents_sha256":{"proof/"+n+"/evidence.json":h for n,h in a.PARENTS.items()},
            "cv":games,"strict":strict_result,"runtime":fixture,"pricing":pricing,
            "scope":{"ideal_privacy_gap":"0","generic_ad_bytes":a.AD_MAX,"maximum_queries_per_local_key":1,
                     "prp_switching_charge":"0","real_privacy_certified_by_default":False,"deployment_estimate":None},
            "inputs_sha256":{PREFIX+n:a.sha(HERE/n) for n in ("README.md","check.py","traffic.rs","signed.rs","tester.py","cases.py","price_traffic.py")}}
    data=json.dumps(result,sort_keys=True,indent=2)+"\n";dst=HERE/"evidence.json"
    if args.write:dst.write_text(data)
    else:a.need(dst.read_text()==data,"evidence differs")
    print(hashlib.sha256(data.encode()).hexdigest())

if __name__=="__main__":main()
