"""Replay the selected signed games, prove both empty-oracle equalities and check the bound."""
import argparse
from copy import deepcopy
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import price

HERE=Path(__file__).resolve().parent
LEAF="proof/packet-empty-handshake-privacy/"
HANDOFF="proof/noise-packets/source_transport_handoff_evidence.json"
GAME_RECEIPT="proof/noise-packets/length-dummy-evidence.json"
PARENTS={price.PRICING:price.PRICING_SHA,HANDOFF:"58d45950b5ca9794e322d9f8fb0aefd4b5e6d6787405ea8827d9fb5519b0e8a7",
         GAME_RECEIPT:"170b38cb626aa53671bc028cfe872e290af9ece16ffe76f19d1f2a6967626150"}
NATIVE="tee/boundary/src/noise_nk.rs"
CV_EXPECTED="""equiv(ind_cpa(enc))
 k <-R key;
 foreach i <= N do Oenc(x:cleartext, d: add_data, n: nonce) := return(enc(x, d, k, n))
 <=(Penc(time, N, maxlength(x)))=>
 k <-R key;
 foreach i <= N do Oenc(x:cleartext, d: add_data, n: nonce) :=
 find u <= N suchthat defined(x[u],d[u],n[u],r[u]) && n = n[u] && (x <> x[u] || d <> d[u]) then
 event_abort repeated_nonce
 else let r: ciphertext = enc'(Z(x), d, k, n) in return(r)."""
SITES={
    36:["payload2_1: bitstring <- empty_bitstring;","r_12: bitstring <- enc(payload2_1, d_2, k_9, n_7);",
        "payload2_1: bitstring <- empty_bitstring;",
        "payload2_enc_2: bitstring <- enc(payload2_1, hashoutput_to_bitstring(H_r4), k_r4, n_7);"],
    37:["payload1_1: bitstring <- empty_bitstring;","r_13: bitstring <- enc(payload1_1, d_3, k_6, n_4);"]}

def require(cond,reason):
    if not cond:raise ValueError(reason)

def compact(s):
    return " ".join(s.split())

def selected_macro(lib):
    start=lib.index("def AEAD_nonce_all_args(")
    part=lib[start:lib.index("(* INT-CTXT *)",start)]
    require("alias enc' = enc." in part and "fun Z(cleartext):cleartext [autoSwapIf]." in part
            and "of the same length, consisting only of zeroes." in part,"changed zero/alias semantics")
    actual=part[part.index("equiv(ind_cpa(enc))"):]
    require(compact(actual)==compact(CV_EXPECTED),"changed IND-CPA oracle")
    return hashlib.sha256(compact(actual).encode()).hexdigest()

def projected_games(text):
    marks=list(re.finditer(r"^Game (\d+) is\n",text,re.M))
    require(len(marks)==140 and len({m[1] for m in marks})==140,"changed game tree")
    games={int(m[1]):text[m.end():marks[i+1].start() if i+1<len(marks) else len(text)] for i,m in enumerate(marks)}
    results={}
    for i,(time,g,who,port) in price.CELLS.items():
        match=[s.strip() for s in games[g].splitlines() if re.search(r"\b"+who+r"\b",s)]
        charge=f"{port} * P_enc({time}, 1, maxlength(game {g}: {who}))"
        abort="repeated_nonce_7" if i==36 else "repeated_nonce_8"
        transition=f"Applying equivalence ind_cpa(enc) [probability {charge} + Pr[event {abort} in game {g+1} with public variables secret_bit]]"
        require(match==SITES[i]+[transition],"different definitions, encryption uses or replacement cost in game "+str(g))
        results[str(i)]={"game":g,"plaintext_binder":who,"definitions":sum("<- empty_bitstring;" in l for l in match),
            "plaintext_bytes":0,"queries_per_key":1,"time":time,"signed_coefficient":"2 * "+port,
            "call":f"P_enc({time}, 1, maxlength(game {g}: {who}))","upper":"0"}
    return results

def reject(f,reason):
    try:f()
    except ValueError as e:
        require(reason in str(e),"wrong control failure: "+str(e));return
    raise ValueError("accepted changed condition "+reason)

def cv(root,w):
    sys.path.insert(0,str(root/"proof/noise-packets"))
    import query_resources as r
    parent=r.underlying();game=w/"packet.cv";proof=w/"proof.txt";cvroot=root/".tools/formal/cryptoverif2.13"
    tool=cvroot/"cryptoverif";lib=cvroot/"examples/noiseNK/mylib.cvl";library=lib.read_text();game.write_text(r.generate())
    require(price.sha(game)==parent["game_sha256"]==price.GAME and parent["library_sha256"]==price.sha(lib)
            and parent["tool_sha256"]==price.sha(tool),"different selected game or tool")
    require(game.read_text().count("expand AEAD_nonce(")==1 and "P_enc,     (* breaking IND-CPA *)" in game.read_text(),
            "different primitive macro")
    macro=selected_macro(library)
    run=subprocess.run([tool,"-lib",lib.with_suffix(""),"-o",w,"-oproof",proof,game],cwd=w,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,timeout=300)
    require(run.returncode==0,run.stderr.decode());text=proof.read_text()
    require(parent["bit_secrecy"] in text and all("RESULT "+k+" = "+v in text for k,v in parent["time_aliases"].items()),
            "different signed secrecy conclusion")
    rows=projected_games(text)
    reject(lambda:selected_macro(library.replace("alias enc' = enc.","alias enc' = other.")),"changed zero/alias semantics")
    reject(lambda:selected_macro(library.replace("= enc'(Z(x), d, k, n)","= enc'(Z(x), Z(d), k, n)")),"changed IND-CPA oracle")
    for i,old,new in [(36,SITES[36][0], "payload2_1: bitstring <- nonempty;"),
                       (37,"P_enc(time_38, 1, maxlength(game 136: payload1_1))","P_enc(time_38, 2, maxlength(game 136: payload1_1))")]:
        pos=text.index("Game "+str(price.CELLS[i][1])+" is\n")
        reject(lambda:projected_games(text[:pos]+text[pos:].replace(old,new,1)),"different definitions")
    native=(root/NATIVE).read_text()
    for link in ["let empty=[0u8;0]; proof {assert(empty@ =~= Seq::<u8>::empty());}",
                 "p.seal(&key,0,h.bytes(),&empty,&mut tag)",
                 "write_handshake(&mut p,&mut state,&ephemeral,key,first)",
                 "write_handshake(&mut r.p,&mut r.state,&ephemeral,&peer,second)"]:
        require(link in native,"different linked handshake source "+link)
    return {"macro_normalized_sha256":macro,"library_sha256":price.sha(lib),"cryptoverif_sha256":price.sha(tool),
            "games":len(re.findall(r"^Game \d+ is\n",text,re.M)),"selected":rows,
            "controls":["different_encryption_alias","mask_associated_data","nonempty_branch","second_query"]}

def strict(root,w,v):
    parent=root/"proof/packet-primitive-certificates"
    sys.path.insert(0,str(parent));prev=price.module("empty_prior_strict",parent/"strict.py")
    staged,tools=prev.stage(root,w)
    reference=json.loads((root/price.PRICING).read_bytes())["strict"]
    require(staged==reference["signed_source_sha256"] and tools=={k:price.sha(v.parent/k) for k in tools},"different signed base/tool")
    flags=[v,"--no-cheating","--num-threads","1","--rlimit","30","--triggers-mode","silent","--crate-type","lib"]
    base=prev.run(flags+["--compile","--crate-name","certificate_base","--export",w/"base.vir",w/"base.rs"],w)
    src=HERE/"privacy.rs";target=w/src.name;s=src.read_text();target.write_text(s)
    cmd=flags+["--extern","certificate_base="+str(w/"libcertificate_base.rlib"),"--import","certificate_base="+str(w/"base.vir"),target]
    count=prev.run(cmd,w)
    failures={}
    for label,old,new in [
        ("allow_nonempty_query","q.message.len()==0","q.message.len()<=1"),
        ("zero_associated_data","q.message},q.ad,q.nonce","q.message},if masked{zero(q.ad)}else{q.ad},q.nonce"),
        ("count_unanswered_slot_as_prior","answer(seal,k,q,Seq::empty(),masked)","answer(seal,k,q,seq![Query{message:q.message.push(1),..q}],masked)"),
        ("switch_last_signed_coefficient","+(2*q[4])*v[37]","+(2*q[5])*v[37]")]:
        require(old in s,"missing mutation "+label);target.write_text(s.replace(old,new))
        run=subprocess.run([str(x) for x in cmd],cwd=w,text=True,capture_output=True,timeout=180)
        log=run.stdout+run.stderr
        require(run.returncode and re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
                and re.search(r"error: (assertion failed|postcondition not satisfied|precondition not satisfied)",log)
                and not re.search("error\\[E|limit \\(rlimit\\) exceeded|timed out",log),label+"\n"+log)
        failures[label]="semantic obligation rejected"
    return {"signed_source_sha256":staged,"signed_obligations":base,"article_obligations":count,
            "controls":failures,"tools_sha256":tools}

def main():
    if not __debug__:raise SystemExit("keep Python assertions enabled")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources",type=Path,default=HERE.parents[1]);parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--focus",action="store_true");parser.add_argument("--write",action="store_true");args=parser.parse_args()
    root=args.sources.resolve();v=args.verus.resolve()
    for path,h in PARENTS.items():require(price.sha(root/path)==h,"different parent "+path)
    handoff=json.loads((root/HANDOFF).read_bytes());require(price.sha(root/NATIVE)==handoff["input_sha256"][NATIVE],"different selected handshake")
    with tempfile.TemporaryDirectory(prefix="empty-handshake-") as temp:
        w=Path(temp);checked=strict(root,w,v)
        if args.focus:print(checked);return
        games=cv(root,w)
    from cases import verify
    checked_cases=verify(root)
    result={"schema":"packet-empty-handshake-privacy-v1","parents_sha256":PARENTS,"selected_game_sha256":price.GAME,
        "cv":games,"strict":checked,"pricing":checked_cases,
        "scope":{"zero_rows":[36,37],"real_cipher_oracle_advantage":"0","arbitrary_common_key_and_context":True,
                 "one_query_per_local_key":True,"handshake_plaintext_bytes":0,"remaining_traffic_privacy":[34,35],
                 "nine_integrity_terms_changed":False,"deployment_estimate":None},
        "inputs_sha256":{LEAF+n:price.sha(HERE/n) for n in ("check.py","privacy.rs","price.py","cases.py","README.md")}}
    wire=json.dumps(result,indent=2,sort_keys=True)+"\n";dest=HERE/"evidence.json"
    if args.write:dest.write_text(wire)
    else:require(dest.read_text()==wire,"evidence changed")
    print(hashlib.sha256(wire.encode()).hexdigest())
if __name__=="__main__":main()
