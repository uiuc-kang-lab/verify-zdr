"""Replay the seven signed KDF substitutions and the one-key HMAC reductions."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import cases
import price_hkdf as a

HERE=Path(__file__).resolve().parent
PREFIX="proof/packet-hkdf-prf/"
NATIVE="tee/boundary/src/noise_nk.rs"
CARRIER="tee/boundary/src/challenge_sampling.rs"
MUTATIONS={
    "expand_without_chaining":("reduction.rs","(first,h(first.push(2u8)))","(first,h(seq![2u8]))"),
    "wrong_target_key":("reduction.rs","expand_tester(h,d,k,keyed(h,salt(d,k)))","expand_tester(h,d,k,keyed(h,word(d,0)))"),
    "overwrite_on_repeated_input":("reduction.rs","Some(r)=>run(p,f,h.push((x,r)),cache,(n-1) as nat)","Some(r)=>run(p,f,h.push((x,f(cache.len(),x))),cache,(n-1) as nat)"),
    "underprice_target_queries":("accounting.rs","Meter::Challenge=>2,_=>0","Meter::Challenge=>1,_=>0"),
    "reuse_first_uniform_word":("reduction.rs","else if m==u.0.push(2u8) {u.1}","else if m==u.0.push(2u8) {u.0}"),
    "charge_wrong_sender":("signed.rs","(2*q[4])*a[5],","(2*q[6])*a[5],"),
}
def verify(cmd,w,name=None):
    run=subprocess.run([str(x) for x in cmd],cwd=w,text=True,capture_output=True,timeout=360);r=run.stdout+run.stderr
    if name:
        a.need(run.returncode and re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",r)
               and re.search(r"error: (assertion failed|postcondition not satisfied|precondition not satisfied)",r)
               and all(x not in r for x in ("error[E","resource limit","timed out")),name+"\n"+r)
        return
    m=re.search(r"verification results:: (\d+) verified, 0 errors",r);a.need(m and run.returncode==0,"strict failure\n"+r)
    return int(m[1])

def stage(root,w,rec):
    input_sha={NATIVE:rec["proof/noise-packets/source_transport_handoff_evidence.json"]["input_sha256"][NATIVE],
               CARRIER:rec["proof/noise-packets/packet_hash_carrier_evidence.json"]["inputs_sha256"][CARRIER]}
    for path,h in input_sha.items():a.need(a.sha(root/path)==h,"changed native source "+path)
    whole=(root/NATIVE).read_text()
    # The surrounding crate imports Transport, Failure, Session, Endpoint and Nonces only in later sections.
    excerpt="use vstd::prelude::*;\n"+whole[whole.index("verus! {"):whole.index("pub fn protocol_name()")]+"}\n"
    (w/"noise.rs").write_text(excerpt);shutil.copyfile(root/CARRIER,w/"finite.rs")
    base=root/"proof/packet-primitive-certificates";sys.path.insert(0,str(base))
    prior=a.module("hkdf_signed_stage",base/"strict.py");h,_=prior.stage(root,w)
    traffic=rec["proof/packet-traffic-privacy/evidence.json"]["strict"]
    a.need(h==traffic["signed_source_sha256"],"changed signed sum generator")
    s=(w/"base.rs").read_text();formula=s[s.index("pub open spec fn reported("):s.index("pub proof fn selected(q:Seq<nat>,v:Seq<nat>)")]
    hx=hashlib.sha256(formula.encode()).hexdigest();a.need(hx==traffic["signed_expression_sha256"],"different signed expression")
    (w/"signed_expression.rs").write_text("use vstd::prelude::*;\nverus! {\n"+formula+"}\n")
    (w/"base.rs").write_text("pub mod noise;pub mod finite;pub mod signed_expression;\n")
    (w/"article.rs").write_text("pub use hkdf_base::{noise,finite,signed_expression};\npub mod reduction;pub mod accounting;pub mod signed;\n")
    for n in ("reduction.rs","accounting.rs","signed.rs"):shutil.copyfile(HERE/n,w/n)
    return {"actual_sources_sha256":input_sha,"source_excerpt_sha256":hashlib.sha256(excerpt.encode()).hexdigest(),
            "signed_expression_sha256":hx,"signed_source_sha256":h}

def strict(root,v,w,rec):
    out=stage(root,w,rec)
    tools={k:a.sha(v.parent/k) for k in ("verus","rust_verify","vstd.vir","z3")}
    a.need(tools==rec["proof/packet-traffic-privacy/evidence.json"]["strict"]["tools_sha256"],"wrong verifier")
    flags=[v,"--no-cheating","--num-threads","1","--rlimit","25","--triggers-mode","silent","--crate-type","lib"]
    parent=verify(flags+["--crate-name","hkdf_base","--compile","--export","base.vir","base.rs"],w)
    cmd=flags+["--extern","hkdf_base="+str(w/"libhkdf_base.rlib"),"--import","hkdf_base="+str(w/"base.vir"),w/"article.rs"]
    count=verify(cmd,w);print("strict",parent,count,flush=True)
    for name,(path,old,new) in MUTATIONS.items():
        t=w/path;s=t.read_text();a.need(s.count(old)==1,"ambiguous control "+name)
        t.write_text(s.replace(old,new))
        try:verify(cmd,w,name)
        finally:t.write_text(s)
        print("rejected",name,flush=True)
    return dict(out,source_obligations=parent,article_obligations=count,tools_sha256=tools,rejected=list(MUTATIONS))

def substitutions(text):
    g=None;seen={}
    for l in text.splitlines():
        game=re.match(r"^Game (\d+) is$",l)
        if game:g=int(game[1])
        if l.startswith("Applying equivalence prf(HKDF"):
            a.need(g not in seen,"duplicate PRF transform");seen[g]=l
    rows={}
    for i,(g,t,fn,q,port) in a.ROWS.items():
        expected=f"Applying equivalence prf({fn}) [probability {port} * Pprf({t}, {q})]"
        a.need(seen.pop(g,None)==expected,"different KDF substitution")
        rows[str(i)]={"game":g,"function":fn,"time":t,"queries":q,"coefficient":"2 * "+port}
    a.need(not seen,"unexpected additional KDF substitution")
    return rows

def cv(root,w):
    old=a.module("hkdf_replay",root/"proof/packet-exposed-integrity/bounds.py");_,text=old.replay(root,w)
    lib=root/".tools/formal/cryptoverif2.13/examples/noiseNK/mylib.cvl";s=lib.read_text();game=(w/"packet.cv").read_text()
    for stmt in ["expand PRF(hashoutput_t, G8_t, prfoutput_t, HKDF1, Pprf).","expand PRF(hashoutput_t, empty_t, twokeys_t, HKDF2, Pprf).",
                 "forall k: hashoutput_t, x: G8_t; HKDF8(x,k) = HKDF1(k,x) [manual].",
                 "let concat_two_keys(T_r_recv: key_t, T_r_send: key_t) = HKDF2(ck_r2, empty_val) in",
                 "let concat_two_keys(T_i_send: key_t, T_i_recv: key_t) = HKDF2(ck_i2, empty_val) in"]:
        a.need(game.count(stmt)==1,"different process declaration "+stmt)
    for stmt in ['in time t, for one key, N queries to the PRF of length at most l.',
                 'equiv(prf(f)) special prf("key_first", f, Pprf, (k, r, x, y, z, u)).',
                 'fun concat(part1_t, part2_t): input_t [bijective].','<= (0) =>']:
        if stmt=='<= (0) =>':a.need('<=(0)=>\n     foreach i <= N do part1 <-R part1_t; part2 <-R part2_t;' in s,'changed product distribution')
        else:a.need(stmt in s,'different PRF oracle or product definition')
    rows=substitutions(text)
    examples=[("Applying equivalence prf(HKDF2) [probability #c_init2resp_recv * Pprf(time_10, 1)]","Applying equivalence prf(HKDF1) [probability #c_init2resp_recv * Pprf(time_10, 1)]"),
              ("Pprf(time_5, 1 + n_S)","Pprf(time_5, 1)")]
    for x,y in examples:cases.rejects(lambda:substitutions(text.replace(x,y)),"different KDF substitution")
    return {"games":len(re.findall(r"^Game \d+ is\n",text,re.M)),"library_sha256":a.sha(lib),"selected":rows,
            "tool_sha256":a.sha(root/".tools/formal/cryptoverif2.13/cryptoverif"),"rejected":["wrong_equivalence","second_group_quota_omitted"]}

def main():
    if not __debug__:raise ValueError("keep Python assertions enabled")
    c=argparse.ArgumentParser(description=__doc__);c.add_argument("--sources",type=Path,default=HERE.parents[1]);c.add_argument("--verus",type=Path,required=True)
    c.add_argument("--write",action="store_true");args=c.parse_args();root=args.sources.resolve();rec=a.verify_inputs(root)
    with tempfile.TemporaryDirectory(prefix="packet-hkdf-") as w:
        s=strict(root,args.verus.resolve(),Path(w),rec);games=cv(root,Path(w))
    result={"schema":"packet-hkdf-prf-v1","selected_game_sha256":a.GAME,"parents_sha256":a.PARENTS,"strict":s,"cv":games,
            "runtime":cases.vectors(),"pricing":cases.pricing(root),
            "scope":{"ordinary_primitive":a.PRIMITIVE,"ideal_expansion_gap":"0","random_key_collision_surcharge":"0",
                     "encoded_group_domain_external":True,"real_hmac_advantage":None,"PRF_ODH_changed":False,
                     "SHA256_collision_changed":False,"production_estimate":None},
            "inputs_sha256":{PREFIX+x:a.sha(HERE/x) for x in ("README.md","reduction.rs","accounting.rs","signed.rs","check.py","tester.py","cases.py","price_hkdf.py")}}
    data=json.dumps(result,sort_keys=True,indent=2)+"\n";dst=HERE/"evidence.json"
    if args.write:dst.write_text(data)
    else:a.need(dst.read_text()==data,"receipt changed")
    print(hashlib.sha256(data.encode()).hexdigest())
if __name__=="__main__":main()
