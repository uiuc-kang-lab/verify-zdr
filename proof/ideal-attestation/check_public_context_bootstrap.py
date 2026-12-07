"""Check public-only context bootstrap against the selected packet process and source encoders."""
import argparse
import json
import os
from pathlib import Path
import shutil
import tempfile
import check_middle_packet_reduction as middle
from check_middle_packet_reduction import packet, joint

HERE, ROOT = middle.HERE,middle.ROOT
ARTICLE = HERE / "public_context_bootstrap.rs"
SLOTS = HERE / "public_context_schedule.rs"
VECTORS = HERE / "public_context_bootstrap_vectors.rs"
PARENT = HERE / "middle_packet_reduction_evidence.json"
PIN = "ac8a9fdcf8639379e74e882f03f33117874f3d88947858a68ee2c143a057ebae"


def stage(target):
    entry,_ = middle.stage(target)
    shutil.copyfile(ARTICLE, entry.with_name(ARTICLE.name))
    with entry.open("a") as dst:
        dst.write('\ninclude!("'+ARTICLE.name+'");\n')
    return entry,entry.with_name(ARTICLE.name)


def flags(w,v):
    args=middle.flags(w,v)
    args[args.index("--crate-name")+1]="public_context_bootstrap"
    return args


def driver(w,v):
    source=w/"query_driver.rs"
    packet.stage_driver(source)
    parent=json.loads((HERE/"packet_environment_evidence.json").read_bytes())
    packet.checked(source,parent["staged_driver_sha256"])
    source.write_text(source.read_text()+"\n"+SLOTS.read_text())
    return packet.strict([v,"--crate-type","lib","--crate-name","query_driver","--num-threads","1","--triggers-mode","silent",
        "--no-cheating","--compile","--export",w/"query_driver.vir","--out-dir",w,source],w)


def parents(v):
    packet.checked(PARENT,PIN)
    previous=json.loads(PARENT.read_bytes())
    for group in ("inputs_sha256","parents_sha256"):
        for name,pin in previous[group].items():
            packet.checked(ROOT/name,pin)
    for name,pin in previous["tools_sha256"].items():
        packet.checked(v.parent/name,pin)
    middle.parents(v)
    game=packet.underlying()
    src="".join(packet.generate().rsplit("\nprocess\n",1)[1].split())
    tokens=("in(c_start,());newkey_hash:hashkey_t;newsecret_bit:bool;out(c_public_hash,key_hash);",
            "!i_C<=n_Cin(c_new_context,());newS_r_priv:Z_t;letS_r_pub=exp(g,S_r_priv)inout(c_publickeys,S_r_pub);",
            "in(c_public_prologue,(prologue:bitstring,challenge:bitstring,offer:bitstring));out(c_context_ready,(packet_frame(challenge),packet_frame(offer)));",
            "initiator(i_C,key_hash,prologue,S_r_pub,secret_bit)|responder(i_C,key_hash,prologue,S_r_priv,S_r_pub,secret_bit)")
    at=0
    for item in tokens:
        if src.count(item)!=1 or (where:=src.index(item))<at:
            raise ValueError("different selected packet setup")
        at=where+len(item)
    return previous,game


CASES=(
    ("form","substitute_challenge_for_offered_key","offer::Offer{key,deployment,max_request:request","offer::Offer{key:challenge,deployment,max_request:request"),
    ("form","drop_empty_evidence_guard","if ev.len()==0 || ev.len()>offer::MAX_EVIDENCE{","if ev.len()>offer::MAX_EVIDENCE{"),
    ("bootstrap_from","refuse_valid_frontend_input","if !offer::valid_limits(request,response){","if true || !offer::valid_limits(request,response){"),
    ("bootstrap_from","misreport_authorization_denial","Formation::Denied=>return Status::Denied","Formation::Denied=>return Status::IssueFailed"),
    ("bootstrap_from","authorize_challenge_as_context_key","let formed=form(issuer,id,nonce,key,deployment","let formed=form(issuer,id,nonce,nonce,deployment"),
    ("bootstrap_from","send_prologue_to_context_zero","Command::Ask(Input::Prologue,id),body","Command::Ask(Input::Prologue,0),body"),
    ("bootstrap_from","send_key_as_noise_prologue","buffers(copied(&offer.claim.binding),copied(challenge)","buffers(copied(&offer.claim.key),copied(challenge)"),
    ("bootstrap_from","accept_swapped_ready_frames","if !identical(&ready,&expected){","if false{"),
    ("bootstrap_from","restart_on_next_context","if matches!(mode,Mode::Fresh){\n    let (ca,start)","if true{\n    let (ca,start)"),
    ("step","omit_forwarded_public_observation","self.history.packets.push(observed);",""),
    ("step","erase_silent_reply_charge","self.rows=Ghost(rs.push(row));","self.rows=Ghost(if answer.is_some(){rs.push(row)}else{rs});"),
)
def controls(w,v,entry):
    import re
    argv=[a for a in flags(w,v) if a!="--no-cheating"]
    path=entry.with_name(ARTICLE.name);original=path.read_text();out={}
    for function,name,before,after in CASES:
        if original.count(before)!=1:raise ValueError("ambiguous control "+name)
        path.write_text(original.replace(before,after))
        try:
            rc,log=packet.capture([*argv,"--verify-only-module","public_context","--verify-function","*"+function,entry],w,ok=False)
        finally:
            path.write_text(original)
        error=re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$",log,re.M)
        if (not rc or not error or ARTICLE.name+":" not in log
                or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?\b",log,re.M)
                or re.search(r"error\[E|resource limit|rlimit|timed? ?out|internal error",log,re.I)):
            raise ValueError("wrong semantic control "+name+"\n"+log)
        out[name]=error[1]
    return out


def vector_runs(w,v):
    from hashlib import sha256
    import struct
    with tempfile.TemporaryDirectory(prefix="public-context-exe-",dir=os.getenv("ZDR_EXEC_TMP","/tmp")) as t:
        binary=Path(t)/"run"
        packet.capture(["rustc","--edition=2021","-C","opt-level=s","-C","strip=symbols",
            "-L",f"dependency={w}","-L",f"dependency={v.parent}",
            "--extern",f"vstd={v.parent}/libvstd.rlib",
            "--extern",f"public_context_bootstrap={w}/libpublic_context_bootstrap.rlib",
            "--extern",f"query_driver={w}/libquery_driver.rlib",VECTORS,"-o",binary],w)
        _,text=packet.capture([binary],w)
    lines=text.strip().splitlines();sample=lines.pop(0).split()
    if len(sample)!=4 or sample[0]!="sample":raise ValueError("missing runtime sample")
    H=lambda x:sha256(x).digest()
    suite=b"Noise_NK_25519_ChaChaPoly_SHA256"
    req_resp=struct.pack(">II",257,4098)
    fields=b"".join(bytes([i])*32 for i in (4,7,8))+H(b"confined-tee/config/v1\0one-request\0no-resume\0no-early-data\0"+suite+req_resp)
    key=bytes(range(159,191));nonce=bytes(range(11,43));evidence=bytes.fromhex("a10923")
    expected_offer=b"ZTO1"+key+fields+req_resp+struct.pack(">I",len(evidence))+evidence
    expected_binding=H(b"confined-tee/attested-channel/v1\0"+suite+nonce+key+H(b"zdr-tee/deployment-identity/v1\0"+fields))
    if (list(map(bytes.fromhex,sample[1:]))!=[expected_binding,expected_offer,nonce] or len(lines)!=23
            or lines[-1]!="two contexts one Start five calls distinct keys same nonce"):
        raise ValueError("different canonical bootstrap experiment\n"+text)
    return {"samples":lines,"canonical_offer_sha256":sha256(expected_offer).hexdigest(),"binding":expected_binding.hex()}


def finish(w,v,counts,query_count):
    prev,game=parents(v)
    if counts!=prev["strict_addressed_prerequisites"] or query_count!=prev["strict_query_driver"]+1:
        raise ValueError("different imported dependency graph")
    entry,_=stage(w/"join")
    n=packet.strict([*flags(w,v),"--no-cheating","--compile","--out-dir",w,entry],w)
    runs=vector_runs(w,v);neg=controls(w,v,entry)
    paths=(Path(__file__).resolve(),ARTICLE,SLOTS,VECTORS,Path(middle.__file__),packet.MAIN,packet.ARGUMENTS,
           packet.SCHEDULE,ROOT/"proof/noise-packets/query_driver.rs",ROOT/"tee/src/channel.rs",
           *(ROOT/"tee/boundary/src"/p for p in ("preimage.rs","offer.rs","packet_game.rs","server.rs")))
    return {"parents_sha256":{str(PARENT.relative_to(ROOT)):PIN},
            "inputs_sha256":{str(p.relative_to(ROOT)):packet.sha(p) for p in paths},
            "tools_sha256":prev["tools_sha256"],"selected_game_sha256":game["game_sha256"],
            "staged_experiment_sha256":joint.staged_sources(w/"join"),
            "staged_driver_sha256":packet.sha(w/"query_driver.rs"),"strict_addressed_prerequisites":counts,
            "strict_query_driver":query_count,"strict_public_context_bootstrap":n,"vectors":runs,"semantic_controls":neg}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    args=cli.parse_args()
    if not args.verus:cli.error("source scripts/env.sh or supply --verus")
    with tempfile.TemporaryDirectory(prefix="public-context-bootstrap-") as dest:
        w=Path(dest);v=args.verus.resolve();parents(v)
        value=finish(w,v,joint.dependencies(w,v),driver(w,v))
    print(json.dumps(value,indent=2,sort_keys=True))
