#!/usr/bin/env python3
"""Check a causal match of the public native cipher word to genuine queued application operations."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode=True
from build import ARBITER, HERE, LOWER, MONITOR, NATIVE, PINS, ROOT, check_parents, digest, must, stage
from fixture import host

HISTORY="flight_sessions::first_read_pool::flight_stream::flight_history"

def run(args,work):
    p=subprocess.run(args,cwd=work,text=True,capture_output=True,timeout=360)
    return p.returncode,p.stdout+p.stderr

def negative(entry,flags,work):
    source=entry.with_name("queued.rs")
    original=source.read_text()
    cases={
        "discard_owner_at_decrypt_issue":(
            "queued","emitted","7 => Some(Edge::Issue(Tag{slot:i,cipher:Cipher::Decrypt})),",
            "7 => Some(Edge::Issue(Tag{slot:0,cipher:Cipher::Decrypt})),","queued.rs"),
        "conflate_encrypt_return_and_issue":(
            "queued","emitted","3 => Some(Edge::Return(Tag{slot:i,cipher:Cipher::Encrypt})),",
            "3 => Some(Edge::Issue(Tag{slot:i,cipher:Cipher::Encrypt})),","queued.rs"),
        "report_delivery_as_another_issue":(
            "queued","board_return","Some((tags,edges.push(Edge::Return(t)))),",
            "Some((tags,edges.push(Edge::Issue(t)))),","queued.rs"),
        "hide_a_live_waiting_handle":(
            "queued","outstanding","matches!(self.board.rows[id].state,State::Delivered)",
            "matches!(self.board.rows[id].state,State::Waiting(_)|State::Delivered)","queued.rs"),
        "award_a_cipher_event_to_an_empty_quiet_suffix":(
            "queued","silence","decoded(word+extra).unwrap().1==decoded(word).unwrap().1,",
            "decoded(word+extra).unwrap().1.len()==decoded(word).unwrap().1.len()+1,","queued.rs"),
        "invert_the_actual_oracle_return_class":(
            HISTORY,"application_entered","pending::Class::Application(!(apps.last().2 is Silent))",
            "pending::Class::Application(apps.last().2 is Silent)","flight_history.rs"),
    }
    result={}
    for label,(module,method,old,new,path) in cases.items():
        if method=="emitted":
            start=original.index("fn emitted(")
            lo=original.index(old,start)
            must(original.count(old,start)==1,label)
            mutant=original[:lo]+original[lo:].replace(old,new,1)
        else:
            must(original.count(old)==1,label)
            mutant=original.replace(old,new)
        source.write_text(mutant)
        try:
            code,log=run([*flags,"--verify-only-module",module,"--verify-function","*"+method,entry],work)
        finally:
            source.write_text(original)
        errors=re.findall(r"^error: (postcondition not satisfied|assertion failed|precondition not satisfied)\n\s*--> [^\n]*"
                          +re.escape(path)+r":\d+:\d+",log,re.M)
        must(code and errors and re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?",log,re.M)
             and not re.search(r"resource limit|timed out|timeout|error\[E|internal error",log,re.I),label+"\n"+log)
        result[label]={"module":module,"method":method,"diagnostics":sorted(set(errors))}
    return result

def check(root,work,verus,rustc):
    rows=check_parents(root)
    tools=rows[ARBITER]["tools_sha256"]
    must(tools==rows[MONITOR]["tools_sha256"]==rows[LOWER]["tools_sha256"],"different verifier families")
    for name,pin in tools.items():
        must(digest(verus.parent/name)==pin,"different verifier "+name)
    entry=stage(work,root)
    flags=[verus,"--crate-type","lib","--crate-name","application_scheduler","--edition","2021",
           "--triggers-mode","silent","--num-threads","1","--out-dir",work]
    code,log=run([*flags,"--no-cheating",entry],work)
    must(not code and "partial verification" not in log and "verification results:: 360 verified, 0 errors" in log,log)
    profiles=host(root,rows,work,entry,verus,rustc)
    controls=negative(entry,flags,work)
    files=[p for p in HERE.iterdir() if p.suffix in (".md",".py",".rs")]
    return {"source_revision":"3ad20a2e71631f7fbcdd247ba298372bd9afaf69","parents_sha256":PINS,
            "inputs_sha256":{"proof/queued-native-access/"+p.name:digest(p) for p in files},
            "staged_sha256":{p.name:digest(p) for p in entry.parent.glob("*.rs")},
            "native_client_sha256":rows[NATIVE]["client_sha256"],"certificate_sha256":rows[NATIVE]["certificate_sha256"],
            "tools_sha256":tools,"game_sha256":rows[ARBITER]["game_sha256"],"charged_ports":rows[ARBITER]["charged_ports"],
            "strict_including_dependencies":360,"semantic_controls":controls,"profiles":profiles,
            "quiet_suffix_vectors":{"starting_prefixes":[0,11,24,30,36,45],"stuttering_public_messages":4,
                                    "new_game_calls":0,"retry_all_unserved_returns":True},
            "theorems":["Queue::feed","Queue::work","Queue::outstanding","Worker::wire","application_step","classified","prefix","silence"],
            "scope":{"alphabet":"ordered selected-owner Snow encrypt/decrypt issue/return on the successfully matched public prefix",
                     "public_slots":2,"backend_workers":1,"cut_lengths":[24,30,36,45],
                     "closed_application_work":"actual charged session and port with Application(true) and positive Ciphertext/Receipt",
                     "native_observation_source":"previously recorded selected two-client public words",
                     "fixture_crypto":"pre-enrolled public positive fixture frames and reply table",
                     "native_operand_or_result_identification_from_access_word":False,
                     "exact_native_internal_backend_order":None,"full_game_law":None,"production_probability":None}}

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root",type=Path,default=ROOT)
    parser.add_argument("--work",type=Path)
    parser.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    parser.add_argument("--rustc",default="rustc")
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    if not args.verus: parser.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="queued-access-") as temp:
        work=(args.work or Path(temp)).resolve()
        work.mkdir(parents=True,exist_ok=True)
        receipt=check(args.source_root.resolve(),work,args.verus.resolve(),args.rustc)
    out=json.dumps(receipt,sort_keys=True,indent=2)+"\n"
    if args.check:
        must(out==(HERE/"evidence.json").read_text(),"different queued access receipt")
        print("Matched queued-native-access evidence")
    else:
        print(out,end="")
