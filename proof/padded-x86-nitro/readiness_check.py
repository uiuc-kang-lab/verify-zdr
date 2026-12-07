"""Verify ordered readiness observations against the stopped reader and replay both traces."""
import argparse
import json
import os
from pathlib import Path
import re
import select
import subprocess
import tempfile

import input_session
import replay_session as session

HERE = session.HERE
PARENT = HERE.parent/"stopped-committed-reader/observer.rs"
RUNNER = """
fn main() {
    let args:Vec<String> = std::env::args().collect();
    let choice=predict(args[1]=="closed",args[2].parse().unwrap(),args[3].parse().unwrap());
    match choice {
        Guess::Byte(b)=>println!("{b:02x}"),
        Guess::Eof=>println!("EOF"),
        Guess::Wait=>println!("unresolved"),
    }
}
"""


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def formal(work):
    defs=PARENT.read_text().split("verus! {",1)[1].split("pub struct Row {",1)[0]
    source=(HERE/"readiness.rs").read_text()
    path=work/"readiness.rs"
    exe=work/"predict"
    def run(article):
        path.write_text("use vstd::prelude::*;\nverus! {"+defs+article+"}\n"+RUNNER)
        return subprocess.run([os.environ["ZDR_VERUS"],"--compile","--no-cheating","--num-threads","1",
                               "--triggers-mode","silent","-o",exe,path],capture_output=True,text=True,cwd=work)
    mutations={
        "ignore_queued_bytes":("if queued>0 {Guess::Byte(public_byte)} else if fin_seen {Guess::Eof} else {Guess::Wait}\n}",
                               "if fin_seen {Guess::Eof} else {Guess::Wait}\n}"),
        "read_after_other_consumer":("a.used==b.used && a.pending==b.pending","a.pending==b.pending"),
        "ignore_late_close":("(p.read.shut || p.read.used<p.read.sent.len())","p.read.used<p.read.sent.len()"),
        "ignore_late_data":("(p.read.shut || p.read.used<p.read.sent.len())","p.read.shut"),
        "permit_post_fin_arrival":("a.shut ==> b.shut && a.sent==b.sent","a.shut ==> b.shut"),
        "report_eof_for_open_empty":("result(l)==ResultAtCut::WouldBlock && result(e)==ResultAtCut::Eof",
                                     "result(l)==ResultAtCut::Eof && result(e)==ResultAtCut::Eof"),
    }
    for name,(before,after) in mutations.items():
        check(source.count(before)==1,name)
        fail=run(source.replace(before,after))
        check(fail.returncode!=0 and re.search("postcondition not satisfied|assertion failed|precondition not satisfied",
                                               fail.stderr),name)
    result=run(source)
    check(result.returncode==0,result.stderr)
    count=int(re.search(r"(\d+) verified, 0 errors",result.stdout)[1])
    return exe, dict(verified=count,rejected=sorted(mutations))


def samples(archive, exe, expected):
    rows=json.loads((archive/"readiness.json").read_bytes())
    check(len(rows)==2,"probe count")
    previous=0
    decisions=[]
    for row in rows:
        times=[row[k] for k in ("start","polled","counted","finished")]
        check(all(type(x) is int for x in times) and [previous,*times]==sorted([previous,*times]),"sample order")
        previous=times[-1]
        mask=row["poll_mask"]
        queued=row["queued"]
        check(type(mask) is int and mask>=0 and mask & ~(select.POLLIN|select.POLLRDHUP)==0
              and type(queued) is int and queued>=0,"unexpected socket state")
        outcome=subprocess.check_output([exe,"closed" if mask&select.POLLRDHUP else "open",str(queued),"0"],text=True).strip()
        check(outcome=="unresolved" or outcome==row["peek"],"different one-byte peek")
        decisions.append(outcome)
    check(rows[0]["poll_mask"]==rows[0]["queued"]==0 and rows[0]["peek"]=="EAGAIN"
          and decisions==["unresolved",expected],"different decision coverage")
    return dict(decisions=decisions,observed=[r["peek"] for r in rows],queue_counts=[r["queued"] for r in rows])


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("verifier",type=Path)
    cli.add_argument("pin")
    args=cli.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        exe,theorem=formal(work)
        extractor=session.observer(work)
        yes,no=[HERE/("readiness-"+s) for s in ("accepted","invalid-utf8")]
        positive=session.replay(work,args.verifier,args.pin,extractor,yes)
        negative=input_session.refusal(work,"invalid-utf8",args.verifier,args.pin,extractor,no)
        keys=[session.modules.launch_key(x["module_id"],True) for x in (positive,negative)]
        check(keys[0][0]==keys[1][0] and keys[0][1]!=keys[1][1],"different host or repeated launch")
        frames=session.returns.frames((yes/"public-frames.bin").read_bytes())
        check(frames[4]["wire_hex"].startswith("00004025") and
              session.sha(bytes.fromhex(frames[0]["wire_hex"])[4:])!=negative["challenge_sha256"],"frame identity")
        proof=[(p.name,session.sha(p.read_bytes())) for p in
               (PARENT,Path(__file__),HERE/"readiness_capture.py",HERE/"readiness.rs",HERE/"input_session.py")]
        print(json.dumps(dict(theorem=theorem,sources=dict(proof),accepted=positive,refused=negative,
                              probes=[samples(yes,exe,"00"),samples(no,exe,"EOF")]),sort_keys=True,indent=2))


if __name__=="__main__":
    main()
