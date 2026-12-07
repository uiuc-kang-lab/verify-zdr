#!/usr/bin/env python3
"""Replay the governed scheduler's terminal owner and pending flight proofs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from lifetime_stage import HERE, PARENT, PIN, check_pin, digest, stage

RUNTIME = ("104 partial EOF cuts; 104 rejected early dispatches; 104 foreign responder flights and "
           "finishes; 2 ready flights survived the stop probe")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def execute(args, work):
    p = subprocess.run(args,cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=380)
    return p.returncode,p.stdout


def passed(args, work):
    code, log = execute(args,work)
    require(code == 0,log)
    return log


def statement(entry, name, start=None):
    text = entry.read_text()
    offset = text.index(start) if start else 0
    hits = list(re.finditer(r"^    (?:pub )?fn " + name + r"\b",text[offset:],re.M))
    require(len(hits) == 1, "ambiguous control " + name)
    begin = hits[0].start() + offset
    end = text.index("\n    }",begin) + 6
    return text,begin,end


# All altered sources are temporary. Each failing contract must belong to the
# designated method. Compiler errors, timeouts and unknown solver results fail the replay.
MUTATIONS = {
    "ignore_server_EOF": ("interrupt_flight","if eof { first::Transfer::Stopped }",
                          "if eof { first::Transfer::Interrupted }"),
    "ignore_client_EOF": ("interrupt_flight","if eof {Transfer::Stopped}","if eof {Transfer::Interrupted}"),
    "treat_retry_as_client_EOF": ("interrupt_flight","else {Transfer::Interrupted}","else {Transfer::Stopped}"),
    "forbid_even_foreign_calls": ("isolated_step","may_append(old(self).ledger()",
                                "final(self).ledger()==old(self).ledger(),\n            may_append(old(self).ledger()"),
    "erase_genuine_prior_calls": ("isolation_over_schedule","excluded_suffix(old(self).ledger(),final(self).ledger()",
                                "excluded_suffix(Seq::empty(),final(self).ledger()"),
    "process_EOF_when_quota_stopped": ("tick","out.is_some() ==> final(self).machine().handshake_operation(",
                                     "final(self).machine().handshake_operation("),
}


def controls(entry, work, flags):
    results = {}
    for name,(fn,old,new) in MUTATIONS.items():
        source,lo,hi = statement(entry,fn)
        original = source[lo:hi]
        require(original.count(old) == 1,"changed control anchor: " + name)
        edited = original.replace(old,new)
        entry.write_text(source[:lo] + edited + source[hi:])
        try:
            code, log = execute([*flags,entry],work)
        finally:
            entry.write_text(source)
        line = source.count("\n",0,lo)+1
        errors = re.findall(r"^error: (postcondition not satisfied|assertion failed)\n\s*--> "
                            r"[^\n]*application_scheduler\.rs:(\d+):\d+",log,re.M)
        matches = sorted({kind for kind,number in errors if line <= int(number) <= line+edited.count("\n")})
        require(code != 0 and matches and re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
                and not re.search(r"error\[E\d+\]|timed out|timeout|resource limit|partial verification",log,re.I),
                name + " did not fail at the intended assertion\n" + log)
        results[name] = {"method":fn,"diagnostics":matches}
    return results


def original_body_check(entry, original):
    # Postconditions inserted by lifetime_stage.post precede the existing body.
    # Compare every retained body byte, including the proof blocks in the parent.
    def bodies(text):
        methods = list(re.finditer(r"^    (?:pub )?fn \w+[^(]*\(",text,re.M))
        found = []
        for n,m in enumerate(methods):
            # Every original method in the three changed modules has a four-space body opener.
            tail = text[m.start():methods[n+1].start() if n+1 < len(methods) else len(text)]
            body = re.search(r"^    \{",tail,re.M)
            if not body:  # Trait declarations end with a semicolon.
                continue
            # A few short bodies close on their opening line.
            level = 0
            pos = body.start()
            for i in range(tail.index("{",pos),len(tail)):
                level += (tail[i] == "{") - (tail[i] == "}")
                if level == 0:
                    found.append(tail[pos:i+1])
                    break
        return found
    counts = {}
    for file in ("application_scheduler.rs","application_lane.rs","flight_sessions.rs"):
        src = entry.with_name(file).read_text()
        if file == entry.name:
            suffix = "\n" + (HERE/"isolation.rs").read_text()
            require(src.endswith(suffix),"changed attachment")
            src=src[:-len(suffix)]
        b = bodies(original[file])
        require(b == bodies(src), "changed original procedure body in " + file)
        counts[file]=len(b)
    return counts


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources",type=Path,default=HERE.parents[1])
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    if not args.verus: parser.error("source scripts/env.sh or pass --verus")
    root=args.sources.resolve()
    verus=args.verus.resolve()
    check_pin(root/PARENT,PIN)
    parent=json.loads((root/PARENT).read_bytes())
    for name,pin in parent["tools_sha256"].items(): check_pin(verus.parent/name,pin)
    with tempfile.TemporaryDirectory() as td:
        work=Path(td)
        # The predecessor validates everything needed to reconstruct this exact one-crate source.
        entry,original=stage(root,work/"crate",keep_original=True)
        bodies=original_body_check(entry,original)
        flags=[verus,"--crate-type","lib","--num-threads","1","--triggers-mode","silent","--no-cheating","--rlimit","60"]
        log=passed([*flags,entry],work)
        m=re.search(r"^verification results:: (\d+) verified, 0 errors$",log,re.M)
        require(m and "partial verification" not in log,log)
        count=int(m[1])
        require(count > parent["strict_including_dependencies"],"no additional verified obligations")
        rust=passed(["rustc","-vV"],work).strip()
        require(rust==parent["rustc"].strip(),"wrong pinned Rust compiler")
        from query_resources import underlying
        require(underlying()["game_sha256"]==parent["game_sha256"],"different actual packet game")
        sys.path.insert(0,str(root/"proof/overlapping-packet-arbiter"))
        import archive
        archive.render(root,work/"archive_inputs.rs")
        shutil.copyfile(HERE/"vectors.rs",work/"vectors.rs")
        deps=["--edition=2021","-L",f"dependency={verus.parent}"]
        passed(["rustc",*deps,"--crate-name","application_scheduler","--crate-type","rlib",
                "--extern",f"vstd={verus.parent}/libvstd.rlib","--out-dir",work,entry],work)
        passed(["rustc",*deps,"--extern",f"application_scheduler={work}/libapplication_scheduler.rlib",
                "-o",work/"vectors",work/"vectors.rs"],work)
        require(passed([work/"vectors"],work).strip()==RUNTIME,"fixture observations")
        negatives=controls(entry,work,flags)
        report={
            "schema":"partial-session-cancellation-v1","parents_sha256":{PARENT:PIN},
            "inputs_sha256":{"proof/partial-session-cancellation/"+n:digest(HERE/n)
                             for n in ["README.md","check.py","isolation.rs","lifetime_stage.py","vectors.rs"]},
            "tools_sha256":parent["tools_sha256"],"game_sha256":parent["game_sha256"],"rustc":rust,
            "strict_verus":count,"staged_sha256":{n:digest(entry.with_name(n)) for n in parent["staged_sha256"]},
            "preserved_original_method_bodies":bodies,
            "theorems":["Scheduler::interrupt_flight","Scheduler::isolated_step","Scheduler::isolation_over_schedule",
                        "Scheduler::perform_observed_entered","Quota::tick","Worker::execute"],
            "semantic_controls":negatives,
            "runtime":{"frame_bytes":52,"server_first_prefixes":52,"client_second_prefixes":52,
                       "premature_dispatches_without_call":104,"completed_frame_controls":2,
                       "foreign_responder_flights":104,"foreign_initiator_finishes":104,
                       "new_stopped_owner_calls":0,"fixture":RUNTIME},
            "scope":{"address":"side and initiator attempt or responder context","arbitrary_finite_suffix":True,
                     "retains_prior_game_calls":True,"quota_requires_served_operation":True,
                     "cancellation":"terminal stopped transfer on an incomplete inbound handshake frame",
                     "interrupted_transfer":"retryable; pending read remains","production_probability":None,
                     "physical_socket_or_process_cleanup":None},
        }
    encoded=(json.dumps(report,sort_keys=True,indent=2)+"\n").encode()
    if args.check:
        require(encoded==(HERE/"evidence.json").read_bytes(),"different frozen evidence")
        print("Verified partial handshake cancellation "+hashlib.sha256(encoded).hexdigest())
    else:
        sys.stdout.buffer.write(encoded)


if __name__=="__main__":
    main()
