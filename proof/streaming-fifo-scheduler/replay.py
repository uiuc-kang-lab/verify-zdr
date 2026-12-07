"""Verify the streaming FIFO controller at the original packet arbiter."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from fifo_stage import HERE, PARENT, PARENT_SHA, digest, pin, stage

# Each mutation changes executable behavior or the advertised progress guarantee.
MUTANTS = (
    ("ignore_window_seed", "Heads::next", "let width = 1 + (seed % 2) as usize;", "let width = 1;"),
    ("reenter_blocked_worker", "Heads::next", "if !self.working && self.stored < self.released && self.stored - self.delivered < width {",
        "if self.stored < self.released && self.stored - self.delivered < width {"),
    ("deliver_newest_first", "Heads::next", "Choice::Deliver(self.delivered)\n        } else {", "Choice::Deliver(self.stored)\n        } else {"),
    ("store_wrong_job", "Heads::follow", "Mark::Store(i) if self.working && i==self.stored =>",
        "Mark::Store(i) if self.working && i==self.delivered =>"),
    ("revive_rejected_history", "Cursor::observe", "self.state=h.follow(self.seed,event);\n        }",
        "self.state=h.follow(self.seed,event);\n        } else { self.state=Cursor::new(self.seed).state; }"),
    ("miss_release_in_cache", "FifoBoard::release", "self.cursor.observe(Mark::Release(i,who));",
        "self.cursor.observe(Mark::Select(i));"),
    ("fabricate_quota_stop_reply", "FifoBoard::advance", "Movement::Reply(i,ans)\n", "Movement::Reply(i,None)\n"),
    ("leave_worker_answer_unstored", "FifoBoard::finish", "self.board.store(ready);", "let _unused=ready;"),
    ("undercharge_new_work", "Heads::transition", "if event is Release {3int} else {-1int}",
        "if event is Release {2int} else {-1int}"),
)


def controls(work, entry, flags, capture):
    results = {}
    original = entry.read_text()
    for name, method, before, after in MUTANTS:
        # A few short expressions occur in both the spec and code. Replace only in
        # the concrete implementation beginning at this named method.
        item, fn = method.split("::")
        marker = re.search(r"^impl[^\n]*(?: |>)" + item + r"(?:<|\s*\{)", original, re.M)
        if not marker:
            raise ValueError(f"missing impl {method}")
        methods = list(re.finditer(r"^    (?:pub )?(?:proof )?fn " + fn + r"(?=[(<])", original[marker.start():], re.M))
        # FifoBoard has multiple impl blocks; choose the first occurrence after it starts.
        start = marker.start() + methods[0].start()
        end = original.index("\n    }", start) + len("\n    }")
        source = original[start:end]
        if source.count(before) != 1:
            raise ValueError(f"ambiguous control anchor {name} in {method}")
        replacement = source.replace(before,after)
        entry.write_text(original[:start]+replacement+original[end:])
        try:
            status, log = capture([*flags,entry],work,ok=False)
        finally:
            entry.write_text(original)
        lo=original.count("\n",0,start)+1
        hi=lo+replacement.count("\n")
        seen = re.findall(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|"
                          r"possible arithmetic underflow/overflow)\n\s*--> [^\n]*"
                          +re.escape(entry.name)+r":(\d+):\d+", log, re.M)
        local=sorted({message for message,line in seen if lo<=int(line)<=hi})
        if (not status or not local or "partial verification" in log or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
                or re.search(r"timed out|resource limit|timeout|error\[E",log,re.I)):
            raise ValueError(f"expected an actual semantic failure in {method} for {name}\n{log}")
        results[name]={"checked_method":method,"failed_obligations":local}
    return results


def vectors(work, root, entry, verus, rustc, capture):
    import archive
    source = archive.render(root,work/"archive_inputs.rs")
    shutil.copy((root/PARENT).parent/"vectors.rs",work/"frozen_vectors.rs")
    shutil.copy(HERE/"vectors.rs",work/"fifo_vectors.rs")
    harness=work/"harness.rs"
    harness.write_text('mod harness { include!("frozen_vectors.rs"); include!("fifo_vectors.rs"); }\n'
                       'fn main() { harness::run_fifo_vectors(); }\n')
    deps=["--edition=2021","-L",f"dependency={verus.parent}"]
    capture([rustc,*deps,"--crate-name","application_scheduler","--crate-type","rlib",
             "--extern",f"vstd={verus.parent}/libvstd.rlib","--out-dir",work,entry],work)
    capture([rustc,*deps,"--extern",f"application_scheduler={work}/libapplication_scheduler.rlib",
             "-o",work/"examples",harness],work)
    _,out=capture([work/"examples"],work)
    records=[json.loads(line) for line in out.splitlines()]
    expected=[
        {"seed":0,"turns":["serve0","reply0","serve1","reply1","serve2","refuse2","wait"]},
        {"seed":1,"turns":["serve0","serve1","reply0","serve2","reply1","refuse2","wait"]},
        {"pending":["release2","deliver0","wait"],"quota_stop":True,"wrong_handle_rejected":True},
    ]
    if records!=expected:
        raise ValueError("unexpected FIFO fixture output: "+out)
    released=[i for _,kind,i in source["public_span_events"] if kind=="last_first_write"]
    archived=[i for _,kind,i in source["public_span_events"] if kind=="read_second"]
    if released!=[1,0] or archived!=[0,1]:
        raise ValueError("different witness for the FIFO coverage boundary")
    return {"source":source,"runs":records,"fifo_reply_lanes":released,
            "archived_reply_lanes":archived,"matches_archived_delivery_order":released==archived}


def check(work,root,verus,rustc):
    work.mkdir(exist_ok=True,parents=True)
    entry=stage(root,work)
    from check_executable_observer import capture, strict
    parent=json.loads((root/PARENT).read_bytes())
    for name,h in parent["tools_sha256"].items():
        pin(verus.parent/name,h)
    _,version=capture([rustc,"-Vv"],work)
    if version.strip()!=parent["rustc"]:
        raise ValueError(f"unexpected Rust compiler {version}")
    flags=[verus,"--no-cheating","--crate-name","application_scheduler","--crate-type","lib",
           "--num-threads","1","--triggers-mode","silent","--out-dir",work]
    count=strict([*flags,entry],work)
    if count!=327:
        raise ValueError(f"expected 327 verified obligations, got {count}")
    return {
        "source_revision":"3ad20a2e71631f7fbcdd247ba298372bd9afaf69",
        "parent_sha256":{PARENT:PARENT_SHA},
        "inputs_sha256":{"proof/streaming-fifo-scheduler/"+p:digest(HERE/p) for p in
            ["README.md","fifo_stage.py","fifo.rs","controller.rs","vectors.rs","replay.py"]},
        "staged_entry_sha256":digest(entry),"strict_including_dependencies":count,
        "tools_sha256":parent["tools_sha256"],"rustc":version.strip(),
        "host_vectors":vectors(work,root,entry,verus,rustc,capture),
        "semantic_controls":controls(work,entry,flags,capture),
        "scope":"Public FIFO service and delivery on #402 management prefixes, one or two outstanding completions, one retained worker. No deployment scheduling law or native coverage probability.",
    }


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root",type=Path,default=HERE.parents[1])
    parser.add_argument("--work",type=Path)
    parser.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    parser.add_argument("--rustc",default="rustc")
    args=parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="streaming-fifo-") as tmp:
        result=check((args.work or Path(tmp)).resolve(),args.source_root.resolve(),args.verus.resolve(),args.rustc)
    print(json.dumps(result,indent=2,sort_keys=True))
