#!/usr/bin/env python3
"""Replay the interleaved physical-frame custody theorem and its two-profile examples."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
HANDOFF = "proof/retired-epoch-handoff/evidence.json"
TRANSLATIONS = "proof/retired-frame-translations/evidence.json"
PARENTS = {
    HANDOFF: "a925fefa107ec93ab10005f674edfb643c6863f1e0a0b29c2f598474b4203430",
    TRANSLATIONS: "8b1aada3323ee754a9b4596941acc59d3f8b714d8b23c04c15bc9f21ba4631a1",
}
FLAGS = ["--crate-type", "bin", "--no-cheating", "--num-threads", "1", "--edition", "2021",
         "--rlimit", "30", "--triggers-mode", "silent"]
ARTICLES = ("book.rs", "replay.rs", "guard.rs", "vectors.rs", "check.py")
CONTROLS = [
    ("transfer_despite_foreign_pin", "book.rs", "&& foreign_clear(b,id,rs)", "&& true"),
    ("revive_retired_epoch_identifier", "book.rs", "!b.epochs.contains_key(id) && 11016",
     "!active(b,id) && 11016"),
    ("retain_old_owner_on_handoff", "book.rs", "Cell {owner:to,generation:Some(selected(rs,f).allocation as nat)}",
     "Cell {owner:old.owner,generation:Some(selected(rs,f).allocation as nat)}"),
    ("record_clear_as_allocation_generation", "book.rs", "Some(selected(rs,f).allocation as nat)",
     "Some(selected(rs,f).clear as nat)"),
    ("allow_admission_by_another_principal", "book.rs", "b.cells.contains_key(f) && b.cells[f].owner == owner",
     "b.cells.contains_key(f) && true"),
    ("miss_intermediate_generation_before_source", "book.rs", "opened <= i < r.source && i < tape.len()",
     "opened <= i < r.removed && i < tape.len()"),
    ("fail_to_consume_granted_epoch", "book.rs", "insert(id,Epoch{retired:true,..b.epochs[id]})",
     "insert(id,Epoch{retired:false,..b.epochs[id]})"),
    ("ignore_foreign_worker_in_executable_guard", "replay.rs", "if ps[i].epoch!=id {",
     "if ps[i].epoch==id {"),
    ("certify_earlier_cut_using_future", "replay.rs", "let prefix=&xs[..cut];", "let prefix=xs;"),
    ("accept_previous_allocation_to_wrong_owner", "guard.rs",
     "xs[g].recipient!=owner {return false;}", "false {return false;}"),
]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def command(args, cwd):
    return subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def check(root, verus):
    parents = {}
    for name, pin in PARENTS.items():
        require(sha(root / name) == pin, "different parent " + name)
        parents[name] = json.loads((root / name).read_bytes())
    old, arch = parents[HANDOFF], parents[TRANSLATIONS]
    require(old["parents_sha256"][TRANSLATIONS] == PARENTS[TRANSLATIONS]
            and old["kernel_sha256"] == arch["kernel_sha256"] and old["scope"]["number_of_va_pages"] == [2,3]
            and old["scope"]["user_va_bits"] == 39 and old["scope"]["duplicate_pfns_share_clear"]
            and not old["scope"]["deployment_safe_reassignment"] and not old["scope"]["physical_erasure"]
            and arch["scope"]["theorem"] == "all_cpus_after_stop", "different stopped handoff scope")
    tools = {name: sha(verus.parent / name) for name in old["tools_sha256"]}
    require(tools == old["tools_sha256"] == arch["tools_sha256"], "different pinned verifier")
    source_pins = {}
    for parent, names in ((HANDOFF, ("ledger.rs", "alias.rs")), (TRANSLATIONS, ("translations.rs",))):
        for name in names:
            path = str(Path(parent).parent / name)
            source_pins[path] = parents[parent]["article_sha256"][name]
            require(sha(root / path) == source_pins[path], "different proof module " + path)
    examples = {}
    with tempfile.TemporaryDirectory(prefix="interleaved-epochs-") as tmp:
        work = Path(tmp)
        for path in source_pins:
            (work / Path(path).name).write_bytes((root / path).read_bytes())
        for name in ARTICLES[:-1]:
            (work/name).write_bytes((HERE/name).read_bytes())
        (work/"main.rs").write_text("pub mod translations; pub mod ledger; pub mod alias; pub mod book; "
                                    "pub mod replay; pub mod guard; mod vectors; fn main(){vectors::exercise();}\n")
        pos = command([verus, *FLAGS, "--compile", "main.rs", "-o", "example"], work)
        count = re.search(r"verification results:: (\d+) verified, 0 errors", pos.stdout)
        require(not pos.returncode and count and int(count[1]) >= 50, "positive proof failed\n"+pos.stdout)
        for label, row in old["profiles"].items():
            lo, hi = row["retired_interval_relative_to_close_sp"]
            epoch = int(row["service_sha256"][:12],16)
            args = list(map(str,(epoch,old["scope"]["page_bytes"],-lo,-hi)))
            test = command([work/"example",*args],work)
            require(not test.returncode, "compiled custody example failed\n"+test.stdout)
            values = list(map(int,test.stdout.split()))
            require(len(values)==5 and values[0]==1536 and values[1]>6000
                    and values[2:]==[512,512,3584], "vacuous custody examples "+str(values))
            examples[label] = dict(zip(("accepted_epoch_guards","foreign_pin_or_stopped_cut_rejected",
                "old_native_grant_stale_on_later_tape","successive_generations_same_numeric_lease",
                "rejected_identity_or_claim_variations"),values,strict=True))
        for label,name,before,after in CONTROLS:
            path=work/name
            body=path.read_text()
            require(body.count(before)==1, "stale mutation "+label)
            path.write_text(body.replace(before,after))
            try:
                neg=command([verus,*FLAGS,"main.rs"],work)
                require(neg.returncode and "verification results::" in neg.stdout
                        and any(s in neg.stdout for s in ("assertion failed","postcondition not satisfied",
                                "precondition not satisfied","invariant not satisfied"))
                        and "resource limit" not in neg.stdout, "unrelated mutation "+label+"\n"+neg.stdout)
            finally:
                path.write_text(body)
    return {
        "schema":"interleaved-epoch-custody-v1", "kernel_sha256":old["kernel_sha256"], "profiles":old["profiles"],
        "parents_sha256":PARENTS,"parent_modules_sha256":source_pins,"tools_sha256":tools,
        "article_sha256":{name:sha(HERE/name) for name in ARTICLES}, "verified":int(count[1]),
        "negative_controls":[c[0] for c in CONTROLS],"vectors":examples,
        "scope":{
            "state_machine":"book::step","arbitrary_stops":"book::every_prefix","per_byte":"book::transfer_byte",
            "generation_lineage":"book::exact_incarnation","non_replay":"book::cannot_replay",
            "generation_monotonicity":"book::monotone","subsequent_principal":"book::next_owner",
            "temporal_exclusion":"replay::timed_exclusion","executable_guard":"guard::check",
            "snapshot_correspondence":"guard::corresponds","two_cpu_existence":"guard::quiet_witness",
            "complete_active_workers_and_frames_required":True,
            "owner_and_generation_from_enrollment":True,"generation_is_common_allocation_position":True,
            "foreign_live_epoch_blocks_shared_pfn":True,"failed_operations_preserve_book":True,
            "whole_original_interval_qualified":True,"pre_handoff_stage1_horizon_only":True,
            "requires_faithful_cuts_and_external_custody":True,"requires_other_private_material_disposition":True,
            "joint_disposal_of_concurrently_shared_frame":False,"eventual_disposition":False,
            "deployed_worker_history_observed":False,"safe_deployment_reassignment":False,"physical_erasure":False,
        }
    }


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources",type=Path,default=HERE.parents[1])
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--out",type=Path)
    args=parser.parse_args()
    if not args.verus:
        parser.error("supply --verus or ZDR_VERUS")
    receipt=json.dumps(check(args.sources.resolve(),args.verus.resolve()),indent=2,sort_keys=True)+"\n"
    if args.out:
        args.out.write_text(receipt)
    else:
        require(receipt==(HERE/"evidence.json").read_text(),"different frozen receipt")


if __name__=="__main__":
    main()
