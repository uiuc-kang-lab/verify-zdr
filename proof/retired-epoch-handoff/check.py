#!/usr/bin/env python3
"""Check the all-frame stopped handoff theorem, its compiled census and parent identities."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
CANCEL = "proof/cancelled-worker-lifetime/evidence.json"
EXIT = "proof/guest-worker-exit-mm/evidence.json"
PTE = "proof/guest-worker-present-pte/evidence.json"
RELEASE = "proof/guest-worker-page-release/evidence.json"
CLEAR = "proof/guest-worker-anonymous-pte/evidence.json"
ALIAS = "proof/retired-frame-translations/evidence.json"
PARENTS = {
    CANCEL: "999d72c3d740efb7b75e69ed881d4380b01b85f7bb13b51c64c8c130399dbab1",
    EXIT: "486504612744cd1441451ba01b48ecb4ac4834a3531d25c90e16c3682030acb9",
    PTE: "8404c15f4dec467b0a7b577015cb83a7966d23de79b0a3cdd6b246832647c68d",
    RELEASE: "84e56c7fad081a7f36626f669d85c475c97aa9618fce2548498c84a350d54c54",
    CLEAR: "ede10d97e60679ce7ce24672d15a4fa04dfdd6ea70bf1f1abe593d5f661b5a98",
    ALIAS: "8b1aada3323ee754a9b4596941acc59d3f8b714d8b23c04c15bc9f21ba4631a1",
}
FLAGS = ["--no-cheating", "--num-threads", "1", "--edition", "2021", "--rlimit", "30",
         "--triggers-mode", "silent"]

# Change the actual executable checker or the joint authorization predicate. Each
# mutant must give an independently detected semantic error in its named theorem.
CONTROLS = [
    ("omit_partial_last_page", "ledger", "rows.len() as u64 != last - first + 1",
     "rows.len() as u64 != last - first", "check"),
    ("credit_surviving_reference", "ledger", "last.kind == Kind::FinalReference && last.epoch == epoch && last.frame == r.frame\n         ",
     "(last.kind == Kind::SurvivingReference || last.kind == Kind::FinalReference) && last.epoch == epoch && last.frame == r.frame\n         ", "check_row"),
    ("credit_clear_entry", "ledger", "clear.kind == Kind::ClearReturned && clear.epoch",
     "(clear.kind == Kind::ClearReturned || clear.kind == Kind::BeginClear) && clear.epoch", "check_row"),
    ("accept_different_pfn", "ledger", "clear.frame == r.frame\n         ", "true\n         ", "check_row"),
    ("allow_same_va_to_hide_another_retired_frame", "ledger",
     "(e.kind == Kind::Remove && e.epoch == epoch && e.page == page && e.frame != r.frame) ||",
     "false ||", "check_row"),
    ("accept_wrong_lease", "ledger", "clear.lease == alloc.lease && clear.recipient",
     "true && clear.recipient", "check_row"),
    ("ignore_unknown_suffix", "ledger", "if e.kind == Kind::Unknown ||", "if false ||", "check_row"),
    ("ignore_foreign_rewrite", "ledger", "|| (r.clear < i && e.kind == Kind::Write)",
     "|| (r.clear < i && e.kind == Kind::Write && e.epoch == epoch)", "check_row"),
    ("watch_only_first_alias", "alias", "Set::<nat>::range(0, 134217728)", "Set::<nat>::range(0, 1)", "release_at_cut"),
    ("release_without_external_access_conditions", "alias",
     "&& p.architecture_and_ordering_hold && p.other_vmid_privileged_and_dma_access_controlled",
     "&& p.architecture_and_ordering_hold", "authority_requires_platform"),
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(flag, error):
    if not flag:
        raise ValueError(error)


def get_inputs(root, verus):
    items = {}
    for name, pin in PARENTS.items():
        require(digest(root/name) == pin, "different predecessor " + name)
        items[name] = json.loads((root/name).read_bytes())
    released = items[RELEASE]
    kernel = released["kernel_sha256"]
    for name in (EXIT, PTE, CLEAR, ALIAS):
        require(items[name]["kernel_sha256"] == kernel, "different guest")
    require(released["parents_sha256"][CLEAR] == PARENTS[CLEAR] and
            released["parents_sha256"][PTE] == PARENTS[PTE] and
            items[EXIT]["parents_sha256"][CANCEL] == PARENTS[CANCEL] and
            items[ALIAS]["parents_sha256"][PTE] == PARENTS[PTE], "different parent edge")
    scope = released["scope"]
    clear_scope = items[CLEAR]["scope"]
    require(scope["frame_bytes"] == clear_scope["dc_zva_coverage_bytes"] == 4096 and
            scope["gather_count_at_checked_release"] == 1 and
            scope["held_reference_blocks_allocator_release"] and
            scope["next_anonymous_clear_receives_same_pfn"] and
            scope["reached_matching_allocation_returns_original_pfn"] and not scope["observed_reallocation"] and
            clear_scope["published_frame_matches_cleared_frame"] and clear_scope["requires_architectural_zva_effect"]
            and not clear_scope["safe_reuse_proved"], "different clear or allocation scope")
    profiles = released["profiles"]
    require(set(profiles) == {"original", "framed"}, "different service profiles")
    for label, row in profiles.items():
        cancelled = items[CANCEL]["profiles"][label]
        interval = row["retired_interval_relative_to_close_sp"]
        require(all(row == items[k]["profiles"][label] for k in (EXIT, PTE, CLEAR))
                and interval == cancelled["retired_snapshot"]["half_open_interval"] == [-11016,-2848]
                and cancelled["retired_snapshot"]["preserved_bytes"] == 8168
                and all(c["exit_syscall"] == row["exit_syscall"] == [94,0] for c in cancelled["cases"])
                and row["service_sha256"] == cancelled["elf_sha256"], "different cancellation/stack identity")
    tools = {name:digest(verus.parent/name) for name in items[ALIAS]["tools_sha256"]}
    require(tools == items[ALIAS]["tools_sha256"], "different pinned Verus toolchain")
    source = (root/ALIAS).parent/"translations.rs"
    require(digest(source) == items[ALIAS]["article_sha256"]["translations.rs"], "different translation theorem")
    return profiles, kernel, tools, source


def execute(command, work):
    return subprocess.run(command, cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def replay(root, verus):
    profiles, kernel, tools, parent = get_inputs(root, verus)
    vectors = {}
    with tempfile.TemporaryDirectory(prefix="retired-epoch-") as tmp:
        work = Path(tmp)
        (work/"translations.rs").write_bytes(parent.read_bytes())
        for name in ("ledger.rs", "alias.rs", "vectors.rs"):
            (work/name).write_bytes((HERE/name).read_bytes())
        (work/"main.rs").write_text("pub mod translations; pub mod ledger; pub mod alias; "
                                    "mod vectors; fn main() {vectors::exercise();}\n")
        pos = execute([verus, *FLAGS, "--compile", "main.rs", "-o", "example"], work)
        count = re.search(r"verification results:: (\d+) verified, 0 errors", pos.stdout)
        require(not pos.returncode and count and int(count[1]) >= 24, "positive failed\n"+pos.stdout)
        for label, row in profiles.items():
            bounds = row["retired_interval_relative_to_close_sp"]
            epoch = int(row["service_sha256"][:12], 16)
            args = list(map(str, (epoch,-bounds[0],-bounds[1],4096)))
            run = execute([work/"example",*args],work)
            require(not run.returncode, "erased ledger failed\n"+run.stdout)
            ns = list(map(int,run.stdout.split()))
            require(len(ns)==6 and ns[0]==768 and ns[1]==9202 and ns[2]==13824 and ns[3:5]==[2,254]
                    and min(ns[3:])>0,"vacuous ledger results "+str(ns))
            vectors[label] = dict(zip(("accepted","stopped_before_completion","rejected_variations",
                                      "two_page_alignments","three_page_alignments","minimum_edge_bytes"), ns, strict=True))
        for label, module, before, after, target in CONTROLS:
            file = work/(module+".rs")
            body = file.read_text()
            require(body.count(before)==1, "stale mutation "+label)
            file.write_text(body.replace(before,after))
            try:
                neg = execute([verus,*FLAGS,"main.rs"],work)
                require(neg.returncode and "verification results::" in neg.stdout and
                        any(reason in neg.stdout for reason in ("assertion failed","postcondition not satisfied",
                                                               "precondition not satisfied","invariant not satisfied"))
                        and "resource limit" not in neg.stdout, "unrelated control "+label+"\n"+neg.stdout)
            finally:
                file.write_text(body)
    return {
        "schema":"retired-epoch-handoff-v1", "kernel_sha256":kernel, "profiles":profiles,
        "parents_sha256":PARENTS, "tools_sha256":tools,
        "article_sha256":{p:digest(HERE/p) for p in ("ledger.rs","alias.rs","vectors.rs","check.py")},
        "translation_module_sha256":digest(parent), "verified":int(count[1]),
        "negative_controls":[row[0] for row in CONTROLS], "vectors":vectors,
        "scope":{"candidate":"ledger::check","theorem":"alias::release_at_cut",
                 "hold_theorem":"ledger::hold_without_clear","witness":"alias::parked_witness",
                 "retired_bytes":8168,"page_bytes":4096,"number_of_va_pages":[2,3],"user_va_bits":39,
                 "checks_each_byte_and_stopped_prefix":True,"duplicate_pfns_share_clear":True,
                 "requires_actual_milestones_and_complete_inventory":True,"requires_all_alias_model_premises":True,
                 "requires_separate_other_vmid_privileged_and_dma_custody":True,
                 "requires_separate_other_epoch_material_disposition":True,
                 "arch_alias_horizon":"after removal supplying the singleton batch until pre-handoff cut",
                 "observed_cancellation_or_reallocation":False,"deployment_safe_reassignment":False,
                 "physical_erasure":False}
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources",type=Path,default=HERE.parents[1])
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--out",type=Path)
    args = parser.parse_args()
    if not args.verus:
        parser.error("--verus or ZDR_VERUS is required")
    receipt = json.dumps(replay(args.sources.resolve(), args.verus.resolve()),indent=2,sort_keys=True)+"\n"
    if args.out:
        args.out.write_text(receipt)
    else:
        require(receipt==(HERE/"evidence.json").read_text(),"different frozen receipt")


if __name__ == "__main__":
    main()
