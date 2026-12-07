"""Verify adaptive stopped laws against the separately held V2 application sessions."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import check_retained as retained

HERE = Path(__file__).resolve().parent
PREVIOUS = "e6f676c310bf777831e56779c97a333d4af320d5690430fafa84e13b83b4e80e"
SAMPLER_SHA = "26848d51a685e8a13306a1c878795661906e3b75a12cd6350be4414a68e7dfd7"
MODULES = ("weighted", "round_law", "adaptive_law", "ticket_pairing", "paired_law",
           "tape_law", "class_law", "response_law", "marked_response", "calibrated",
           "stateful_host", "horizon", "returned_calibration", "disclosed_poll", "causal_proposal", "uniform_policy", "interval_policy", "prefix_horizon", "fair_word", "fair_cursor", "recorded_world",
           "public_sizing_driver", "signaled_sizing", "mixed_sizing", "lazy_sizing", "source_publication", "retained_publication", "fresh_request", "fresh_publication", "fresh_batch", "source_cipher", "four_setup")
CHILD_MODULES = {"universal_header": "returned_calibration", "interval_event": "returned_calibration",
                 "proposal_ticket": "response_law", "fair_horizon": "fair_word", "compact_cursor": "tape_law",
                 "stock_header": "interval_event"}
CONTROLS = {
    "credit_the_rejected_offer_as_a_reached_stock_read": ("original_game::game_word_trial::four_setup_law", "scheduled",
        "s==Setup::Enabled || s==Setup::Quiet", "s==Setup::Enabled || s==Setup::Quiet || s==Setup::Denied"),
    "overstate_the_single_vote_four_setup_gap": ("original_game::game_word_trial::four_setup_law", "bound",
        "65536*count as int-other as int>=63224", "65536*count as int-other as int>=63225"),
    "reuse_the_enabled_workload_setup_for_the_absent_input": ("four_setup", "execute",
        "setup:select(true,true),weight:1,value:None", "setup:select(false,false),weight:1,value:None"),
    "discard_a_batch_inputs_setup_weight": ("fresh_batch", "batch",
        "weight:entry.weight,value:result", "weight:0u64,value:result"),
    "omit_unavailable_inputs_from_failure_mass": ("original_game::game_word_trial::fresh_mass", "partition",
        "weight(rows,Case::Unavailable)+weight(rows,Case::StartStopped)", "weight(rows,Case::StartStopped)"),
    "change_the_issued_source_cipher_sequence": ("source_cipher", "respond",
        "Some(Reply::Response(0,Rc::new(ct),frame))", "Some(Reply::Response(1,Rc::new(ct),frame))"),
    "exclude_upper_endpoint_from_the_public_range_test": ("fresh_publication", "public_test",
        "return 26<=n && n<=314;", "return 26<=n && n<314;"),
    "relay_request_to_a_different_context": ("fresh_publication", "run",
        "fresh_request::grant(&mut app,ctx,Ghost(o))", "fresh_request::grant(&mut app,ctx^1,Ghost(o))"),
    "drop_last_eligible_repeated_range_word": ("original_game::game_word_trial::stock_range", "matching",
        "i<289 || 36865<=i<37154", "i<289 || 36865<=i<37153"),
    "accept_an_early_stop_before_the_scheduled_range_test": ("original_game::game_word_trial::stock_range", "conditional",
        "h.len()==rounds && rounds>0", "h.len()<=rounds && h.len()>0"),
    "misattribute_the_fresh_private_read_to_socket_one": ("fresh_request", "begin",
        "o.read.socket==0 && o.read.ordinal==0", "o.read.socket==1 && o.read.ordinal==0"),
    "prepare_another_socket_for_the_retained_publication": ("retained_publication", "recorded",
        "if !app.prepare_response(socket)", "if !app.prepare_response(socket^1)"),
    "credit_an_unaligned_raw_publication": ("original_game::game_word_trial::raw_setup", "gap",
        "&& aligned(t,initial,obs,z,e) && raw_length", "&& raw_length"),
    "attribute_publication_to_the_first_raw_entry": ("source_publication", "raw_origin",
        "before.len()<after.len(){Some(after[before.len() as int])}", "before.len()<after.len(){Some(after[0])}"),
    "overwrite_conflicting_word_free_source_key": ("original_game::game_word_trial::unit_source", "conflicts",
        "Some(t)=>records::register(t,erase(xs.last()))", "Some(t)=>Some(t.insert(erase(xs.last()).key,xs.last().result))"),
    "credit_an_extra_source_word_per_certified_setup": ("original_game::game_word_trial::unit_population", "source_gap",
        "        >=65536*yes as int", "        >=65537*yes as int"),
    "allow_an_unrecorded_positive_stock_vote": ("original_game::game_word_trial::sampled_stock", "one_setup",
        "None=>bytes.len()==0", "None=>true"),
    "credit_an_unrelated_full_header_word": ("returned_calibration::interval_event::stock_header", "thirty_two",
        "credit(rows,j,36871,65536)", "credit(rows,j,36872,65536)"),
    "overwrite_the_supplied_source_word": ("original_game::game_word_trial::source_lookup", "preserves",
        "Some(e.key.3)", "Some(0u16)"),
    "remove_source_unknown_from_signed_upper_endpoint": ("original_game::game_word_trial::two_arm_interval", "bounds",
        "source.upper() as int - comparison.yes as int", "source.yes as int - comparison.yes as int"),
    "accept_prefix_without_normalized_transition": ("original_game::game_word_trial::online_lookup", "history",
        "} else {None}", "} else {Some(h)}"),
    "accept_conflicting_normalized_transition": ("original_game::game_word_trial::cursor_bank", "registration",
        "if shape(p,draw) && s.is_some() && n.is_some(){", "if shape(p,draw) && s.is_some(){"),
    "charge_word_on_every_issued_action": ("original_game::game_word_trial::issued_bank", "issued",
        "|_,_,a:Move<A>| a matches Move::At(Action::Submit(..))", "|_,_,_:Move<A>| true"),
    "advance_preloaded_cursor_on_wire": ("original_game::game_word_trial::stored_game", "history",
        "((next.0,next.1,x.2,if reads{x.3+16}else{x.3}),p,r)",
        "((next.0,next.1,x.2,x.3+16),p,r)"),
    "erase_independent_preloaded_words": ("original_game::preloaded_trial", "same_observer",
        "initial:|x:Packed<S,J>|start(x.0,x.1)", "initial:|x:Packed<S,J>|start(x.0,Seq::empty())"),
    "restore_old_preloaded_cursor_after_call": ("original_game::preloaded_trial", "preserve_step",
        "result:(state(e.result.0),e.result.1,e.result.2)", "result:(state(e.key.0),e.result.1,e.result.2)"),
    "spend_cursor_word_during_wire_progress": ("tape_law::compact_cursor", "aligned",
        "Next::Wire(next,row)=>compact(step,next,h.push(row),k,t),",
        "Next::Wire(next,row)=>compact(step,next,h.push(row),k,if t.len()>0{t.skip(1)}else{t}),"),
    "misreport_word_exhaustion_as_observer_stop": ("tape_law::compact_cursor", "aligned",
        "Next::Draw(issue)=>if budget==0 {(s,h,End::Exhausted)}",
        "Next::Draw(issue)=>if budget==0 {(s,h,End::Stopped)}"),
    "supply_an_unused_wire_word_to_the_original_world": ("original_game::game_word_trial::compact_game", "game_history",
        "world(s,u,a,if use_word(s,u,a){Some(i as u16)}else{None})",
        "world(s,u,a,Some(i as u16))"),
    "erase_closed_reply_kind": ("original_game::recorded_trial", "round_trip",
        "app::Reply::Closed=>game::Reply::Closed,", "app::Reply::Closed=>game::Reply::Connected,"),
    "drop_unresolved_trial_weight": ("original_game::recorded_trial", "acceptance",
        "if vote(t,v,read,e).is_none(){1nat}else{0nat}", "if vote(t,v,read,e).is_none(){0nat}else{0nat}"),
    "discard_source_full_observation_discrepancy": ("original_game::game_word_trial::whole_trial", "acceptance",
        "charges(f(z),g(z),o(z),d);left+middle+right",
        "charges(f(z),g(z),o(z),d);middle+right"),
    "reuse_first_block_in_the_original_trial": ("original_game::game_word_trial", "sampled",
        "value(delivered.skip(16*i))", "value(delivered.take(16))"),
    "overlap_adjacent_fair_words": ("fair_word::fair_horizon", "next_block",
        "seq![value(s.take(16))]+words(s.skip(16),(d-1) as nat)",
        "seq![value(s.take(16))]+words(s.skip(15),(d-1) as nat)"),
    "omit_private_delivery_from_residual": ("prefix_horizon", "partition",
        "(match r.0 {None=>None,Some(read)=>Some((read.0,read.1))},r.1)",
        "(match r.0 {None=>None,Some(read)=>Some((read.0,read.1))},(r.1.0,None))"),
    "overcount_the_clipped_stock_band": ("returned_calibration::interval_event", "minimum",
        "else if h.count==3 && h.sizes()==36865 {27}", "else if h.count==3 && h.sizes()==36865 {28}"),
    "misrecord_fallback_word": ("response_law::proposal_ticket", "submit",
        "Some(word)=>Some(WeightedTicket{start,end,record,word,table:",
        "Some(word)=>Some(WeightedTicket{start,end,record,word:0u16,table:"),
    "choose_outside_the_public_interval": ("interval_policy", "decision",
        "let body=(word as u32)%(maximum+1);", "let body=(word as u32)%(maximum+2);"),
    "overstate_the_uniform_match_floor": ("returned_calibration::universal_header", "returned_header",
        "l.returned*d<=r.returned*m+64832*q*m+missing &&", "l.returned*d<=r.returned*m+64831*q*m+missing &&"),
    "repeat_first_rank": ("uniform_policy", "install",
        "tickets.push(rank);", "tickets.push(0);"),
    "skip_fresh_fallback_draw": ("causal_proposal", "submit", "let word=words.draw();", "let word=0u16;"),
    "suppress_covered_poll_submission": ("disclosed_poll", "committed_sample",
        "submit_prepared_causal(enabled,&choice)", "submit_prepared_causal(false,&choice)"),
    "undercharge_one_sided_nonpublication": ("returned_calibration", "returned_event",
        "if a>b{a}else{b}", "if a>b{b}else{a}"),
    "forget_prior_host_word": ("stateful_host", "remember_prior_word",
        "Some(row)=>((t.0,(p.returned)(mid,action,p.size(i as nat),row.0),None),Some((o,row))),",
        "Some(row)=>((t.0,mid,None),Some((o,row))),"),
    "count_unmatched_returns_as_covered": ("horizon", "bounded",
        "overlaps(rows)>=keep(d)", "rows.len()>=keep(d)"),
    "attribute_return_to_first_environment_coin": ("marked_response", "source_edge",
        "Some(r)=>((t.0,None),Some((o,r))),", "Some(r)=>((t.0,None),Some((p.opening(h,0),r))),"),
    "drop_last_histogram_count": ("calibrated", "install",
        "total+=counts[i] as u64;i+=1;", "if i+1<counts.len() {total+=counts[i] as u64;} i+=1;"),
    "omit_weighted_remainder": ("weighted", "Policy::words", "let r=WORDS%n;", "let r=0usize;"),
    "pair_unrelated_positions": ("ticket_pairing", "maximal", "Some(pair)=>pair,",
                                 "Some(_)=>(l.len()-1,r.len()-1),"),
    "credit_two_unresolved_calls": ("adaptive_law", "stopped", "_=>volume(width,k),",
                                    "(None,None)=>0nat, _=>volume(width,k),"),
    "reuse_state_after_return": ("response_law", "source_edge",
        "(Position<S,Left<H>>,Option<SourceTicket<H,S>>)| (e.0,match e.1 {",
        "(Position<S,Left<H>>,Option<SourceTicket<H,S>>)| (a,match e.1 {"),
    "forget_successor_on_fresh_tape": ("tape_law", "independent",
        "Some(row)=>run(world,step.0,h.push(row)", "Some(row)=>run(world,state,h.push(row)"),
}


def transport(work, cache, previous):
    receiver = retained.receiver
    receipt = retained.registered.authenticate(HERE / "continuity-evidence.json", previous["transport_record_sha256"])
    if cache is None:
        graph = work / "transport"
        graph.mkdir()
        measured = retained.continuity.check(graph, None)
        fields = retained.COMPILER_FIELDS
        if {k: v for k, v in measured.items() if k not in fields} != {
                k: v for k, v in receipt.items() if k not in fields}:
            raise ValueError("different transport source qualification")
        return graph
    graph = cache.resolve(strict=True)
    _, _, lower = receiver.authenticated_inputs()
    manifest = receiver.stopped.previous.manifest
    if (manifest(graph / "applications/exports", lower["dependency_closure"]) != receipt["application_exports_sha256"]
            or manifest(graph / "journals", [receiver.stopped.previous.NAME]) != receipt["journal_exports_sha256"]):
        raise ValueError("unrecognized transport compiler cache")
    return graph


def reject_control(label, work, trial_path, flags, verifier):
    module, method, before, after = CONTROLS[label]
    root = work / "main.rs"
    directory = work / trial_path if module.startswith("original_game::") else work
    source = directory / (module.split("::")[-1] + ".rs")
    original = source.read_text()
    if original.count(before) != 1:
        raise ValueError("ambiguous source change " + label)
    try:
        source.write_text(original.replace(before, after))
        status, log = verifier.checked([*flags, "--verify-only-module", module,
                                        "--verify-function", method, root], work)
    finally:
        source.write_text(original)
    # Mutating the histogram total invalidates two loop obligations.
    errors = 2 if label == "drop_last_histogram_count" else 1
    if label == "drop_last_histogram_count" and "total==prefix(counts@,i as nat)" not in log:
        raise ValueError(label + "\n" + log)
    if (status != 1 or not re.search(rf"verification results:: \d+ verified, {errors} errors?\b", log)
            or not re.search(r"error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied)", log)
            or re.search(r"resource limit|timed out|internal error|error\[E", log, re.I)
            or str(source) + ":" not in log):
        raise ValueError(label + "\n" + log)


def check_controls(work, trial_path, flags, verifier, jobs):
    if jobs == 1:
        for label in CONTROLS:
            reject_control(label, work, trial_path, flags, verifier)
        return

    # A mutation writes one Rust source. Give each invocation its own staged crate
    # and output directory. Dependency exports remain shared and read-only.
    articles = [*work.glob("*.rs"), *(work / "proof").rglob("*.rs"), *(work / "tee").rglob("*.rs")]
    output_index = flags.index("--out-dir") + 1

    def isolated(label):
        with tempfile.TemporaryDirectory(prefix="adaptive-control-") as tmp:
            directory = Path(tmp)
            for article in articles:
                destination = directory / article.relative_to(work)
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(article, destination)
            options = flags.copy()
            options[output_index] = directory
            reject_control(label, directory, trial_path, options, verifier)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(isolated, CONTROLS))


def qualify(work, cache, control_jobs=1):
    if control_jobs < 1:
        raise ValueError("control job count must be positive")
    sha = retained.registered.sha
    earlier = HERE / "retained-evidence.json"
    if sha(earlier) != PREVIOUS:
        raise ValueError("different retained application record")
    previous = json.loads(earlier.read_bytes())
    for name, digest in previous["source_sha256"].items():
        if sha(HERE / name) != digest:
            raise ValueError("changed retained application input " + name)
    graph = transport(work, cache, previous)
    sampler_dir = HERE.parent / "ideal-attestation"
    sampler_path = sampler_dir / "causal_trial_sampling_evidence.json"
    if sha(sampler_path) != SAMPLER_SHA:
        raise ValueError("different fair-bit game proof")
    sampler = json.loads(sampler_path.read_bytes())
    game_tree = sampler_dir / "causal_coin_tree.rs"
    root_dir = HERE.parents[1]
    trial_files = ("causal_trial_sampling", "causal_coin_tree", "joint_game", "joint_environment", "joint_routing")
    dependencies = [sampler_dir / (name + ".rs") for name in trial_files] + [root_dir / "tee/boundary/src/finite_oracle.rs"]
    for dependency in dependencies:
        relative = dependency.relative_to(root_dir)
        if sha(dependency) != sampler["inputs_sha256"][str(relative)]:
            raise ValueError("changed fair-bit game source " + dependency.name)
        destination = work / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(dependency, destination)
    trial_dir = work / sampler_dir.relative_to(root_dir)
    game_children = ("whole_trial", "compact_game", "stored_game", "bank_game", "cursor_bank",
                     "issued_bank", "online_lookup", "source_lookup", "unit_source", "unit_population",
                     "raw_setup", "two_arm_interval", "sampled_stock", "stock_range", "fresh_mass", "four_setup_law")
    trial_modules = ("game_word_trial", *game_children, "recorded_trial", "preloaded_trial")
    for name in trial_modules:
        shutil.copyfile(HERE / (name + ".rs"), trial_dir / (name + ".rs"))
    with (trial_dir / "game_word_trial.rs").open("a") as article:
        for name in game_children:
            article.write(f'\n#[path="{name}.rs"] pub mod {name};\n')
    with (trial_dir / "causal_trial_sampling.rs").open("a") as article:
        for name in ("game_word_trial", "recorded_trial", "preloaded_trial"):
            article.write(f'\n#[path="{name}.rs"] pub mod {name};\n')
    shutil.copyfile(game_tree, work / game_tree.name)
    helpers = [Path(__file__).resolve(), HERE / "weighted_vectors.rs.in", *(HERE / (n + ".rs") for n in trial_modules)]
    new_sources = [HERE / (n + ".rs") for n in (*MODULES, *CHILD_MODULES)] + helpers
    pins = {p.name: sha(p) for p in new_sources}
    for name in (*retained.token.MODULES, *retained.EXTENSIONS, "main", *MODULES, *CHILD_MODULES):
        shutil.copyfile(HERE / (name + ".rs"), work / (name + ".rs"))
    for child, parent in CHILD_MODULES.items():
        with (work / (parent + ".rs")).open("a") as module:
            module.write(f'\n#[path="{child}.rs"] pub mod {child};\n')
    retained.strengthen(work / "submission.rs")
    if sha(work / "submission.rs") != previous["staged_submission_sha256"]:
        raise ValueError("different augmented submission contract")
    root = work / "main.rs"
    text = root.read_text()
    if text.count("fn main() {") != 1:
        raise ValueError("different executable entry")
    root.write_text(text.replace("fn main() {", "fn main() {\n    verify_weighted_choices();\n    verify_calibrated_choices();\n    verify_uniform_choices();\n    verify_interval_choices();")
                    + "\n".join(f"pub mod {n};" for n in (*retained.EXTENSIONS, *MODULES)) + "\n"
                    + "use vstd::prelude::*;\n"
                    + "#[cfg(verus_keep_ghost)] use confined_boundary::finite_oracle::{self,Law,expectation,weight};\n"
                    + "#[cfg(verus_keep_ghost)] pub mod causal_coin_tree;\n"
                    + '#[cfg(verus_keep_ghost)] #[path="proof/ideal-attestation/causal_trial_sampling.rs"] pub mod original_game;\n'
                    + (HERE / "weighted_vectors.rs.in").read_text())
    receiver = retained.receiver
    _, profile, lower = receiver.authenticated_inputs()
    verus = receiver.handoff.route.qualified_tools(lower)
    name = "adaptive_response_law"
    flags = receiver.flags_for(verus, graph / "applications/exports", name,
                               sorted(set(profile["imported_crates"]) | {"cli_input"}), work)
    flags[flags.index("--crate-type") + 1] = "bin"
    journals = graph / "journals"
    journal = receiver.stopped.previous.NAME
    flags.extend(["-L", f"dependency={journals}", "--extern", f"{journal}={journals}/lib{journal}.rlib",
                  "--import", f"{journal}={journals}/{journal}.vir"])
    verifier = receiver.game.issued.base
    count = verifier.strict([*flags, "--no-cheating", "--compile", root], work)
    lengths = json.loads(subprocess.check_output([work / name], cwd=work, text=True, timeout=120))
    base = retained.registered.authenticate(HERE / "evidence.json", previous["token_record_sha256"])
    if lengths != base["singleton_body_lengths"]:
        raise ValueError("different selected decoder")
    check_controls(work, trial_dir.relative_to(work), flags, verifier, control_jobs)
    if pins != {p.name: sha(p) for p in new_sources}:
        raise ValueError("changed input during adaptive comparison")
    return {"retained_record_sha256": PREVIOUS, "fair_sampler_sha256": SAMPLER_SHA, "source_sha256": pins, "verified_bodies": count,
            "rejected_changes": sorted(CONTROLS), "exhaustive_weighted_decisions": 4 * 65536,
            "rejected_table_examples": 5, "calibrated_word_choices": 4 * 65536,
            "rejected_histogram_examples": 3, "uniform_word_choices": 146 * 65536,
            "interval_word_choices": 256 * 4 * 65536, "public_decoder_lengths": len(lengths)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--continuity-work", type=Path, help="exact authenticated transport compiler cache")
    parser.add_argument("--control-jobs", type=int, default=1, help="number of isolated mutation verifiers")
    args = parser.parse_args()
    if args.control_jobs < 1:
        parser.error("--control-jobs must be positive")
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(qualify(Path(tmp), args.continuity_work, args.control_jobs), sort_keys=True, indent=2))
