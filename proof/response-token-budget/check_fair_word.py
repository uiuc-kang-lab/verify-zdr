"""Qualify the stock sizing call against the V2 experiment's fair-bit law."""
import argparse
import json
from pathlib import Path
import re
import shutil
import tempfile

import check_adaptive as adaptive

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SAMPLER = ROOT / "proof/ideal-attestation/causal_trial_sampling_evidence.json"
SAMPLER_SHA = "26848d51a685e8a13306a1c878795661906e3b75a12cd6350be4414a68e7dfd7"
MODULES = ("budget", "application", "coins", "full_record", "singleton", "buckets", "weighted", "interval_policy", "fair_word", "fair_cursor", "public_sizing_driver", "signaled_sizing", "recorded_world", "mixed_sizing", "mixed_frame_host", "lazy_sizing")
CONTROLS = (
    ("record_every_outside_action", "mixed_sizing", "source_recorded_unit",
     "result.1@.is_some()==(next(env,old(driver)) matches Some(Move::At(_)))",
     "result.1@.is_some()==next(env,old(driver)).is_some()"),
    ("mislabel_source_step", "mixed_sizing", "source_recorded",
     "Some(e)=>Some(source_label(e,word))", "Some(e)=>Some(source_label(e,0u16))"),
    ("suppress_source_submission", "interval_policy", "real_sample_unit",
     "app.submit_prepared_real(enabled,socket)", "app.submit_prepared_real(false,socket)"),
    ("draw_on_a_wire_move", "lazy_sizing", "recorded",
     "if matches!(x.action,Move::At(Action::Submit(..))) {supply.take()}", "if true {supply.take()}"),
    ("mislabel_the_actual_sizing_coin", "lazy_sizing", "recorded",
     "Some(t)=>Some(t.word()),None=>None", "Some(_)=>Some(0u16),None=>None"),
    ("drop_environment_signal", "recorded_world", "suffix", "env(h)==Some((e.key.1,e.signal))", "env(h).is_some()"),
    ("overwrite_conflicting_successor", "recorded_world", "insertion",
     "if t.dom().contains(s.key) && t[s.key]!=s.result {None}", "if false {None}"),
    ("shorten_the_observed_frame_body", "mixed_frame_host", "from_header",
     "if 26<=n && n<=61466 {return Move::At(Action::Progress(0,Lane::Response,n));}",
     "if 26<=n && n<=61466 {return Move::At(Action::Progress(0,Lane::Response,n-1));}"),
    ("suppress_comparison_wire_read", "lazy_sizing", "execute",
     "app.progress(s,mixed::committed_lane(lane),count)", "app.progress(s,mixed::committed_lane(lane),0)"),
    ("change_registered_delivery_context", "mixed_sizing", "source_step_unit",
     "Ghost(source_private(c)),Ghost(at)", "Ghost(Seq::empty()),Ghost(at)"),
    ("record_a_stale_comparison_state", "mixed_sizing", "committed_recorded",
     "let ghost end=(*app,*journal,*cursor);", "let ghost end=start;"),
    ("ignore_the_issued_signal", "signaled_sizing", "issue",
     "channel.host.select(&channel.past,&cmd.signal)", "channel.host.select(&channel.past,&[])"),
    ("drop_the_outside_action_bytes", "signaled_sizing", "Echo::select",
     "Move::Other(copy)", "Move::Other(Vec::new())"),
    ("forget_the_signal_in_the_completed_read", "signaled_sizing", "committed_step",
     "channel.record(&x.command.signal,a,bytes)", "channel.record(&Vec::new(),a,bytes)"),
    ("retain_private_delivery_in_public_history", "public_sizing_driver", "step",
     "driver.remember((socket,enabled,width),&bytes);", "driver.remember((socket,delivered,width),&bytes);"),
    ("suppress_the_source_poll", "public_sizing_driver", "source_step",
     "deadlines,socket,enabled,poll,width,256,61440,word", "deadlines,socket,enabled,None,width,256,61440,word"),
    ("change_the_second_public_action", "public_sizing_driver", "RegisteredPair::next",
     "Some((1,true,if both{4}else{1}))", "Some((1,true,if both{3}else{1}))"),
    ("reuse_zero_in_the_returned_call", "fair_word", "committed_sample", "k,upper,cap,word)", "k,upper,cap,0u16)"),
    ("double_a_word_vote", "fair_word", "returned_votes", "total(f,(n-1) as nat)+f((n-1) as u16)",
     "total(f,(n-1) as nat)+2*f((n-1) as u16)"),
    ("overlap_successive_blocks", "fair_cursor", "Cursor::next", "self.offset=start+16;", "self.offset=start+15;"),
    ("discard_a_short_suffix", "fair_cursor", "Cursor::next", "if self.bits.len()-start<16 {return None;}",
     "if self.bits.len()-start<16 {self.offset=self.bits.len();return None;}"),
)


def qualify(work, cache):
    retained = adaptive.retained
    sha = retained.registered.sha
    retained_record = HERE / "retained-evidence.json"
    if sha(retained_record) != adaptive.PREVIOUS:
        raise ValueError("different retained application proof")
    previous = json.loads(retained_record.read_bytes())
    graph = adaptive.transport(work, cache, previous)
    if sha(SAMPLER) != SAMPLER_SHA:
        raise ValueError("different fair-bit game proof")
    sampler = json.loads(SAMPLER.read_bytes())
    coin_tree = SAMPLER.with_name("causal_coin_tree.rs")
    for path in (coin_tree, ROOT / "tee/boundary/src/finite_oracle.rs"):
        if sha(path) != sampler["inputs_sha256"][str(path.relative_to(ROOT))]:
            raise ValueError("different finite game source " + path.name)
    inputs = [Path(__file__).resolve(), coin_tree, *(HERE / (name + ".rs") for name in MODULES)]
    pins = {p.name: sha(p) for p in inputs}
    for path in inputs[1:]:
        shutil.copyfile(path, work / path.name)
    entry = work / "lib.rs"
    entry.write_text("""
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use confined_boundary::finite_oracle::{self,Law,expectation,weight};
#[cfg(verus_keep_ghost)] pub mod causal_coin_tree;
""" + "".join(f"pub mod {name};\n" for name in MODULES))
    receiver = retained.receiver
    _, profile, lower = receiver.authenticated_inputs()
    verus = receiver.handoff.route.qualified_tools(lower)
    flags = receiver.flags_for(verus, graph / "applications/exports", "fair_sizing_word", profile["imported_crates"], work)
    name = receiver.stopped.previous.NAME
    journals = graph / "journals"
    flags.extend(["-L", f"dependency={journals}", "--extern", f"{name}={journals}/lib{name}.rlib",
                  "--import", f"{name}={journals}/{name}.vir"])
    verifier = receiver.game.issued.base
    count = verifier.strict([*flags, "--no-cheating", "--compile", entry], work)
    for label, module, method, before, after in CONTROLS:
        staged = work / (module + ".rs")
        original = staged.read_text()
        if original.count(before) != 1:
            raise ValueError("ambiguous semantic control " + label)
        try:
            staged.write_text(original.replace(before, after))
            status, log = verifier.checked([*flags, "--verify-only-module", module,
                                            "--verify-function", method, entry], work)
        finally:
            staged.write_text(original)
        if (status != 1 or str(staged) + ":" not in log
                or not re.search(r"verification results:: \d+ verified, 1 errors?\b", log)
                or not re.search(r"error: (assertion failed|postcondition not satisfied)", log)
                or re.search(r"resource limit|timed out|internal error|error\[E", log, re.I)):
            raise ValueError(label + "\n" + log)
    if pins != {p.name: sha(p) for p in inputs}:
        raise ValueError("sizing proof input changed during qualification")
    return {"sampler_sha256": SAMPLER_SHA, "transport_sha256": previous["transport_record_sha256"],
            "source_sha256": pins, "verified_bodies": count, "rejected_changes": [c[0] for c in CONTROLS]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--continuity-work", type=Path, help="authenticated application and journal compiler cache")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(qualify(Path(tmp), args.continuity_work), sort_keys=True, indent=2))
