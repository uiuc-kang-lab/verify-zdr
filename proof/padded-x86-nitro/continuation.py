"""Rebuild and verify the timed issuer and raw application composition in one Verus crate."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

from issuer_schedule import HERE, SHARED, projection_source

ROOT=HERE.parents[1]
RAW=HERE.parent/"padded-raw-application"
CONTROLS=[
    ("omit_unenrolled_mass","one","!row.enrolled || diverges(g,row.issuer)","row.enrolled && diverges(g,row.issuer)"),
    ("omit_packet_price","certified_fiber","fee:lm*rm*prices::total(caps)+d*","fee:d*"),
    ("start_on_short_first_flight","flight_cut","open_frame(h,x.first).len()==48 && ",""),
    ("charge_early_stop","terminated_early","Next::Stop(_)=>0,Next::Application(v,z)=>z*v.fee","Next::Stop(_)=>1,Next::Application(v,z)=>z*v.fee"),
]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(prebuilt=None,focus=False):
    upstream=runpy.run_path(str(RAW/"check.py"))
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        _,_,native,verus,boundary,roster,identity,count,closure=upstream["imports"](work,prebuilt)
        with native.checkout_reads() as reads:
            lib,sources=runpy.run_path(str(RAW/"stage.py"))["stage"](work,vars(native))
        shared="\n".join(p.read_text() for p in [SHARED/"prefix.rs",HERE/"issuer_schedule.rs",HERE/"timed_issuer.rs"])
        staged=lib.with_name("timed_issuer.rs")
        module=lib.with_name("continuation.rs")
        if staged.exists() or module.exists():
            raise ValueError("module already exists")
        staged.write_text(projection_source(ROOT,shared))
        module.write_bytes((HERE/"continuation.rs").read_bytes())
        overlap=lib.with_name("overlap.rs")
        overlap.write_bytes((HERE/"overlap.rs").read_bytes())
        key_dir=HERE.parent/"padded-native-row-keys"
        key_stage=runpy.run_path(str(key_dir/"stage.py"))
        launch=lib.with_name("launch.rs")
        extra=[key_dir/"stage.py",key_stage["MIX"],key_dir/"keys.rs",HERE/"launch.rs"]
        lib.with_name("native.rs").write_text(key_stage["wrappers"]())
        keys=(key_dir/"keys.rs").read_text()
        old="c.endpoint()==Endpoint::Client && s.endpoint()==Endpoint::Server && c.session()==s.session()"
        if keys.count(old)!=1:
            raise ValueError("changed Noise join contract")
        lib.with_name("keys.rs").write_text(keys.replace(old,old+" && c.session()==i.session()"))
        launch.write_bytes((HERE/"launch.rs").read_bytes())
        device=lib.with_name("device_rows.rs")
        exposure=lib.with_name("exposure.rs")
        histories=lib.with_name("history_laws.rs")
        addressed=lib.with_name("addressed_receipt.rs")
        import paired_receipt_cases
        fixtures,paired_report,paired_sources=paired_receipt_cases.stage()
        addressed.write_text((HERE/addressed.name).read_text().rstrip().removesuffix("}")+fixtures+"\n}\n")
        extra.extend(paired_sources)
        extra.append(HERE/addressed.name)
        adaptive=lib.with_name("adaptive_history.rs")
        adaptive.write_bytes((HERE/adaptive.name).read_bytes())
        extra.append(HERE/adaptive.name)
        receipt=lib.with_name("receipt_laws.rs")
        dispatch=lib.with_name("response_dispatch.rs")
        dispatch.write_bytes((HERE/dispatch.name).read_bytes())
        extra.append(HERE/dispatch.name)
        partial=lib.with_name("partial_receipt.rs")
        partial.write_bytes((HERE/partial.name).read_bytes())
        extra.append(HERE/partial.name)
        reference=lib.with_name("receipt_reference.rs")
        reference.write_bytes((HERE/"receipt_reference.rs").read_bytes())
        extra.append(HERE/"receipt_reference.rs")
        import receipt_cases
        cases,case_report,case_sources=receipt_cases.stage()
        definitions=(HERE/"receipt_laws.rs").read_text().rstrip()
        receipt.write_text(definitions.removesuffix("}")+cases+"\n}\n")
        extra.extend(case_sources)
        histories.write_bytes((HERE/"history_laws.rs").read_bytes())
        exposure.write_bytes((HERE/"exposure.rs").read_bytes())
        device.write_bytes((HERE/"device_rows.rs").read_bytes())
        lib.with_name("native_rows.rs").write_bytes((key_dir/"raw.rs").read_bytes())
        for name,path in (("tickets",key_stage["TICKETS"]),("sampled",key_stage["SAMPLED"])):
            source=path.read_text().replace("use crate::{","use roster::{")
            if name=="sampled":
                source=source.replace(",tickets as t,traffic_keys};",",traffic_keys};\nuse crate::tickets as t;")
            lib.with_name(name+".rs").write_text(source)
        extra.extend([key_stage["TICKETS"],key_stage["SAMPLED"],key_dir/"raw.rs",HERE/"device_rows.rs",HERE/"exposure.rs",HERE/"history_laws.rs",HERE/"receipt_laws.rs"])
        reader=HERE.parent/"stopped-committed-reader/observer.rs"
        definitions=reader.read_text().split("verus! {",1)[1].split("pub struct Row {",1)[0]
        readiness=lib.with_name("readiness_application.rs")
        import readiness_cases
        probe_cases,probe_report,probe_sources=readiness_cases.stage()
        extra.extend(probe_sources)
        readiness.write_text("use vstd::prelude::*;\nverus! {"+definitions+(HERE/"readiness.rs").read_text()
                             +(HERE/readiness.name).read_text()+probe_cases+"}\n")
        extra.extend([reader,HERE/"readiness.rs",HERE/readiness.name])
        with lib.open("a") as f:
            f.write("\npub mod readiness_application;\n")
            f.write("\npub mod timed_issuer;\npub mod continuation;\npub mod overlap;\npub mod native;\npub mod keys;\npub mod launch;\npub mod tickets;\npub mod sampled;\npub mod native_rows;\npub mod device_rows;\npub mod exposure;\npub mod history_laws;\npub mod adaptive_history;\npub mod addressed_receipt;\npub mod receipt_laws;\npub mod receipt_reference;\npub mod partial_receipt;\npub mod response_dispatch;\n")
        args=[verus,"--edition=2021","--crate-type","lib","--num-threads","4","--rlimit","60",
              "--triggers-mode","silent",*native.import_flags(roster,boundary)]
        flags=["--verify-only-module",focus] if focus else ["--no-cheating","--compile"]
        run=subprocess.run([*args,*flags,lib],cwd=work,text=True,capture_output=True)
        log=run.stdout+run.stderr
        m=re.search(r"verification results:: (\d+) verified, 0 errors",log)
        if run.returncode or not m:
            raise ValueError(log[-8000:])
        if focus:
            return {"focus_verified":int(m[1])}
        rejected=[]
        trials=[(module,item) for item in CONTROLS]+[
            (readiness,("ignore_left_probe_races","application","rm*count(left,bad::<T>())+lm*count(right,bad::<T>())","lm*count(right,bad::<T>())")),
            (readiness,("ignore_right_probe_races","application","rm*count(left,bad::<T>())+lm*count(right,bad::<T>())","rm*count(left,bad::<T>())")),
            (readiness,("lose_background_event_order","matched","walk(act,past.push(Mark::Other(v)),(fuel-1) as nat,actual)","walk(act,if actual{past}else{past.push(Mark::Other(v))},(fuel-1) as nat,actual)")),
            (dispatch,("forget_publication_at_a_later_stop","Response::replay",
                       "if result.is_some(){written=result;}","written=result;")),
            (dispatch,("publish_on_the_seal_marker","Response::observe",
                       "Phase::Buffered if pc==BEFORE_WRITE","Phase::Buffered if pc==BEFORE_SEAL")),
            (dispatch,("accept_another_workers_marker","Response::observe",
                       "if worker!=self.worker{return None;}","if false{return None;}")),
            (partial,("treat_unobserved_acceptance_as_impossible","envelope",
                      "can(r,joint,f,upper)==upper","can(r,joint,f,false)==false")),
            (reference,("take_both_model_columns_from_real","application",
                        "model_ideal:model_column(s,world,false,a*b)","model_ideal:model_column(s,world,true,a*b)")),
            (reference,("count_unobserved_model_histories","column",
                        "scale*weight_at(s,world,bit,k)","scale*(weight_at(s,world,bit,k)+1)")),
            (addressed,("discard_reached_policy_difference","population",
                        "a<=b+c && b<=a+c","a==b")),
            (addressed,("use_sibling_final_octet_as_confirmation","finish_at",
                        "last==Some(expected[35])","last.is_some()")),
            (addressed,("ignore_adaptive_history_on_right","coupled",
                        "scheduled(r,past,p,fuel)","scheduled(r,seq![],p,fuel)")),
            (addressed,("advance_another_receipt","addressed",
                        "if events.last().address==id","if events.last().address!=id")),
            (addressed,("publish_at_internal_verdict","label",
                        "returned:Some(s.phase is Returned)","returned:Some(s.phase != Phase::Reading)")),
            (receipt,("infer_local_return_from_credit","unique_status",
                      "None=>false,","None=>true,")),
            (receipt,("ignore_unresolved_receipt_outcomes","group_bound",
                      "if decided(v,c,f) {0} else if a<b {a} else {b}","0")),
            (receipt,("confirm_from_forwarding_only","routed_support",
                      "x.consumed[i]==cuts(x.history)[i].expected","matches(cuts(x.history)[i])")),
            (receipt,("use_real_population_scale_twice","four",
                      "ideal:scaled(p.ideal,c,a*d*e)","ideal:scaled(p.ideal,c,b*d*e)")),
            (adaptive,("discard_no_subtree_cost","bounded_vote",
                       "+ charge(vs,laws,no,observer,event,prefix.push(false),(remaining-1) as nat)", "")),
            (adaptive,("ignore_opposing_prefix_residuals","bounded_vote",
                       "(if up<down { up } else { down })","0")),
            (histories,("drop_joint_history_residual","acceptance_gap",
                        "traffic::dist(actual,ideal)<=cost+traffic::dist(b,c)",
                        "traffic::dist(actual,ideal)<=traffic::dist(b,c)")),
            (histories,("treat_every_prefix_split_as_free","refine",
                        "up==surplus(old)+if up<down {up}else{down}","up==surplus(old)")),
            (histories,("reverse_surplus_predicate","extremes",
                        "delta(vs,laws,|v:T|residual(laws,v)>0)==pos",
                        "delta(vs,laws,|v:T|residual(laws,v)<0)==pos")),
            (exposure,("discard_exterior_test","tape_fiber",
                       "let pair=obs(dev::pack(rule,v));v.stat==b && v.eph==e && f(if left{pair.left}else{pair.right})\n        };",
                       "v.stat==b && v.eph==e\n        };")),
            (exposure,("use_left_denominator_twice","release",
                       "traffic::dist(total(right)*tally(left,f),total(left)*tally(right,f))",
                       "traffic::dist(total(left)*tally(left,f),total(left)*tally(right,f))")),
            (exposure,("ignore_row_mass_change","fiber","changed(xs,b)+traffic::dist(weight(xs),scale)*unequal(b.left,b.right)","changed(xs,b)")),
            (exposure,("ignore_crossed_observations","paired","if same<cross {same}else{cross}","if same<cross {0}else{cross}")),
            (device,("give_each_seed_pair_one_tape","exact_fiber",
                     "v.stat==b && v.eph==e)==finite::power(256,d),","v.stat==b && v.eph==e)==1,")),
            (device,("omit_context_weight","row_fiber",
                     "(l.base.weight)(c)*count==if c==target_ctx", "count==if c==target_ctx")),
            (device,("omit_physical_issuer_risk","application","<=d*lost+factor(s)*","<=factor(s)*")),
            (device,("reuse_discarded_byte","forward","eph:rest.subrange(n,n+32)", "eph:rest.take(32)")),
            (device,("drop_unconsumed_tail","reverse","padding:rest.take(n)+rest.skip(n+32)",
                     "padding:rest.take(n)")),
            (launch,("ignore_issuer_challenge","approve",
                     " && *challenge==claim.challenge && digest_bound", " && digest_bound")),
            (launch,("accept_crossed_second_flight","finish",
                     "pair.second@==c::open_frame(h,x.second) &&\n        pair.second@.take", "pair.second@.take")),
            (launch,("seal_request_with_response_key","launch",
                     "channel.bit,pair.server.receive_key()", "channel.bit,pair.server.send_key()")),
            (overlap,("omit_interleaved_issuer_risk","comparison",
                      "<=d*lost+support::mass", "<=support::mass")),
            (overlap,("discard_pending_grants_on_packet","packet_preserves_issuer",
                      "receive)(j.packet,event),..j", "receive)(j.packet,event),issuer:t::TimedState{grants:seq![],..j.issuer}")),
        ]
        for target,(label,fn,before,after) in trials:
            original=target.read_text()
            if original.count(before)!=1:
                raise ValueError("ambiguous control "+label)
            target.write_text(original.replace(before,after))
            try:
                run=subprocess.run([*args,"--verify-only-module",target.stem,"--verify-function",fn,lib],
                                   cwd=work,text=True,capture_output=True)
            finally:
                target.write_text(original)
            log=run.stdout+run.stderr
            if run.returncode!=1 or not re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied)",log,re.M):
                raise ValueError(label+"\n"+log[-3200:])
            rejected.append(label)
        paths=[*reads,*sources,*extra,HERE/"continuation.rs",HERE/"overlap.rs",Path(__file__),SHARED/"prefix.rs",SHARED/"projection.py",
               HERE/"issuer_schedule.rs",HERE/"timed_issuer.rs",RAW/"check.py"]
        result={"verified":int(m[1]),"receipt_observations":case_report,"probe_cuts":probe_report,"paired_receipts":paired_report,"flags":flags,"controls":rejected,
                "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in paths if p.is_file()},
                "staged_sha256":{str(p.relative_to(lib.parent)):sha(p) for p in sorted(lib.parent.rglob("*.rs"))},
                "exports_sha256":{p.name:sha(p) for directory in (roster,boundary) for p in directory.iterdir()
                                  if p.name in {"base.vir","confined_boundary.vir","roster.vir","libconfined_boundary.rlib",
                                                "libprivacy_base.rlib","libroster.rlib"}}}
        if not prebuilt:
            result.update(toolchain=identity,boundary_verified=count,roster_verified=closure["verified"])
        return result


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("exports",nargs="*",type=Path,metavar="DIRECTORY")
    cli.add_argument("--focus",nargs="?",const="continuation",choices=("continuation","overlap","launch","device_rows","exposure","history_laws","adaptive_history","addressed_receipt","receipt_laws","receipt_reference","partial_receipt","response_dispatch","readiness_application"))
    opt=cli.parse_args()
    if len(opt.exports) not in (0,2):
        cli.error("supply both boundary and roster exports, or neither")
    print(json.dumps(check(tuple(p.resolve() for p in opt.exports) or None,opt.focus),indent=2,sort_keys=True))
