"""Price the selected application on complete original finite arm populations."""
import argparse
from copy import deepcopy
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import sys
from types import FunctionType, SimpleNamespace

from population import ARMS, TRAFFIC, collect, fields, need

HERE = Path(__file__).resolve().parent
GAME = "9027c2584ff9a1e7f012b659d84ab288f9209d18fc4bfc82f19a4eaf64931215"
PARENTS = {
    "proof/native-reference-approval/evidence.json":"e11fe4de4cfbe815922ba02160d169d42b5ba24a532f0e607c211bbb1cc2faea",
    "proof/packet-odh-extract/evidence.json":"426129773c5ac41b308ff6468ff7fd6fa5ba6702c95e6c77e755465ab9cb394f",
    "proof/packet-uniform-size-guard/evidence.json":"18ec66930e6e171eb239b65fc90358cb12a3b3bca15e065762a01ff530ea00a0",
    "proof/signing-registry-budget/evidence.json":"7bb12a7092f14b77b84cc42054d18e78cf17e4aae44ecdc55fa0dfd8b7bd68f2",
    "proof/offer-verifier-budget/evidence.json":"c3c96cee7ffb9c467198aa5d7c8441084f33d747fef61908754bb24611a44793",
    "proof/noise-packets/application_risk_evidence.json":"7926c1b1b52fc1fa7b183fcd4768a2f9c023956c6453542d525063ae39d1fcdc",
}
ASSOCIATIONS = ("complete_original_arm_laws", "forwarded_wire_projection", "native_verifier_projection",
                "one_common_feasible_driver_and_observer", "whole_guarded_driver_runtime_and_lengths",
                "application_setup_suffix_correspondence")


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def digest(obj):
    return sha256(json.dumps(obj, sort_keys=True, separators=(",",":")).encode()).hexdigest()


def read(path):
    def integer_only(_):
        raise ValueError("exact input requires integer or rational string")
    def unique(pairs):
        d = {}
        for k,v in pairs:
            need(k not in d, "duplicate JSON key "+k)
            d[k] = v
        return d
    return json.loads(path.read_bytes(), object_pairs_hook=unique, parse_float=integer_only, parse_constant=integer_only)


@lru_cache(None)
def libraries(root):
    for key, pin in PARENTS.items():
        need(sha256((root/key).read_bytes()).hexdigest()==pin, "different selected parent "+key)
        data=read(root/key)
        for file, expected in data.get("inputs_sha256", {}).items():
            need(sha256((root/file).read_bytes()).hexdigest()==expected, "different parent source "+file)
    sys.path[:0] = [str(root/"proof/noise-packets"), str(root/"tee/release")]
    import validate_application_release as release
    import application_risk_calculator as application
    odh=module("workload_odh",root/"proof/packet-odh-extract/price_odh.py")
    registry=module("workload_registry",root/"proof/signing-registry-budget/calculator.py")
    pre=odh.predecessor(root)
    return release, application, registry, odh, pre, pre[1][-1]


@lru_cache(None)
def selection(root, name):
    need(name in ("original","framed"), "unknown release profile")
    release, app, _, _, _, _ = libraries(root)
    selected=release.selected_profile(name)
    s=selected["same_client_session"]
    need(all(selected["evidence_sha256"].get(k)==v for k,v in PARENTS.items()), "profile did not select every parent")
    need(selected["client_sha256"]==read(root/release.OFFER_VERIFY_BUDGET)["client_sha256"]==s["client_elf_sha256"]
         and selected["service_sha256"]==s["service_elf_sha256"] and
         app.selected()==s["packet_uniform_size_guard"]["selected_game_sha256"]==s["odh_extract"]["selected_game_sha256"]==GAME,
         "different client, service or packet game")
    refpath="proof/native-reference-approval/evidence.json"
    ref=read(root/refpath)
    archived=ref["profiles"][name]
    need(s["native_reference_approval"]["proof_sha256"]==PARENTS[refpath] and
         archived["trusted_client"]["sha256"]==selected["client_sha256"] and archived["service"]["sha256"]==selected["service_sha256"]
         and ref["scope"]["successful_native_approval"] is False and set(archived["cpus"])=={"cortex-a53","max"} and
         all(case=={"checked_trace_steps":28,"client_exit_status":1,"first_noise_bytes":0,"prompt_bytes_consumed":0}
             for case in archived["cpus"].values()), "different ordinary native rejection")
    return {"profile":name,"client_sha256":selected["client_sha256"],"service_sha256":selected["service_sha256"],
            "game_sha256":GAME,"parents_sha256":PARENTS,
            "archival_native_witness":{"cpus":sorted(archived["cpus"]),"per_observed_run":
                {"started":1,"outcome":"root_rejection","submitted_p384_checks":0,"signed_preimage_bytes":0},
                "production_weight":None}}, s["packet_uniform_size_guard"]["ranges"]


def prepare(root, d):
    release, app, reg, odh, pre, p = libraries(root)
    fields(d,("profile","association","time_unit","application","populations","runtime","lengths","registry"),"workload")
    fields(d["association"],ASSOCIATIONS,"external correspondence")
    for v in d["association"].values():
        p.identifier(v)
    profile, ranges=selection(root,d["profile"])
    a=d["application"]
    fields(a,("horizon","prefix","arms"),"ordinary application")
    h=a["horizon"]
    app.validate_horizon(h)
    total, matched, _=app.population(a["prefix"])
    bits=h["bits_per_round"]*h["suffix_rounds"]
    need(bits<=app.DEFAULT_MAX_FAIR_BITS,"suffix ticket denominator exceeds report size")
    q=1<<bits
    weight=total*q
    if matched:
        fields(a["arms"],app.ARMS,"ordinary matched application arms")
        for side in app.ARMS:
            app.arm_cost(a["arms"][side],total,q,h["suffix_rounds"],h["bits_per_round"])
    _, prog=app.packet.limits(h["epochs"],h["attempts"],h["setup_limit"],h["suffix_rounds"])
    commands=prog["maximum_scheduler_commands"]
    scope,_,_=app.packet.risk.scope(h["epochs"],h["attempts"],commands)
    need(tuple(app.packet.risk.resources.PORTS)==TRAFFIC,"changed channel projection")
    basis, arm_counts=collect(d["populations"],weight,scope["outer_resource_caps"],ranges,prog,h)
    # This inner packet-only application is neutral. The genuine arm, prefix
    # and suffix costs enter only once via the ordinary population theorem.
    neutral={"A":1,"B":1,"W":weight,"dL":0,"dR":0,"left_limit":0,"right_limit":0,"target_correct":"1"}
    w={"budget":{"epochs":h["epochs"],"attempts":h["attempts"],"commands":commands},
       "basis":basis,"application":neutral,"runtime":d["runtime"],"lengths":d["lengths"]}
    subject=digest([profile,d])
    env=p.environment(root,{"subject_sha256":subject,"time_unit":d["time_unit"],"workload":w})
    started=max(arm_counts[name]["maximum_started"] for name in ARMS)
    registry=None
    if d["registry"] is not None:
        fields(d["registry"], (set(reg.RESOURCES)-{"started_attempts"})|{"registry_game_resource_correspondence"},"external enrollment and other callers")
        p.identifier(d["registry"]["registry_game_resource_correspondence"])
        registry=reg.template({k:d["registry"][k] for k in reg.RESOURCES if k!="started_attempts"}|{"started_attempts":started})
    return SimpleNamespace(root=root,app=app,reg=reg,odh=odh,pre=pre,p=p,env=env,profile=profile,subject=subject,
                           horizon=h,weight=weight,matched=matched,application=a,arms=arm_counts,registry=registry,
                           started=started,program=prog)


def plan(x,fees=None):
    p=x.p
    basis=p.plan(x.env,fees)
    cert=p.blank(basis)
    cuts={arm:{"domain_sha256":basis["first_refusal_domains"][arm],
               "evidence_sha256":digest([x.subject,arm,x.arms[arm]]),
               "first_refusal_weight_upper":x.arms[arm]["first_refusal_weight"],"total_weight":x.weight}
          for arm in ARMS}
    cert["original_first_refusal"]=cuts
    rr=x.odh.plan(p,x.env)
    return {"profile":x.profile,"subject_sha256":x.subject,"weight_per_arm":x.weight,"ordinary_run_projection":x.arms,
            "signed_counts":x.env["sheet"]["counts"],"program_caps":x.program,
            "signed_leaves":[{k:r[k] for k in ("leaf","original_call","coefficient")} for r in x.env["sheet"]["leaves"]],
            "game9":{"row":rr,"dh_extract_units":rr["weight"],"hmac_expansion_units":rr["weight"]*len(rr["expand"]),
                     "hmac_oracle_calls":rr["weight"]*sum(t["challenge_queries"] for t in rr["expand"])},
            "packet_fees_template":p.fees(x.env),"primitive_basis":basis,"primitive_template":cert,
            "odh_template":x.odh.template(rr),"registry_template":x.registry,
            "native_verifier":{"maximum_started_per_run":x.started, "source_dispatch_ceiling":17*x.started,
                               "source_signed_bytes_ceiling":32681*x.started,"maximum_single_preimage":16297},
            "production_probability":None}


def ordinary(x,packet_report):
    # The existing function takes a module-level packet evaluator. Supply its
    # narrow dependency in a private namespace. The original function's code,
    # defaults, selected() validation, and all ordinary arithmetic stay intact.
    # The caller cannot supply a packet report or callback through this API.
    app=x.app
    budget={k:x.horizon[k] for k in ("epochs","attempts","setup_limit","suffix_rounds")}
    request={"domain":{"kind":"risk","budget":budget}, "workload_sha256":x.subject}
    def certified(doc,weight):
        need(doc is request and weight==x.weight and packet_report["selected_game_sha256"]==GAME,
             "packet report belongs to another experiment")
        upper=Fraction(packet_report["original_packet_upper"])
        tickets=packet_report["original_packet_allowance"]
        need(type(tickets) is int and tickets==min(weight,weight*upper//1),"different original packet allowance")
        return {"weight":weight,"packet_upper":str(upper),"game_gap_tickets_upper":tickets,"subject_sha256":x.subject}
    fn=app.evaluate
    scoped=FunctionType(fn.__code__,{**fn.__globals__,"packet":SimpleNamespace(risk=app.packet.risk,evaluate=certified)},
                        fn.__name__,fn.__defaults__,fn.__closure__)
    scoped.__kwdefaults__=fn.__kwdefaults__
    return scoped({"schema":app.SCHEMA,**x.application,"packet":request})


def evaluate(x,prices=None):
    if prices is None: prices={}
    need(type(prices) is dict and set(prices)<={"fees","claims","privacy","hkdf","hashes","odh","registry"},
         "unknown price or caller-supplied first-refusal evidence")
    fees=prices.get("fees")
    out=plan(x,fees)
    cert=deepcopy(out["primitive_template"])
    if "claims" in prices:
        cert["claims"]=prices["claims"]
    signed=x.odh.evaluate(x.pre,x.env,fees,cert,prices.get("privacy"),prices.get("hkdf"),
                          prices.get("hashes"),prices.get("odh"))
    expected=[str(Fraction(x.arms[n]["first_refusal_weight"],x.weight)) for n in ARMS]
    need(signed["original_first_refusal_upper"]==expected,"derived original refusal masses changed")
    application=None
    if not x.matched or signed["original_packet_upper"] is not None:
        application=ordinary(x,signed)
    regout=None
    if prices.get("registry") is not None:
        need(x.registry is not None,"missing enrollment and other verifier resources")
        fields(prices["registry"],("subject_sha256","operation_cost_upper","primitive_certificates"),"registry prices")
        need(prices["registry"]["subject_sha256"]==x.subject,"registry estimate belongs to another workload")
        regout=x.reg.evaluate({"domain":x.registry["domain"],**{k:v for k,v in prices["registry"].items() if k!="subject_sha256"}})
    for k in ("packet_fees_template","primitive_template","primitive_basis","odh_template","registry_template"):
        del out[k]
    return {**out,"original_first_refusal_upper":expected,"guarded_packet_upper":signed["guarded_packet_upper"],
            "original_packet_upper":signed["original_packet_upper"],"unpriced_active_leaves":signed["unresolved_active_leaves"],
            "packet_signed_leaf_charges":signed["leaf_charges"],"ordinary_application":application,
            "registry_domain":None if x.registry is None else x.registry["domain"],"separate_registry_event":regout}


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mode",choices=("plan","evaluate"))
    cli.add_argument("workload",type=Path)
    cli.add_argument("--sources",type=Path,default=HERE.parents[1])
    cli.add_argument("--prices",type=Path)
    cli.add_argument("--require-application",action="store_true")
    args=cli.parse_args()
    try:
        x=prepare(args.sources.resolve(),read(args.workload))
        prices=read(args.prices) if args.prices else {}
        if args.mode=="plan":
            need(set(prices)<={"fees"} and not args.require_application,"plan takes only optional fees")
            out=plan(x,prices.get("fees"))
        else:
            out=evaluate(x,prices)
            if args.require_application:
                need(out["ordinary_application"] is not None,"missing applicable primitive estimates for matched application")
    except (ValueError,TypeError,KeyError,OSError) as exc:
        cli.exit(2,str(exc)+"\n")
    print(json.dumps(out,indent=2,sort_keys=True))


if __name__=="__main__":
    main()
