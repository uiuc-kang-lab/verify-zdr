"""Finite synthetic laws over actual same-run two-owner Snow endpoint captures."""
from copy import deepcopy
from types import SimpleNamespace
from pathlib import Path
import refine as r
from stage import load


def experiment(root, captures, profile):
    w,k=r.libraries(root)
    p=load("joint_workload_cases",root/"proof/release-workload-estimate/fixtures.py")
    workload=p.fixture(profile)
    x=w.prepare(root,workload)
    _,runtime=x.env["source"].modules(root)
    caps=x.env["scenario"]["workload"]["budget"]
    workload["runtime"]=runtime.template(caps["epochs"],caps["attempts"],caps["commands"],
                                         operation_upper="1",adversary_upper="100")
    x=w.prepare(root,workload)
    prices=p.prices(x)
    names=("open","closed","bad")
    starts=[{"state":s,"history":[],"weight":m} for s,m in zip(names,[12,3,1])]
    kernel=[]
    for s in names:
        event=lambda state:{"event":s,"state":state}
        kernel.append({"state":s,"action":0,"outcomes":[{"weight":1,"left":event("bad-L" if s=="bad" else s),
                                                       "right":event("bad-R" if s=="bad" else s)}]})
    measure={"version":1,"width":1,"steps":1,"starts":starts,"kernel":kernel,
             "gate":[{"history":[s],"handoff":s!="closed"} for s in names],"policy":[{"history":[],"action":0}]}
    full=captures["full"]
    program=[{"zero":deepcopy(t["action"]),"one":deepcopy(t["action"])} for t in full]
    # Branch genuinely on B's returned private success. Its alternate action
    # would address an unregistered generation. No future event is consulted.
    program[6]["zero"]={"op":"finish","address":[0,8],"stop":False}
    o={"program":program,"signal_on_record":{"address":[1,5],"status":0},"stop_after_signal":False,
       "test_record":{"address":[0,7],"status":0},"prefix_test":None}
    select={i:x.profile[i] for i in ("profile","client_sha256","service_sha256","game_sha256")}
    select.update(horizon=x.horizon,observer_sha256=r.hashed(o),packet_arm="dummy",edge="outer_reference_to_issued")
    def source(arm,s):
        state="bad-"+("L" if arm=="left" else "R") if s=="bad" else s
        steps=[] if s=="closed" else full
        return {"state":state,"prefix":[s],"bits":"","steps":deepcopy(steps),"origin_sha256":r.hashed(["example",state,steps])}
    def link(s,cl,pkt,n):
        return {"state":"bad-R" if s=="bad" else s,"prefix":[s],"bits":"","class":cl,"packet":pkt,"weight":n}
    def bank(name,s,variant):
        entries=[] if s=="closed" else [{"address":[0,7],"owner":19},{"address":[1,5],"owner":23}]
        steps=captures[variant] if variant else []
        return {"id":name,"prefix":[s],"entries":entries,"steps":deepcopy(steps),"origin_sha256":r.hashed(["example",entries,steps])}
    return {"workload":workload,"selection":select,"measurement":measure,"observer":o,
            "ordinary":{arm:[source(arm,s) for s in names] for arm in ("left","right")},
            "packet_links":[link("open","matched","cut",2),link("open","matched","kept",10),
                            link("closed","other","cut",1),link("closed","other","kept",2),link("bad","other","kept",1)],
            "banks":[bank("open-full","open","full"),bank("open-failed","open","failed"),
                     bank("closed","closed",None),bank("bad-full","bad","full")],
            "target":[{"bank":name,"weight":n} for name,n in zip(("open-full","open-failed","closed","bad-full"),(31,5,9,3))],
            "pairs":[{"left":"open-full","right":name} for name in ("open-full","open-failed")],
            "association":{label:r.hashed(["synthetic association",label]) for label in
               ("ordinary_model","issued_model","actual_conditional_packet_link","common_coarse_observer")}},prices


def run(root,captures):
    result={};rejected=[]
    def bad(label,fn,msg):
        try:fn()
        except ValueError as ex:
            if msg not in str(ex):raise
            rejected.append(label)
        else:raise AssertionError("accepted "+label)
    for profile in ("original","framed"):
        d,fees=experiment(root,captures,profile)
        absent=r.evaluate(root,d)
        assert absent["application"] is None and absent["new_right_edge_impact_weight"]==5
        got=r.evaluate(root,d,fees)
        assert got["common_weight"]==48 and got["ordinary_weight"]==16 and got["independent_target_weight"]==48
        assert got["application"]=={"parent_original_gap_tickets":7,"common_gap_tickets":26,"fair_guess_upper":"37/48"},got
        assert got["ordinary_accepts"]=={"left":13,"right":13} and got["issued_accepts"]==34,got
        assert got["strata"]=={"matched/refused":6,"matched/survived":30,"other/refused":3,"other/survived":9}
        assert got["right_edge_gap_upper"]=="5/48" and got["first_refusal_weight"]==[2,3]
        assert got["production_epsilon"] is None
        assert [(s["client"],s["server"]) for s in captures["full"]]==[(s["client"],s["server"]) for s in captures["failed"]]
        result[profile]={k:v for k,v in got.items() if k!="cells"}
        result[profile].update(generated_positive_cells=len(got["cells"]),verified_cell_sha256=r.hashed(got["cells"]),
                               unpriced_application=absent["application"])
        if profile=="framed":continue
        def change(f):
            v=deepcopy(d);f(v);return r.evaluate(root,v)
        def flip_receiver(v):v["banks"][1]["steps"][5]["private"][0]["address"]=[0,7]
        bad("empty outer fair-ticket marginal",lambda:change(lambda v:v["ordinary"]["right"].pop()),"incomplete ordinary")
        bad("wrong source profile",lambda:change(lambda v:v["selection"].update(profile="framed")),"different profile")
        bad("different horizon",lambda:change(lambda v:v["selection"].update(horizon={})),"different profile")
        bad("substituted observer",lambda:change(lambda v:v["observer"]["test_record"].update(status=1)),"different profile")
        bad("lost target or copied observation",lambda:change(lambda v:v["target"].pop()),"no complete joint refinement")
        bad("wrong packet marginal",lambda:change(lambda v:v["packet_links"][0].update(weight=3)),"incorrect matched")
        bad("rematched a protected difference",lambda:change(lambda v:v["packet_links"][-1].update(**{"class":"matched"})),"invalid matched class")
        bad("private result for another owner",lambda:change(flip_receiver),"another private recipient")
        bad("unequal votes on already refused tickets",lambda:change(lambda v:(v["target"][0].update(weight=5),v["target"][1].update(weight=31))),"no complete joint refinement")
        bad("changed surviving source-to-bank lift",lambda:change(lambda v:v["pairs"][-1].update(left="open-failed")),"no complete joint refinement")
        bad("mismatched selected tape",lambda:change(lambda v:v["banks"][1]["steps"].pop()),"incompatible paired tape")
        bad("absorbing stop followed with activity",lambda:change(lambda v:(v["observer"].update(stop_after_signal=True),v["selection"].update(observer_sha256=r.hashed(v["observer"])))),"activity after observer stop")
        bad("Boolean substituted for an integer weight",lambda:change(lambda v:v["target"][1].update(weight=True)),"nonnegative integer")
        bad("changed original prefix weight",lambda:change(lambda v:v["measurement"]["starts"][2].update(weight=2)),"measured prefix marginal")
        bad("included unverifiable test bit",lambda:change(lambda v:v["target"][1].update(vote=0)),"different target atom fields")
        # All twelve fair-ticket atoms per outer arm exist when each arm has two suffix rounds
        # with one fresh bit apiece. Mutating tape 01's first public increment
        # would inspect tomorrow's bit, even though all final votes stay zero.
        w,k=r.libraries(root);mini=deepcopy(d); mini["observer"]["program"]=mini["observer"]["program"][:2]
        spec=SimpleNamespace(application=d["workload"]["application"],horizon={"bits_per_round":1,"suffix_rounds":2})
        for arm in ("left","right"):
            mini["ordinary"][arm]=[dict(z,bits=b,steps=deepcopy(z["steps"][:2])) for z in d["ordinary"][arm] for b in ("00","01","10","11")]
        r.source_tables(spec,k,mini,mini["observer"],2)
        mini["ordinary"]["right"][1]["steps"][0]["client"]="ffff"
        bad("read a future fair bit",lambda:r.source_tables(spec,k,mini,mini["observer"],2),"later fair bit")
    return result,rejected
