"""Arithmetic fixtures with distinct source and game marginals."""
from copy import deepcopy
from pathlib import Path
import runpy

HERE=Path(__file__).resolve().parent
APP=runpy.run_path(str(HERE.parent/"application-authentication-bound/examples.py"))
evaluate=runpy.run_path(str(HERE/"evaluate.py"))["evaluate"]


def exercise():
    send=APP["packet"]("SendI","request ciphertext","request")
    opened=APP["packet"]("ReceiveR","request ciphertext","request")
    reply=APP["packet"]("SendR","answer ciphertext","answer")
    output=APP["packet"]("ReceiveI","answer ciphertext","answer")
    good=[("client_send",send),("service_open",opened),("service_send",reply),("client_open",output)]
    early=[("client_send",send),("client_open",output)]
    outside=early+[("other",reply)]
    def sample(w,marks,selected=True,censored=False):
        return {"weight":w,"selected":selected,"censored":censored,
                "calls":[[{"source":m,"event":e} for m,e in marks]] if marks else []}
    def world(w,marks):
        return {"weight":w,"events":[e for _,e in marks]}
    def edge(i,j,n):
        return {"native":i,"game":j,"mass":n}
    r=APP["assumptions"]("initiator_receives",1,7)
    q=APP["assumptions"]("responder_receives",0,7)
    law={"schema":1,"game_sha256":r["domain"]["game_sha256"],"budget":r["domain"]["budget"],
         "native":[sample(3,good),sample(1,good),sample(1,early),sample(1,[],censored=True),sample(1,outside),sample(2,[],False)],
         "game":[world(3,good),world(1,early),world(1,outside),world(2,[])],
         "association":[edge(0,0,21),edge(1,0,6),edge(2,1,7),edge(4,2,7)]}
    result=evaluate(law,r,q)
    assert (result["native_weight"],result["game_weight"],result["selected_native_weight"])==(9,7,7)
    assert (result["matched_grid_mass"],result["unmatched_selected_grid_mass"],result["censored_grid_mass_in_unmatched"])==(41,8,7)
    assert result["covered_other_send_grid_mass"]==7 and result["game_failure_masses"]=={"response":1,"request":0}
    assert all(c["experiment_weight"]==7 for c in result["query_bounds"].values())
    assert result["native_incorrect_or_censored"]==3 and result["selected_probability_upper"]=="3/7"
    # One full game atom fails both queries. It can be spent only once.
    intersect=deepcopy(law)
    intersect["game"][3]={"weight":2,"events":[deepcopy(output),deepcopy(opened)]}
    ri=APP["assumptions"]("initiator_receives",3,7)
    qi=APP["assumptions"]("responder_receives",2,7)
    joined=evaluate(intersect,ri,qi)
    assert joined["game_both_failure_mass"]==2 and joined["game_union_tickets_upper"]==3
    errors={}
    def reject(name,edit,message):
        x=deepcopy(law);edit(x)
        try:
            evaluate(x,r,q)
        except ValueError as e:
            assert message in str(e),(name,e)
            errors[name]=str(e)
        else:
            raise ValueError("invalid association accepted: "+name)
    reject("spend one game column twice",lambda x:x["association"].append(edge(1,0,1)),"game column capacity")
    reject("overbook one native row",lambda x:x["association"].append(edge(2,1,1)),"native row capacity")
    reject("cover censored return",lambda x:x["association"].append(edge(3,3,1)),"resolved selected")
    reject("different ordered trace",lambda x:x["game"][0]["events"].reverse(),"ordered event")
    def other_plaintext(document):
        # Change only the game marginal, even if the fixture builder reused one object.
        events=deepcopy(document["game"][0]["events"])
        events[0]["fields"][12]="different"
        document["game"][0]["events"]=events
    reject("wrong transport plaintext",other_plaintext,"ordered event")
    empty=deepcopy(law);empty["association"]=[]
    assert evaluate(empty,r,q)["selected_probability_upper"]=="1"
    for row in empty["native"]:
        row["selected"]=False
    assert evaluate(empty,r,q)["selected_probability_upper"] is None
    return {"native_mass":9,"game_mass":7,"selected":7,"unmatched_grid_mass":8,"censored_share":7,
            "matched_other_send_grid_mass":7,"selected_upper":"3/7","unassociated_upper":"1","overlap_check":{"response":3,"request":2,"both":2,"union_cap":3},"mutations":errors}
