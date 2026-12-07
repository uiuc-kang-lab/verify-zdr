"""Finite proof examples use equality tokens and illustrative assumptions."""
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
CALC = runpy.run_path(str(HERE / "evaluate.py"))
COST = CALC["COST"]


def packet(site, ciphertext, plaintext):
    fields = ["static", "binding", "ei", "empty", "tag1", "er", "empty", "tag2", "t1", "t2", 0, ciphertext, plaintext]
    return {"site": site, "fields": fields, "receipt": None}


def observe(weight, marks, selected=True, game=None, unresolved=False):
    return {"weight": weight, "selected": selected, "unresolved": unresolved,
            "game": [e for _, e in marks] if game is None else game,
            "calls": [[{"source": mark, "event": e} for mark, e in marks]] if marks else []}


def assumptions(query, desired, w):
    api = COST["template"](query, 3, 3)
    for entry in api["primitive_upper"].values():
        entry.update(upper="0", basis="Symbolic calculator fixture.")
    api["hashoutput_cardinality"] = {"lower": 2**128, "basis": "Symbolic calculator fixture."}
    baseline = COST["risk_upper"](api)
    variable = api["primitive_upper"]["P_encctxt"]
    variable["upper"] = "1"
    scale = COST["risk_upper"](api) - baseline
    variable["upper"] = str((Fraction(2*desired+1, 2*w)-baseline)/scale)
    return api


def example():
    send = packet("SendI", "c1", "p1")
    receive = packet("ReceiveR", "c1", "p1")
    reply = packet("SendR", "c2", "p2")
    output = packet("ReceiveI", "c2", "p2")
    good = [("client_send", send), ("service_open", receive), ("service_send", reply), ("client_open", output)]
    omitted = [("client_send", send), ("client_open", output)]
    alternate = deepcopy(good)
    alternate[1][1]["fields"][-2:] = ["other-cipher", "other-record"]
    # This matching outside send can occur later in the complete game.
    repeated = omitted + [("other", reply)]
    duplicate = observe(2, good + [("other", e) for _,e in good])
    duplicate["calls"].append([{"source": "other", "event":e} for _,e in good] +
                              [{"source":mark, "event":e} for mark,e in good])
    rows = [duplicate, observe(9, []), observe(1, omitted), observe(1, alternate),
            observe(1, repeated), observe(1, omitted, game=[]), observe(1, [], unresolved=True),
            observe(2, [], selected=False, game=[output]), observe(46, [], selected=False)]
    response = assumptions("initiator_receives", 3, 64)
    request = assumptions("responder_receives", 1, 64)
    law = {"schema": 1, "game_sha256": response["domain"]["game_sha256"], "budget": response["domain"]["budget"], "trials": rows}
    return law, response, request


def exercise():
    law, response, request = example()
    result = CALC["evaluate"](law, response, request)
    expected = {"total":64, "selected":16, "incorrect":5, "unresolved":1, "divergence":1, "other":1, "response":3, "request":1}
    assert result["masses"] == expected
    assert result["selected_failure_probability_upper"] == "7/16"
    send = packet("SendR","shared","selected response")
    opened = packet("ReceiveI","shared","selected response")
    events = list(map(CALC["event"], [opened,send]))
    assert not CALC["count_failure"](events,"ReceiveI","SendR")
    assert CALC["count_failure"](events + [events[0]],"ReceiveI","SendR")
    empty = deepcopy(law)
    for row in empty["trials"]:
        row["selected"] = False
    assert CALC["evaluate"](empty,response,request)["selected_failure_probability_upper"] is None
    too_small = assumptions("initiator_receives",1,64)
    for label, f, why in (
        ("price only selected responses", lambda: CALC["evaluate"](law,too_small,request), "complete response population"),
        ("substitute the other direction", lambda: CALC["evaluate"](law,request,response), "wrong receive correspondence"),
        ("different scheduler budget", lambda: CALC["evaluate"]({**law,"budget":{}},response,request), "resource budget"),
    ):
        try:
            f()
        except ValueError as error:
            assert why in str(error), label
        else:
            raise ValueError("accepted " + label)
    altered = deepcopy(law)
    altered["trials"][4]["calls"][0][-1]["event"]["fields"][12]="different plaintext"
    changed = CALC["assess"](altered)
    assert changed["other"]==0 and (changed["divergence"]>expected["divergence"] or changed["response"]>expected["response"])
    return {"masses":expected,"queries_charged_on":"total","illustrative_selected_upper":"7/16","production_probability":None}
