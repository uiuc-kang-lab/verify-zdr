"""Independent prefix vectors and semantic controls for the finite kernel evaluator."""
import copy
from pathlib import Path
import tempfile
import unittest

import measured_application_vectors as published
from measured_prefix_kernel import evaluate, verify_right
from setup_population_certificate_data import canonical, load_json


def dest(state, event):
    return {"state": state, "event": event}


def edge(left, right, weight):
    return {"left": dest(*left), "right": dest(*right), "weight": weight}


def row(state, action, *outcomes):
    return {"state": state, "action": action, "outcomes": list(outcomes)}


def no_steps():
    return {"version": 1, "width": 0, "steps": 0,
            "starts": [{"state": True, "history": [], "weight": 1},
                       {"state": 1, "history": [], "weight": 3}],
            "policy": [], "kernel": [], "gate": [{"history": [], "handoff": False}]}


def example():
    # Literal JSON null is the action at the first history. A protected
    # mismatch uses True and 1 as different private states at the same public
    # history; the own repairs below even reconverge at a common endpoint.
    model = {"version": 1, "width": 4, "steps": 3,
             "starts": [{"state": "root", "history": [], "weight": 3},
                        {"state": {"unused": True}, "history": [1, 2], "weight": 0}],
             "policy": [{"history": [], "action": None},
                        {"history": ["ready"], "stop": True},
                        {"history": ["retry"], "action": 0},
                        {"history": ["retry", "stop"], "stop": True},
                        {"history": ["retry", "again"], "action": "tick"},
                        {"history": ["same"], "action": "repair"},
                        {"history": ["same", "joined"], "stop": True},
                        {"history": [True], "stop": True},
                        {"history": [1], "action": 1},
                        {"history": [1, "await"], "action": "tick"}],
             "kernel": [
                 row("root", None, edge((0, "ready"), (0, "ready"), 1),
                     edge((1, "retry"), (1, "retry"), 1),
                     edge((True, "same"), (1, "same"), 1),
                     edge((9, True), (9, 1), 1),
                     edge((9, "outside"), (7, "absent"), 0)),
                 row(1, 0, edge((2, "stop"), (2, "stop"), 2),
                     edge((3, "again"), (3, "again"), 2)),
                 row(3, "tick", edge((1, "done"), (1, "done"), 3),
                     edge((45, "late"), (46, "late"), 1)),
                 row(True, "repair", edge((10, "joined"), (99, "unselected"), 4)),
                 row(1, "repair", edge((98, "unselected"), (10, "joined"), 4)),
                 row(9, 1, edge((97, "unselected"), (12, "await"), 4)),
                 row(12, "tick", edge((94, "unselected"), (13, "awake"), 4))],
             "gate": [
                 {"history": ["ready"], "handoff": True},
                 {"history": ["retry", "stop"], "handoff": False},
                 {"history": ["retry", "again", "done"], "handoff": True},
                 {"history": ["retry", "again", "late"], "handoff": False},
                 {"history": ["same", "joined"], "handoff": True},
                 {"history": [True], "handoff": False},
                 {"history": [1, "await", "awake"], "handoff": True}]}
    result = evaluate(model, project=False)
    model["extract"] = {}
    for arm in ("left", "right"):
        model["extract"][arm] = [
            {"state": p["state"], "history": p["history"],
             "residual": {"snapshot": {"name": p["state"]}, "challenger": [arm, p["state"]],
                          "words": [len(p["history"]), 3, 1 << 63]}} for p in result["actual"][arm]]
    return model


def raw(rows):
    return {canonical([r["state"], r["history"]]): r["weight"] for r in rows}


def certificate_row(r):
    return {**r, "attempts": list(r["history"]), "end": "Limit"}


class KernelReplay(unittest.TestCase):
    def test_actual_counts_first_difference_and_reconvergence(self):
        report = evaluate(example())
        self.assertEqual((report["total"], report["matched_open"], report["matched_closed"], report["bad"]),
                         (192, 66, 24, 102))
        self.assertEqual(report["first_difference"], {"public": 48, "protected_only": 54})
        self.assertEqual(report["first_difference_by_step"],
                         [{"step": 1, "cause": "protected_only", "weight": 48},
                          {"step": 1, "cause": "public", "weight": 48},
                          {"step": 3, "cause": "protected_only", "weight": 6}])
        base = {canonical([0, ["ready"]]): 48, canonical([2, ["retry", "stop"]]): 24,
                canonical([1, ["retry", "again", "done"]]): 18}
        self.assertEqual(raw(report["matched_endpoints"]), base)
        self.assertEqual(raw(report["actual"]["left"]), {**base, canonical([10, ["same", "joined"]]): 48,
                         canonical([9, [True]]): 48, canonical([45, ["retry", "again", "late"]]): 6})
        self.assertEqual(raw(report["actual"]["right"]), {**base, canonical([10, ["same", "joined"]]): 48,
                         canonical([13, [1, "await", "awake"]]): 48, canonical([46, ["retry", "again", "late"]]): 6})
        for arm in ("left", "right"):
            self.assertEqual(sum(r["weight"] for r in report["projected"][arm]), 192)
            self.assertTrue(verify_right(report, arm, list(map(certificate_row, report["projected"][arm]))))

    def test_published_tape_enumerator(self):
        # The upstream fixture literally enumerates each uniform ticket tape
        # and projects its selected column. No evaluator table drives it.
        starts = published.STARTS
        for depth in range(4):
            histories = {h for _, h, _ in starts}
            policy, kernel, gate = [], {}, []
            frontier = histories
            for _ in range(depth):
                nxt = set()
                for h in frontier:
                    if h[-1] in ("ready", "deny"):
                        continue
                    nxt.update(h+(value,) for value in ("ready", "deny", "retry"))
                histories = histories | nxt
                frontier = nxt
            for h in sorted(histories):
                terminal = h[-1] in ("ready", "deny")
                policy.append({"history": list(h), **({"stop": True} if terminal else {"action": h[-1]})})
                gate.append({"history": list(h), "handoff": h[-1] == "ready"})
                if not terminal:
                    for state in range(1, 5):
                        kernel[state, h[-1]] = row(state, h[-1], *(edge(l, r, m) for l, r, m in published.columns(state,h)))
            m = dict(version=1, width=published.WIDTH, steps=depth, policy=policy, kernel=list(kernel.values()), gate=gate,
                     starts=[dict(state=s, history=list(h), weight=w) for s,h,w in starts])
            got = evaluate(m, project=False)
            def converted(xs):
                return {canonical([s,list(h)]): w for (s,h),w in xs.items() if w}
            good, bad = published.matched(starts,depth)
            self.assertEqual(raw(got["matched_endpoints"]),converted(good))
            self.assertEqual(got["bad"],sum(bad.values()))
            for i, arm in enumerate(("left", "right")):
                self.assertEqual(raw(got["actual"][arm]),converted(published.actual(i,depth,starts)))
            self.assertEqual(got["total"],sum(w for _,_,w in starts)*published.WIDTH**depth)

    def test_null_support_and_early_stop(self):
        m = no_steps()
        r = evaluate(m)
        self.assertEqual((r["total"],r["matched_closed"],r["projected"]), (4,4,None))
        self.assertEqual(len(r["matched_endpoints"]),2)
        self.assertEqual(raw(r["actual"]["left"]), {canonical([True,[]]):1,canonical([1,[]]):3})
        m["steps"] = 2
        m["gate"] = []
        self.assertEqual(evaluate(m)["total"],0)
        m.update(width=2, steps=120, policy=[{"history":[],"stop":True}], gate=[{"history":[],"handoff":False}])
        self.assertEqual(evaluate(m)["matched_closed"],4*2**120)
        m["starts"] = []
        m["policy"] = []
        m["gate"] = []
        self.assertEqual(evaluate(m,project=True)["projected"],{"left":[],"right":[]})

    def test_mixed_scope_and_exact_comparison(self):
        m = example()
        closed = {canonical(r["history"]) for r in m["gate"] if not r["handoff"]}
        m["extract"]["right"] = [r for r in m["extract"]["right"] if canonical(r["history"]) not in closed]
        with self.assertRaisesRegex(ValueError,"extract.right"):
            evaluate(m)
        got = evaluate(m,strict={"left":True,"right":False})
        rows = copy.deepcopy(got["projected"]["right"])
        for r in rows:
            if not r["handoff"]:
                r["residual"] = {"snapshot":False,"challenger":None,"words":[123]}
        # A different row decomposition of one original atom has the same law.
        rows[0]["weight"] -= 1
        rows.append({**rows[0],"weight":1})
        self.assertTrue(verify_right(got,"right",rows,strict=False))
        with self.assertRaisesRegex(ValueError,"strict measured projection"):
            verify_right(got,"right",rows)
        target = next(r for r in rows if r["handoff"])
        target["residual"]["words"].reverse()
        with self.assertRaisesRegex(ValueError,"differs"):
            verify_right(got,"right",rows,strict=False)
        rows = copy.deepcopy(got["projected"]["left"])
        rows[0]["weight"] *= 2
        with self.assertRaisesRegex(ValueError,"differs"):
            verify_right(got,"left",rows)

    def test_identical_history_preserves_open_protected_weights(self):
        m = no_steps()
        m["gate"][0]["handoff"] = True
        m["extract"] = {
            arm: [{"state": state, "history": [], "residual": {"snapshot": 0, "challenger": state if arm=="left" else 0,
                                                               "words": [3,5]}} for state in (True,1)]
            for arm in ("left","right")
        }
        got = evaluate(m)
        self.assertEqual((got["total"],got["matched_open"],got["bad"]),(4,4,0))
        self.assertEqual(sorted(r["weight"] for r in got["projected"]["left"]),[1,3])
        self.assertEqual([r["weight"] for r in got["projected"]["right"]],[4])
        altered = copy.deepcopy(got["projected"]["left"])
        altered[0]["weight"],altered[1]["weight"] = altered[1]["weight"],altered[0]["weight"]
        with self.assertRaisesRegex(ValueError,"differs"):verify_right(got,"left",altered,strict=False)

    def test_reachable_support_and_column_ownership(self):
        m = example()
        for key,test,needle in [
            ("policy",lambda r:canonical(r["history"])==canonical([1]),"policy decision"),
            ("kernel",lambda r:canonical(r["state"])==canonical(1) and r["action"]=="repair","kernel row"),
            ("gate",lambda r:r["history"]==[1,"await","awake"],"endpoint gate")]:
            v = copy.deepcopy(m);v[key] = [r for r in v[key] if not test(r)]
            with self.subTest(key=key),self.assertRaisesRegex(ValueError,needle):
                evaluate(v,project=False)
        v = copy.deepcopy(m)
        v["kernel"][0]["outcomes"][0]["weight"] += 1
        with self.assertRaisesRegex(ValueError,"equal width"):
            evaluate(v)
        v = copy.deepcopy(m)
        v["extract"]["right"] = [r for r in v["extract"]["right"] if r["history"]!=[1,"await","awake"]]
        with self.assertRaisesRegex(ValueError,"extract.right"):
            evaluate(v,strict=False)

    def test_strict_json_and_function_consistency(self):
        m = example()
        for field in ("version","width","steps"):
            v = copy.deepcopy(m);v[field] = True
            with self.subTest(field=field),self.assertRaises(ValueError): evaluate(v)
        for field in ("policy","gate","kernel"):
            v = copy.deepcopy(m);v[field].append(copy.deepcopy(v[field][0]))
            with self.subTest(field=field),self.assertRaisesRegex(ValueError,"duplicate function"): evaluate(v)
        v = copy.deepcopy(m)
        v["kernel"] += [row({"b":2,"a":1},"unused",edge((1,0),(1,0),4)),
                        row({"a":1,"b":2},"unused",edge((1,0),(1,0),4))]
        with self.assertRaisesRegex(ValueError,"duplicate function"):
            evaluate(v)
        v = copy.deepcopy(m);v["extract"]["left"][0]["residual"]["words"] = [True]
        with self.assertRaises(ValueError):evaluate(v)
        v = copy.deepcopy(m);v["extract"]["right"][0]["residual"]["words"] = [1<<64]
        with self.assertRaisesRegex(ValueError,"outside u64"):evaluate(v)
        v = copy.deepcopy(m);v["policy"][0] = {"history":[],"stop":1}
        with self.assertRaisesRegex(ValueError,"stop must be true"):evaluate(v)
        v = copy.deepcopy(m);v["kernel"][0]["outcomes"][0]["left"]["state"] = 1.0
        with self.assertRaises(ValueError):evaluate(v)
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder)/"model.json"
            path.write_text('{"steps":0,"steps":1}')
            with self.assertRaisesRegex(ValueError,"duplicate JSON"):load_json(path)
        # Two equal-sized populations that disagree on a JSON-typed history.
        m = no_steps();m["starts"] = [dict(state="x",history=[True],weight=1)]
        m["gate"] = [dict(history=[True],handoff=False)]
        r = evaluate(m,project=True,strict=False)
        rows = copy.deepcopy(r["projected"]["left"]);rows[0]["history"] = [1]
        with self.assertRaisesRegex(ValueError,"differs"):verify_right(r,"left",rows,strict=False)

    def test_every_gate_closed_lazy_and_forced_strict(self):
        m = example();del m["extract"]
        for g in m["gate"]:g["handoff"] = False
        report = evaluate(m)
        self.assertEqual((report["matched_open"],report["projected"]),(0,None))
        with self.assertRaisesRegex(ValueError,"extract.left"):
            evaluate(m,project=True)
        rendered = evaluate(m,project=True,strict=False)
        self.assertEqual(sum(r["weight"] for r in rendered["projected"]["right"]),report["total"])


if __name__=="__main__":
    unittest.main()
