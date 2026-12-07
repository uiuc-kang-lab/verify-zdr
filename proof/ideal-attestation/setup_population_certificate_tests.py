"""Executable and adversarial checks for the version-1 exact population witness."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from itertools import permutations, product
import json
from math import lcm
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import setup_population_certificate as cert
from setup_population_certificate_data import canonical, endpoint, mark


def row(attempts, *, history=None, end="Limit", gate=True, key=0, weight=1, words=()):
    return dict(attempts=attempts, history=attempts if history is None else history, end=end,
                handoff=gate, weight=weight, residual=dict(snapshot={"epoch":1}, challenger=key, words=list(words)))


def population(left, right, limit=1, bits=1, strict=False):
    return dict(version=1, limit=limit, suffix_bits=bits, strict=strict, left=left, right=right)


def fractional():
    left = [row(["a"], key=k) for k in (0,1,2)] + [row(["b"], gate=False, key=7)]
    right = [row(["a"], key=1, weight=2), row(["b"], gate=False, key=8, weight=2)]
    return population(left, right)


def node(c, path):
    return next(n for n in c["nodes"] if n["path"]==path)


def exhaustive(p):
    """Enumerate one-step integer transports by permutations at each normalized fiber."""
    def best(x, y, depth, remaining):
        # x/y contain occurrence indices, one copy per original unit.
        den=lcm(len(x),len(y))
        xl=x*(den//len(x));yr=y*(den//len(y))
        def symbol(side, i):
            r=p[side][i]
            return canonical(mark(r,depth)) if remaining else endpoint(r,p["strict"])
        ls=[symbol("left",i) for i in xl];rs=[symbol("right",j) for j in yr]
        score={}
        for m in set(ls)&set(rs):
            if not remaining:
                score[m]=(Fraction(1),Fraction(1))
            else:
                ix=[i for i in x if symbol("left",i)==m];jy=[j for j in y if symbol("right",j)==m]
                score[m]=best(ix,jy,depth+1,0 if json.loads(m)[0]=="end" else remaining-1)
        def value(perm):
            equal=Counter(a for a,b in zip(ls,perm) if a==b)
            safe=sum((w*score[a][1] for a,w in equal.items()),Fraction())/den
            public=sum((w*score[a][0] for a,w in equal.items()),Fraction())/den if remaining else Fraction(1)
            return public,safe
        return max(value(perm) for perm in set(permutations(rs)))
    li=[i for i,r in enumerate(p["left"]) for _ in range(r["weight"])]
    ri=[i for i,r in enumerate(p["right"]) for _ in range(r["weight"])]
    a,b=best(li,ri,0,p["limit"]+1)
    return len(li)*(1-a),len(li)*(a-b)


class PopulationTests(unittest.TestCase):
    def test_fractional_and_strict(self):
        p=fractional();c=cert.construct(p)
        self.assertEqual(c["report"],dict(total_weight=4,scale=3,refined_public=3,refined_residual=4,
                                           suffix_tickets=2,budget=5,locally_maximal=True))
        self.assertEqual(cert.replay(p,c),cert.evaluate_witness(p,c["scale"],c["nodes"]))
        p["strict"]=True;r=cert.construct(p)["report"]
        self.assertEqual((r["refined_residual"],r["budget"]),(7,7))

    def test_full_residual_and_type_tag(self):
        left=row([True],words=(5,4));right=deepcopy(left);p=population([left],[right])
        for key in ("snapshot","challenger","words"):
            r=deepcopy(right)
            r["residual"][key]={"epoch":2} if key=="snapshot" else 1 if key=="challenger" else [4,5]
            self.assertEqual(cert.construct(population([left],[r]))["report"]["refined_residual"],1)
        p["right"][0]["attempts"]=[1]
        self.assertEqual(cert.construct(p)["report"]["refined_public"],1)
        self.assertNotEqual(canonical(False),canonical(0))

    def test_empty_and_zero_rows(self):
        for p in (population([],[],limit=0),population([row([],gate=False,weight=0)],[],limit=0)):
            c=cert.construct(p)
            self.assertEqual(c["nodes"],[]);self.assertEqual(c["report"]["budget"],0)
            c["nodes"]=[{"path":[],"matrix":[]}]
            with self.assertRaisesRegex(ValueError,"unreachable"):cert.replay(p,c)

    def test_early_end_and_stop_reason(self):
        left=row([],history=[],gate=False,end="Policy")
        for r in (row([],gate=False,end="Limit"),row(["v"],gate=True,end="Limit")):
            c=cert.construct(population([left],[r]))
            self.assertEqual(c["report"]["refined_public"],1);self.assertEqual(len(c["nodes"]),1)
        a=row([],gate=False);b=deepcopy(a);p=population([a],[b],limit=0)
        c=cert.construct(p)
        self.assertEqual(node(c,[])["edges"][0]["left_mark"],["end","Limit",[],False])
        self.assertEqual(node(c,[0])["matrix"],[[0,0,1]])

    def test_measured_can_exceed_acquisition_horizon(self):
        p=population([row(["a"])],[row(["a","b"])])
        c=cert.construct(p)
        self.assertEqual(c["report"]["refined_public"],1)
        self.assertEqual(len(c["nodes"]),2)

    def test_decoder_gate_and_shape(self):
        p=fractional()
        for edit, expected in (
            (lambda z:z["right"][1].update(history=["a"],handoff=True),"decoded"),
            (lambda z:z["right"][0].update(handoff=False),"gates"),
            (lambda z:z["right"].append(dict(z["right"][0],end="Policy",weight=0)),"stop reasons"),
            (lambda z:z["right"][0].update(history=[]),"one decoded"),
            (lambda z:z["left"][0].update(end="Policy"),"horizon"),
            (lambda z:z["left"][0].update(weight=True),"nonnegative integer"),
            (lambda z:z["left"][0]["residual"].update(words=[1<<64]),"u64"),
            (lambda z:z["left"][0].update(weight=2),"same original"),
            (lambda z:z["left"][0].update(weight=1.0),"integers"),
        ):
            with self.subTest(expected):
                bad=deepcopy(p);edit(bad)
                with self.assertRaisesRegex(ValueError,expected):cert.validate(bad)

    def test_future_informed_split_preserves_ordinary_marginals(self):
        p=fractional();c=cert.construct(p);edges=node(c,[])["edges"]
        aa=next(e for e in edges if e["left_mark"]==["attempt","a"]==e["right_mark"])
        ab=next(e for e in edges if e["left_mark"]!=e["right_mark"])
        aa["left"][0][1]+=1;aa["left"][1][1]-=1
        ab["left"][0][1]-=1;ab["left"][1][1]+=1
        ab["left"]=[v for v in ab["left"] if v[1]]
        self.assertEqual(sum(n for _,n in aa["left"]),sum(n for _,n in aa["right"]))
        with self.assertRaisesRegex(ValueError,"conditional"):cert.replay(p,c)

    def test_noncanonical_transport_and_mismatch_pruning(self):
        a=row(["a"]);b=row(["b"]);p=population([a,b],[b,a])
        c=cert.construct(p)
        c["nodes"]=[dict(path=[],edges=[dict(left_mark=["attempt",v],right_mark=["attempt",w],
                                             left=[[i,1]],right=[[i,1]]) for i,(v,w) in enumerate((("a","b"),("b","a")))])]
        c["report"]=cert.evaluate_witness(p,1,c["nodes"])
        self.assertFalse(cert.replay(p,c)["locally_maximal"]);self.assertEqual(c["report"]["refined_public"],2)
        c["nodes"].append(dict(path=[0],matrix=[[0,0,1]]))
        with self.assertRaisesRegex(ValueError,"unreachable"):cert.replay(p,c)

    def test_duplicate_positive_mark_pairs_and_larger_scale(self):
        a=row([],gate=False,weight=2);p=population([a],[a],limit=0,strict=True);c=cert.construct(p)
        c["scale"]=4;edge=node(c,[])["edges"][0];edge["left"]=[[0,4]];edge["right"]=[[0,4]]
        node(c,[])["edges"].append(deepcopy(edge))
        node(c,[0])["matrix"]=[[0,0,4]];c["nodes"].append(dict(path=[1],matrix=[[0,0,4]]))
        c["nodes"].reverse();c["report"]=cert.evaluate_witness(p,4,c["nodes"])
        self.assertTrue(cert.replay(p,c)["locally_maximal"])

    def test_nonmaximal_terminal_matrix(self):
        p=population([row(["a"],key=0),row(["a"],key=1)],[row(["a"],key=1),row(["a"],key=0)])
        c=cert.construct(p);node(c,[0,0])["matrix"]=[[0,0,1],[1,1,1]]
        c["report"]=cert.evaluate_witness(p,1,c["nodes"])
        self.assertEqual(c["report"]["refined_residual"],2);self.assertFalse(cert.replay(p,c)["locally_maximal"])

    def test_claimed_report_paths_and_marginals(self):
        p=fractional()
        for edit, pattern in (
            (lambda c:c.update(population_sha256="0"*64),"identify"),
            (lambda c:c["report"].update(refined_public=0),"reported"),
            (lambda c:c["report"].update(locally_maximal=1),"reported"),
            (lambda c:c["nodes"].pop(),"missing"),
            (lambda c:c["nodes"].append(deepcopy(c["nodes"][0])),"duplicate node"),
            (lambda c:next(n for n in c["nodes"] if "matrix" in n)["matrix"].pop(),"marginals"),
            (lambda c:node(c,[])["edges"][0]["left"].append([0,1]),"duplicate"),
            (lambda c:node(c,[])["edges"][0].update(left_mark=["end","Limit",[],False]),"mark"),
        ):
            c=cert.construct(p);edit(c)
            with self.subTest(pattern),self.assertRaisesRegex(ValueError,pattern):cert.replay(p,c)

    def test_global_objective_against_independent_permutation_search(self):
        kinds=[row(["a","x"],key=0),row(["a","x"],key=1),row(["a","y"],key=0),row(["b","z"],key=0)]
        tables=[list(weights) for weights in product(range(3),repeat=4) if sum(weights)==2]
        for l,r in product(tables,repeat=2):
            p=population([dict(v,weight=w) for v,w in zip(kinds,l)],
                         [dict(v,weight=w) for v,w in zip(kinds,r)],limit=2)
            out=cert.construct(p)["report"];s=out["scale"]
            self.assertEqual((Fraction(out["refined_public"],s),Fraction(out["refined_residual"],s)),exhaustive(p))

    def test_exact_large_weights_canonical_fields_and_cycles(self):
        huge=10**150
        p=population([row(["a"],weight=huge,key={"z":0,"a":False})],
                     [row(["a"],weight=huge,key={"a":False,"z":0})])
        c=cert.construct(p)
        self.assertEqual(c["report"]["total_weight"],huge)
        self.assertEqual(c["report"]["budget"],0)
        reordered={k:p[k] for k in reversed(p)}
        self.assertEqual(cert.replay(reordered,c),c["report"])
        broken=[];broken.append(broken);p["left"][0]["attempts"]=[broken]
        with self.assertRaisesRegex(ValueError,"cyclic"):cert.validate(p)

    def test_cli_and_strict_loading(self):
        script=Path(__file__).with_name("setup_population_certificate.py")
        with tempfile.TemporaryDirectory() as td:
            src=Path(td)/"input";cfile=Path(td)/"certificate"
            for bad in ('{"a":0,"a":1}','{"v":NaN}','{"v":1.0}'):
                src.write_text(bad)
                with self.assertRaises(ValueError):cert.load_json(src)
            src.write_text(json.dumps(fractional()))
            built=subprocess.run([sys.executable,str(script),"build",str(src)],capture_output=True,check=True)
            cfile.write_bytes(built.stdout)
            out=subprocess.run([sys.executable,str(script),"verify",str(src),str(cfile)],capture_output=True,check=True)
            self.assertEqual(json.loads(out.stdout),cert.load_json(cfile)["report"])
            cfile.write_text("{}")
            bad=subprocess.run([sys.executable,str(script),"verify",str(src),str(cfile)],capture_output=True)
            self.assertNotEqual(bad.returncode,0);self.assertFalse(bad.stdout)


if __name__=="__main__":
    unittest.main()
