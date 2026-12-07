"""Check the complete outer expression against the evaluator's monomial decomposition."""
import ast
import subprocess
from conclusion import risk


def product(factors):
    if not factors:
        return "1"
    if len(factors)==1:
        return factors[0]
    return "(* "+" ".join(factors)+")"


def original(node):
    if isinstance(node,ast.Name):
        return node.id
    if isinstance(node,ast.Constant) and type(node.value) is int:
        return str(node.value)
    if isinstance(node,ast.BinOp):
        if isinstance(node.op,ast.Pow) and isinstance(node.right,ast.Constant) and node.right.value==2:
            return product([original(node.left)]*2)
        if isinstance(node.op,(ast.Add,ast.Mult)):
            token="+" if isinstance(node.op,ast.Add) else "*"
            return f"({token} {original(node.left)} {original(node.right)})"
    raise ValueError("unsupported operation in original CV bound")


def solver_check(z3,expression,mutation=None):
    calls,tree=risk.parse_outer(expression)
    terms=list(risk.terms_for(tree,calls))
    if mutation=="drop_reciprocal":
        terms=[t for t in terms if calls[t[2]]!=risk.RECIPROCAL]
    elif mutation=="halve_collision":
        pos=next(i for i,t in enumerate(terms) if t[0]>1 and calls[t[2]].startswith("Pcoll1rand("))
        c,p,l=terms[pos]
        terms[pos]=(c//2,p,l)
    names=[f"count_{i}" for i in range(len(risk.COUNTS))]+[f"leaf_{i}" for i in range(len(calls))]
    monomials=[product([str(c),*(f"count_{i}" for i,k in powers for _ in range(k)),f"leaf_{l}"])
               for c,powers,l in terms]
    script=["(set-logic QF_NRA)",*(f"(declare-const {v} Real)" for v in names)]
    if mutation:
        script.extend(f"(assert (= {v} 1))" for v in names)
    script.extend([f"(assert (distinct {original(tree)} (+ {' '.join(monomials)})))",
                   "(check-sat-using (then (using-params simplify :som true) smt))"])
    p=subprocess.run([z3,"-in","-smt2"],input="\n".join(script),text=True,capture_output=True,check=True,timeout=30)
    expected="sat" if mutation else "unsat"
    if p.stdout.strip()!=expected or p.stderr:
        raise ValueError("unexpected polynomial check: "+p.stdout+p.stderr)
    return {"outcome":expected,"coefficient_and_leaf_sort":"Real","call_variables":len(calls),"monomials":len(terms)}
