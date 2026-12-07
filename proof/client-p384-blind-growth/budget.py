"""Lift positive native requests to a uniform bound for the six composed operations."""
import subprocess


def verify(solver, shapes, field, square, encode):
    # The lambda, Z, working coordinate, X and Y are distinct live output
    # objects. Squaring creates the working coordinate; cubing reuses it.
    sequence = [(encode,"lambda"),(field,"z"),(square,"work"),(field,"x"),(field,"work"),(field,"y")]
    variables = ["lambda","z","work","x","y","product"]
    lines = ["(set-logic QF_LIA)"]
    for label in variables:
        lines.append(f"(declare-const initial_{label} Int)")
        lines.append(f"(assert (<= 0 initial_{label}))")
    capacities = {v:"initial_"+v for v in variables}
    moves, sizes = [], []
    def define(name, body):
        lines.append(f"(define-fun {name} () Int {body})")
        return name
    for step,(entry,label) in enumerate(sequence):
        options = sorted({tuple((role,n) for role,n in req) for _,req in shapes[entry].values()})
        # This generally admits more width sequences than numerical arithmetic;
        # every actually reached native request sequence is among the options.
        tag = f"route_{step}"
        lines.extend([f"(declare-const {tag} Int)",f"(assert (and (<= 0 {tag}) (< {tag} {len(options)})))"])
        for req in options:
            if [n for k,n in req if k=="output"] != [6] or req[-1] != ("output",6):
                raise ValueError("unexpected result growth request")
            product = [n for k,n in req if k=="product"]
            if product and not (len(product)<=2 and product[-1]==12 and all(0<=n<=12 for n in product)):
                raise ValueError("unexpected product growth requests")
            if any(k not in ("output","product") for k,_ in req):
                raise ValueError("unknown allocation target")
        def event(role, wanted, suffix):
            old = capacities[role]
            grow = f"(< {old} {wanted})"
            moves.append(define("moves_"+suffix, f"(ite {grow} 1 0)"))
            sizes.append(define("limbs_"+suffix, f"(ite {grow} {wanted} 0)"))
            capacities[role]=define("cap_"+suffix, f"(ite {grow} {wanted} {old})")
        for i in range(2):
            demand = "0"
            for j, option in reversed(list(enumerate(options))):
                q = [n for k,n in option if k=="product"]
                # Absent requests are zero and cannot grow any valid object.
                val = q[i] if i < len(q) else 0
                demand=f"(ite (= {tag} {j}) {val} {demand})"
            event("product",define(f"product_{step}_{i}",demand),f"p_{step}_{i}")
        event(label,6,f"d_{step}")
    def total(names):return "(+ "+" ".join(names)+")"
    deficiency=total([f"(ite (< initial_{role} 6) 1 0)" for role in variables[:-1]])
    scratch="(ite (< initial_product 12) 2 0)"
    claim=f"(and (<= {total(moves)} (+ {deficiency} {scratch})) (<= {total(moves)} 7) (<= {total(sizes)} 53))"
    def query(extra):
        proc=subprocess.run([solver,"-in"],input="\n".join([*lines,*extra,"(check-sat)"]),
                            text=True,capture_output=True,timeout=60,check=True)
        return proc.stdout.strip()
    if query([])!="sat" or query([f"(assert (not {claim}))"])!="unsat":
        raise ValueError("uniform six-operation limb allocation budget failed")
    # One permitted request transcript reaches both ceilings. This checks that
    # an off-by-one smaller bound is rejected by the resource abstraction.
    witness = f"(and (= {total(moves)} 7) (= {total(sizes)} 53))"
    if query([f"(assert {witness})"]) != "sat":
        raise ValueError("missing positive abstract budget witness")
    return {"abstract_bound_attained": True, "maximum_new_limb_allocations":7,"maximum_sum_new_limb_bytes":424,
            "maximum_output_moves_per_object":1,"maximum_total_product_moves":2}
