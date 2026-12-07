"""Compute and prove exact whole-second bounds for every supported CA bundle length."""
import hashlib
import subprocess

UINT64_MAX=2**64-1
MAX_SECONDS=UINT64_MAX//1000


def query(count, bad_rounding=False, exclude_last=False):
    roles=range(count+1)  # CAs followed by the separate signing leaf
    names=["t","s",*(v+str(i) for i in roles for v in ("begin","end"))]
    lines=["(set-logic QF_LIA)","(set-option :timeout 15000)",
           "(define-fun largest ((a Int) (b Int)) Int (ite (>= a b) a b))",
           "(define-fun smallest ((a Int) (b Int)) Int (ite (<= a b) a b))"]
    for name in names:
        lines.extend([f"(declare-const {name} Int)",f"(assert (and (<= 0 {name}) (<= {name} {UINT64_MAX})))"])
    # ceil((t-30000)/1000) is floor((t-30000+999)/1000), even near the epoch.
    adjustment=0 if bad_rounding else 999
    lines.extend([f"(define-fun L0 () Int (largest 0 (div (+ (- t 30000) {adjustment}) 1000)))",
                  f"(define-fun H0 () Int (smallest {MAX_SECONDS} (div (+ t 300000) 1000)))"])
    for i in roles:
        lines.extend([f"(define-fun L{i+1} () Int (largest L{i} begin{i}))",
                      f"(define-fun H{i+1} () Int (smallest H{i} end{i}))"])
    original=["(> t 0)",f"(<= (* s 1000) {UINT64_MAX})","(<= t (+ (* s 1000) 30000))",
              "(<= (* s 1000) (+ t 300000))",
              *(f"(<= begin{i} s end{i})" for i in roles)]
    final=count if exclude_last else count+1
    lines.extend(["(assert (not (= (and "+" ".join(original)+")",
                  f"                (and (> t 0) (<= L{final} s H{final})))))","(check-sat)"])
    return "\n".join(lines)+"\n"


def proofs(z3):
    def solve(program):
        run=subprocess.run([z3,"-in"],input=program,capture_output=True,text=True,check=True,timeout=20)
        if run.stderr or run.stdout.strip() not in ("sat","unsat"):
            raise ValueError("missing definite integer solver judgement: "+run.stdout)
        return run.stdout.strip()
    programs=[query(n) for n in range(1,17)]
    if any(solve(p)!="unsat" for p in programs):
        raise ValueError("claimed native date intersection is not exact")
    if solve(query(1,bad_rounding=True))!="sat" or solve(query(1,exclude_last=True))!="sat":
        raise ValueError("integer bound negative control did not find a counterexample")
    return {"supported_ca_counts":list(range(1,17)),"separate_leaf":True,"upper_second_limit":MAX_SECONDS,
            "smt_programs_sha256":[hashlib.sha256(p.encode()).hexdigest() for p in programs],
            "semantic_controls":["round_prematurely","omit_signing_leaf"]}


def bounds(timestamp,validity):
    if not 0<timestamp<=UINT64_MAX or not validity:
        raise ValueError("a nonzero u64 timestamp and parsed validity pairs are required")
    return [max(0,(timestamp-30000+999)//1000,*(a for a,_ in validity)),
            min(MAX_SECONDS,(timestamp+300000)//1000,*(b for _,b in validity))]
