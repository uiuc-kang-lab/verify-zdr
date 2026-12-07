"""Finite bit-length cases and telescoping of at most three actual chunks."""
from shift import P,R
import subprocess


def check(solver,lines):
    query='\n'.join(['(set-logic QF_LIA)',*lines,'(check-sat)'])
    result=subprocess.run([solver,'-in'],input=query,text=True,capture_output=True,timeout=25,check=True)
    if result.stdout.strip()!='unsat' or result.stderr:raise ValueError('arithmetic failed: '+result.stdout)


def local(solver):
    counts=0
    for remaining in (1,2,3):
        for gap in range(remaining+1):
            step=max(1,gap)
            # gap==remaining groups every smaller bit length, including zero.
            lo=0 if gap==remaining else 1<<(383-gap)
            hi=min(P-1,(1<<(384-gap))-1)
            factor=1<<step
            lines=['(declare-const x Int)',f'(assert (<= {lo} x {hi}))',
                   f'(define-fun t () Int (* {factor} x))',
                   f'(define-fun y () Int (ite (< t {P}) t (- t {P})))',
                   f'(assert (not (and (<= 0 t {2*P-1}) (distinct t {P}) '
                   f'(<= 0 y {P-1}) (= y (mod t {P})) (<= 1 {step} {remaining}) '
                   f'(= (< t {R}) {"false" if gap==0 else "true"}))))']
            check(solver,lines);counts+=1
    # The single-bit entry is unconditional. Its canonical range splits at
    # the prime's high-half boundary; it can also create seven active limbs.
    check(solver,['(declare-const x Int)',f'(assert (<= 0 x {P-1}))','(define-fun t () Int (* 2 x))',
                  f'(assert (not (and (<= 0 t {2*P-1}) (distinct t {P}) '
                  f'(= (ite (< t {P}) t (- t {P})) (mod t {P})))))'])
    return counts+1


def schedules(solver):
    def parts(n):
        if not n:yield ()
        for k in range(1,n+1):
            for tail in parts(n-k):yield (k,)+tail
    count=0
    for n in (1,2,3):
        for steps in parts(n):
            q=['(declare-const y0 Int)',f'(assert (<= 0 y0 {P-1}))']
            for j,k in enumerate(steps,1):
                q+=[f'(declare-const y{j} Int)',f'(declare-const q{j} Int)',
                    f'(assert (<= 0 y{j} {P-1}))',f'(assert (= (* {2**k} y{j-1}) (+ y{j} (* {P} q{j}))))']
            q.append(f'(assert (distinct y{len(steps)} (mod (* {2**n} y0) {P})))')
            check(solver,q);count+=1
    return count
