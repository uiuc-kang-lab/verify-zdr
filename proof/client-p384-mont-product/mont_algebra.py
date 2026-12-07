"""Mathematical cuts joining the exact radix-2^64 machine rows."""
from words import solve
from mont_trace import B,R,series

def integers(*names):return ['(declare-const '+n+' Int)' for n in names]
def bounds(x,maximum):return f'(and (<= 0 {x}) (< {x} {maximum}))'
def eq(a,b):return f'(= {a} {b})'

def cancel(solver,m,n0):
    lo=m%B
    if not 0<=n0<B or (lo*n0+1)%B:raise ValueError('invalid negative inverse word')
    multiple=(lo*n0+1)//B
    # q,z,l are the real unsigned low product words. The auxiliary integer
    # h is the corresponding high part of m_low*q. k is from z*n0.
    decl=integers('z','q','l','h','k')
    facts=[bounds(x,B) for x in ('z','q','l')]+[
        eq(f'(* {n0} z)',f'(+ q (* {B} k))'),eq(f'(* {lo} q)',f'(+ l (* {B} h))')]
    witness=f'(- (* {multiple} z) (* {lo} k) h)'
    solve(solver,'QF_LIA',decl,facts,eq('(+ z l)',f'(* {B} {witness})'))
    solve(solver,'QF_LIA',integers('z','l','h'),[bounds('z',B),bounds('l',B),eq('(+ z l)',f'(* {B} h)')],
          eq('(+ z l)',f'(ite (= z 0) 0 {B})'))

def composition(solver,m):
    # Establish the numeric bound for the fully assembled row, preserving its
    # seventh word until the final single subtraction.
    solve(solver,'QF_NIA',integers('a','d'),[bounds('a',m),bounds('d',B)],
          f'(and (<= 0 (* a d)) (<= (* a d) {(m-1)*(B-1)}))')
    facts=[bounds('old',2*m),bounds('q',B),bounds('ad',(m-1)*(B-1)+1),
           eq(f'(* {B} new)',f'(+ old ad (* {m} q))')]
    solve(solver,'QF_LIA',integers('old','q','new','ad'),facts,bounds('new',2*m))
    # P_j denotes the product A*digit_j from the machine word pairing; the
    # distributive law interprets the radix expansion for arbitrary A.
    solve(solver,'QF_NIA',integers('a','d','h'),[],eq(f'(* a (+ d (* {B} h)))',f'(+ (* a d) (* {B} a h))'))
    dnames=[f'd{i}' for i in range(6)];qs=[f'q{i}' for i in range(6)];ts=[f't{i}' for i in range(7)]
    relation=[eq('t0','0')]+[eq(f'(* {B} t{i+1})',f'(+ t{i} {dnames[i]} (* {m} {qs[i]}))') for i in range(6)]
    solve(solver,'QF_LIA',integers(*dnames,*qs,*ts),relation,eq(f'(* {R} t6)',f'(+ {series(dnames)} (* {m} {series(qs)}))'))
    corrected=f'(ite (< t {m}) t (- t {m}))'
    solve(solver,'QF_LIA',integers('t'),[bounds('t',2*m)],bounds(corrected,m))
    rinv=pow(R,-1,m);j=(R*rinv-1)//m
    if R*rinv!=1+m*j:raise ValueError('non-invertible Montgomery radix')
    facts=[eq(f'(* {R} t)',f'(+ product (* {m} q))'),eq('t',f'(+ z (* {m} k))')]
    w=f'(+ (* {j} t) k (* {-rinv} q))'
    solve(solver,'QF_LIA',integers('t','product','q','z','k'),facts,eq(f'(* {rinv} product)',f'(+ z (* {m} {w}))'))
    solve(solver,'QF_LIA',integers('x','z','w'),[eq('x',f'(+ z (* {m} w))'),bounds('z',m)],eq(f'(mod x {m})','z'))
    return rinv

def handoffs(solver,m):
    # Explicitly instantiate all six digit products; no independence of
    # limbs, equal operands or cancellation digits is required.
    words=[f'v{i}' for i in range(6)]
    solve(solver,'QF_NIA',integers('d',*words),[],
          eq(f'(* d {series(words)})',series([f'(* d {w})' for w in words])))
    solve(solver,'QF_LIA',integers('low','hi'),[bounds('low',R),bounds('hi',B),
          bounds(f'(+ low (* {R} hi))',2*m)],bounds('hi',2))
    # A< M is needed for the single-subtraction range. At encoding the
    # independently supplied second operand must be the actual R^2 residue.
    rinv=pow(R,-1,m);rr=R**2%m
    k=(rr*rinv-R)//m
    require_equal=eq(f'(* a {rr*rinv})',f'(+ (* a {R}) (* {m*k} a))')
    solve(solver,'QF_LIA',integers('a'),[],require_equal)
    return rr
