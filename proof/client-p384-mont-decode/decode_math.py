"""Integer lifting and bounds for the physically shifted seven-word update."""
from mont_algebra import integers,bounds,eq
from mont_trace import B,R,series
from words import solve

def local(solver,m,j):
    old=[f'w{i}' for i in range(12)]
    new=[f'v{i}' for i in range(7)]
    k=B**j
    before=f'(+ {series(old)} (* {R*k} cold))'
    after=f'(+ {series([*old[:j],*new,*old[j+7:]])} (* {R*B*k} cnew))'
    facts=[eq(f'(+ {series(new[:6])} (* {R} h))',f'(+ {series(old[j:j+6])} (* {m} q))'),
           eq(f'(+ {new[6]} (* {B} cnew))',f'(+ {old[j+6]} h cold)')]
    solve(solver,'QF_LIA',integers(*old,*new,'cold','cnew','q','h'),facts,
          eq(after,f'(+ {before} (* {m*k} q))'))

def global_result(solver,m):
    n0=(-pow(m,-1,B))%B
    # The actual q is the low product word. The six-word multiply-add
    # computes the exact window update, so its returned low word is zero.
    k=(1+m*n0)//B
    assert k*B==1+m*n0
    facts=[eq('q',f'(- (* {n0} z) (* {B} h))'),
           eq(f'(+ low (* {B} u))',f'(+ z (* {B} v) (* {m} q))'),bounds('low',B)]
    witness=f'(- (+ (* {k} z) v) (* {m} h) u)'
    solve(solver,'QF_LIA',integers('q','z','h','low','u','v'),facts,eq('low',f'(* {B} {witness})'))
    solve(solver,'QF_LIA',integers('low','w'),[eq('low',f'(* {B} w)'),bounds('low',B)],eq('low','0'))
    # Six actual windows. The cleared low half means the final physical
    # integer is R*(high + finalcarry*R).
    qs=[f'q{i}' for i in range(6)];ts=[f't{i}' for i in range(7)]
    facts=[eq('t0','x'),eq('t6',f'(* {R} cand)')]+[eq(ts[i+1],f'(+ {ts[i]} (* {m*B**i} {qs[i]}))') for i in range(6)]
    solve(solver,'QF_LIA',integers('x','cand',*qs,*ts),facts,eq(f'(* {R} cand)',f'(+ x (* {m} {series(qs)}))'))
    solve(solver,'QF_LIA',integers(*qs),[bounds(q,B) for q in qs],bounds(series(qs),R))
    rel=[bounds('x',R*R),bounds('q',R),eq(f'(* {R} cand)',f'(+ x (* {m} q))')]
    solve(solver,'QF_LIA',integers('x','q','cand'),rel,bounds('cand',R+m))
    solve(solver,'QF_LIA',integers('x','q','cand'),rel+[bounds('x',R*m)],bounds('cand',2*m))
    # BF is the borrow of S−M (separate native proof). Pairs (0,0),
    # (0,1),(1,1) cover the actual carry and borrow. (1,0) is unreachable.
    facts=[bounds('c',2),bounds('s',R),bounds('cand',R+m),eq('cand',f'(+ s (* {R} c))'),
           eq('bf',f'(ite (< s {m}) 1 0)'),eq('diff',f'(+ (- s {m}) (* {R} bf))'),
           eq('z','(ite (and (= c 0) (= bf 1)) s diff)')]
    solve(solver,'QF_LIA',integers('c','s','cand','bf','diff','z'),facts,
          f'(and (not (and (= c 1) (= bf 0))) {bounds("z",R)} (= z (ite (< cand {m}) cand (- cand {m}))))')
    solve(solver,'QF_LIA',integers('cand','z'),[bounds('cand',2*m),eq('z',f'(ite (< cand {m}) cand (- cand {m}))')],bounds('z',m))
    rinv=pow(R,-1,m);v=(rinv*R-1)//m;assert v*m+1==rinv*R
    hypothesis=[eq(f'(* {R} cand)',f'(+ x (* {m} q))'),eq('cand',f'(+ z (* {m} b))')]
    w=f'(+ b (* {v} cand) (* {-rinv} q))'
    solve(solver,'QF_LIA',integers('cand','x','q','z','b'),hypothesis,eq(f'(* {rinv} x)',f'(+ z (* {m} {w}))'))
    solve(solver,'QF_LIA',integers('a','z','w'),[eq('a',f'(+ z (* {m} w))'),bounds('z',m)],eq(f'(mod a {m})','z'))

def physical_composition(solver,m):
    """Join all six observed updates on one succession of twelve-word buffers."""
    ws=[[f'u{j}_{i}' for i in range(12)] for j in range(7)]
    carries=[f'cc{j}' for j in range(7)];qs=[f'qq{j}' for j in range(6)]
    decl=integers(*[w for state in ws for w in state],*carries,*qs)
    facts=[eq(carries[0],'0')]
    for j in range(6):
        old=ws[j];new=ws[j+1]
        # The reached memory postcondition preserves all words outside the
        # seven-word update, and the cancellation lemma zeros the first.
        facts.extend(eq(new[i],old[i]) for i in range(12) if i<j or i>j+6)
        facts.append(eq(new[j],'0'))
        before=f'(+ {series(old)} (* {B**(6+j)} {carries[j]}))'
        after=f'(+ {series(new)} (* {B**(7+j)} {carries[j+1]}))'
        facts.append(eq(after,f'(+ {before} (* {m*B**j} {qs[j]}))'))
    physical=f'(+ {series(ws[6][6:])} (* {R} {carries[6]}))'
    expected=f'(+ {series(ws[0])} (* {m} {series(qs)}))'
    low=' '.join(eq(v,'0') for v in ws[6][:6])
    solve(solver,'QF_LIA',decl,facts,f'(and {low} (= (* {R} {physical}) {expected}))')
