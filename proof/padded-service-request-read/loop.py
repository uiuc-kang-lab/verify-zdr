"""Translate the selected linked IO-return blocks into bit-vector postconditions."""
import re
import subprocess


def number(n):
    return f'(_ bv{n} 64)'


def compare(solver,ops,pc,start,repeat,complete,stop,total_reg,total_value,mutate=None):
    states=[(start,{'x0':'tag','x1':'amount','x22':'offset',total_reg:'total'},None,'true',0)]
    claims=[]
    visited=set()
    while states:
        pos,regs,cmp,path,depth=states.pop()
        if pos in (repeat,complete,stop):
            phase={repeat:'retry',complete:'done',stop:'stopped'}[pos]
            claims.append(f'(=> {path} (and {phase} (= {regs["x22"]} after)))')
            continue
        if depth>14:raise ValueError('cycle outside designated IO cut')
        op,args=ops[pos]
        if mutate and pos==mutate[0]:op,args=mutate[1:]
        visited.add(pos)
        fields=args.split(', ')
        def val(a):return number(int(a[1:],0)) if a.startswith('#') else regs[a]
        if op in ('cbz','cbnz'):
            cond=f'(= {val(fields[0])} {number(0)})'
            if op=='cbnz':cond=f'(not {cond})'
        elif op in ('b.eq','b.ne','b.lo','b.hs'):
            a,b=cmp
            cond={'b.eq':f'(= {a} {b})','b.ne':f'(distinct {a} {b})','b.lo':f'(bvult {a} {b})','b.hs':f'(bvuge {a} {b})'}[op]
        elif op=='cmp':
            states.append((pos+4,regs,(val(fields[0]),val(fields[1])),path,depth+1))
            continue
        elif op=='add':
            regs=dict(regs);regs[fields[0]]=f'(bvadd {val(fields[1])} {val(fields[2])})'
            states.append((pos+4,regs,cmp,path,depth+1))
            continue
        else:raise ValueError((hex(pos),op,args))
        dest=int(fields[-1][1:],0)-pc
        states.extend([(dest,regs,cmp,f'(and {path} {cond})',depth+1),
                       (pos+4,regs,cmp,f'(and {path} (not {cond}))',depth+1)])
    vc=f"""(set-logic QF_BV)
(declare-const offset (_ BitVec 64))(declare-const amount (_ BitVec 64))(declare-const tag (_ BitVec 64))
(define-fun total () (_ BitVec 64) {number(total_value)})
(assert (bvult offset total))
(assert (or (= tag {number(0)}) (= tag {number(1)}) (= tag {number(2)})))
(assert (=> (= tag {number(0)}) (bvule amount (bvsub total offset))))
(define-fun progress () Bool (and (= tag {number(0)}) (distinct amount {number(0)})))
(define-fun after () (_ BitVec 64) (ite progress (bvadd offset amount) offset))
(define-fun retry () Bool (or (= tag {number(1)}) (and progress (bvult after total))))
(define-fun done () Bool (and progress (= after total)))
(define-fun stopped () Bool (or (= tag {number(2)}) (and (= tag {number(0)}) (= amount {number(0)}))))
(assert (not (and {' '.join(claims)})))
(check-sat)"""
    return subprocess.check_output([solver,'-in'],input=vc,text=True).strip(),len(visited)
