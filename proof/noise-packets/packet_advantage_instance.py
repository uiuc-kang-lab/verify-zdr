"""Generate the Verus statement and decomposition from the pinned CryptoVerif expression."""
import ast
from itertools import chain

import packet_advantage_inputs as risk


def sums(node):
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        return [*sums(node.left), *sums(node.right)]
    return [node]


def original(node):
    if isinstance(node, ast.Constant):
        return f'{node.value}nat'
    if isinstance(node, ast.Name):
        name, index = node.id.split('_')
        return ('q' if name == 'count' else 'v') + f'[{index}]'
    a, b = original(node.left), original(node.right)
    if isinstance(node.op, ast.Pow):
        exponent = node.right.value
        return '(' + ('*'.join([a] * exponent) or '1nat') + ')'
    operator = {ast.Add: '+', ast.Mult: '*'}[type(node.op)]
    return f'({a}{operator}{b})'


def term_code(term):
    c, powers, leaf = term
    seq = 'Seq::<(nat,nat)>::empty()' + ''.join(f'.push(({j}nat,{k}nat))' for j, k in powers)
    return f'Term{{coefficient:{c}nat,powers:{seq},leaf:{leaf}nat}}'


def generate(packet):
    calls, tree = risk.parse_outer(packet['bit_secrecy'])
    count_len, leaf_len = len(risk.COUNTS), len(calls)
    groups = sums(tree)
    argument = 'base:Seq<Term>,q:Seq<nat>,v:Seq<nat>'
    lengths = f'q.len()=={count_len} && v.len()=={leaf_len}'
    out = ['pub mod checked_packet_expression {', 'use vstd::prelude::*;', 'use crate::packet_math::*;',
           'use confined_boundary::receipt_channel_hybrid::guess;', 'verus! {',
           'proof fn small_powers(x:nat) ensures power(x,1)==x,power(x,2)==x*x {',
           'assert(power(x,0)==1);assert(power(x,1)==x*power(x,0));',
           'assert(x*1==x) by(nonlinear_arith);assert(power(x,1)==x);',
           'assert(power(x,2)==x*power(x,1));}']
    for i, group in enumerate(groups):
        terms = risk.terms_for(group, calls)
        raw = original(group)
        out += [f'pub open spec fn add_{i}(base:Seq<Term>)->Seq<Term>{{base' +
                ''.join('.push('+term_code(t)+')' for t in terms) + '}',
                f'proof fn check_{i}({argument})',
                f' requires {lengths},wf(base,q.len(),v.len()),',
                f' ensures wf(add_{i}(base),q.len(),v.len()),eval(add_{i}(base),q,v)==eval(base,q,v)+{raw},',
                '{', 'let s0=base;']
        parts = []
        for j, (coefficient, powers, leaf) in enumerate(terms):
            out += [f'let t{j}={term_code(terms[j])};', 'let p=Seq::<(nat,nat)>::empty(); assert(p.len()==0 && product(p,q)==1);']
            for n, exp in powers:
                out += [f'factor_push(p,{n},{exp},q); let p=p.push(({n}nat,{exp}nat));', f'assert(1nat*q[{n}]==q[{n}]) by(nonlinear_arith);',
                        f'small_powers(q[{n}]);']
            factors = '*'.join(chain.from_iterable([f'q[{n}]']*e for n,e in powers)) or '1nat'
            part = f'({coefficient}nat*({factors}))*v[{leaf}]'
            out += [f'assert(t{j}.powers==p);', f'assert(product(p,q)=={factors});',
                    f'assert(value(t{j},q,v)=={part});',
                    f'wf_append(s{j},t{j},q.len(),v.len()); appended(s{j},t{j},q,v);',
                    f'let s{j+1}=s{j}.push(t{j});']
            parts.append(part)
        if len(terms) > 1:
            # The sole sum in a coefficient is the collision polynomial. Keep
            # its original order when distributing the common primitive leaf.
            factors = sums(group.left)
            if not isinstance(group.op, ast.Mult) or len(factors) != len(terms):
                raise ValueError('unexpected factored sum in the outer formula')
            leaf = original(group.right)
            subtotal = None
            for part, factor in zip(parts, factors):
                f = original(factor)
                out.append(f'assert({part}==({f})*{leaf}) by(nonlinear_arith);')
                if subtotal:
                    out.append(f'vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way({leaf} as int,({subtotal}) as int,({f}) as int);')
                subtotal = f if subtotal is None else f'({subtotal}+{f})'
        else:
            out.append(f'assert(({parts[0]})=={raw}) by(nonlinear_arith);')
        out.append('}')
    out += ['pub open spec fn terms()->Seq<Term>{let s=Seq::empty();',
            *(f'let s=add_{i}(s);' for i in range(len(groups))), 's}',
            'pub open spec fn reported(q:Seq<nat>,v:Seq<nat>)->nat{'+original(tree)+'}',
            'pub proof fn selected(q:Seq<nat>,v:Seq<nat>)',
            f' requires {lengths}, ensures wf(terms(),q.len(),v.len()),eval(terms(),q,v)==reported(q,v),',
            '{let s=Seq::empty();', *(f'check_{i}(s,q,v);let s=add_{i}(s);' for i in range(len(groups))),'}',
            'pub proof fn bound(f:Assignment,r:Assignment,c:Assignment,x:nat,y:nat,w:nat)',
            f' requires w>0,x<=w,y<=w,c.counts.len()=={count_len},c.nums.len()=={leaf_len},',
            ' f.covered_by(c),r.covered_by(c),',
            ' signed(guess(x,y,w),guess(y,x,w),w,reported(f.counts,f.nums),f.den),',
            ' signed(guess(y,x,w),guess(x,y,w),w,reported(r.counts,r.nums),r.den),',
            ' ensures ({let e=epsilon(w,reported(c.counts,c.nums),c.den);',
            ' &&& x<=y+e && y<=x+e && e<=w',
            ' &&& guess(x,y,w)<=guess(y,x,w)+2*e && guess(y,x,w)<=guess(x,y,w)+2*e }),',
            '{selected(f.counts,f.nums);selected(r.counts,r.nums);selected(c.counts,c.nums);',
            'packet_budget(terms(),f,r,c,x,y,w);}', '}', '}']
    return '\n'.join(out)+'\n'
