"""Compose checked executable votes with independently enumerated finite device columns."""
from collections import Counter
from itertools import product


def check(lines):
    by_setup = {}
    runs = 0
    for line in lines:
        n, title, opened, key, next_word, left, right = map(int, line.split())
        row = n, title, bool(opened), key, next_word
        assert row not in by_setup
        by_setup[row] = left, right
        runs += 4*(1 << n)  # two ports and two output orientations
    assert len(by_setup) == 48 and runs == 5184

    def compare(kernel, n, global_bound=None):
        full, matched, app = [0, 0], [0, 0], [0, 0]
        retained, dropped, stopped, hist, addressed = 0, 0, 0, Counter(), {}
        q = 1 << n
        for l, r, w in kernel:
            if w == 0:
                continue
            ls, title, gate, lk = l
            rs, rt, rg, rk = r
            actual = by_setup[n, title, gate, lk, 0]
            for arm in (0, 1):
                full[arm] += w*actual[arm]
            if l == r:
                if gate:
                    retained += w
                    for arm in (0, 1):
                        matched[arm] += w*actual[arm]
                else:
                    stopped += w
            else:
                dropped += w
            # The finite application changes its private output on two
            # distinct exceptional states. It agrees on every live matched row.
            app[0] += w*(q if ls == 'unmatched_real' and gate else actual[0])
            app[1] += w*(0 if rs == 'unmatched_ideal' and rg else by_setup[n, rt, rg, rk, 0][1])
            hist[title, gate, lk] += w
            addressed.setdefault((title, gate), set()).add(lk)
        s = sum(hist.values())
        assert retained+dropped+stopped == s
        proof_gap = abs(full[0]-full[1]) if global_bound is None else global_bound
        assert proof_gap >= abs(full[0]-full[1])
        cap = min(q*retained, proof_gap+q*dropped)
        assert abs(matched[0]-matched[1]) <= cap
        cost = min(q*s, q*dropped + cap)
        assert abs(app[0]-app[1]) <= cost
        return dict(weight=q*s, prefix_matched=retained, prefix_mismatched=dropped,
                    matched_stopped=stopped, full_packet_accept=full, matched_packet_accept=matched,
                    signed_gap=proof_gap, middle_cap=cap, application_accept=app, full_cap=cost)

    def atom(label,key,title=0,gate=True):
        return (label,title,gate,key)

    zero, one = atom('enrolled',0), atom('enrolled',1)
    u, v = atom('unmatched_real',1), atom('unmatched_ideal',0)
    hidden = [(zero,zero,2),(one,one,1),(u,v,1)]
    sharp = compare(hidden,4)
    assert sharp['weight']==64 and sharp['full_packet_accept']==[32,32]
    assert sharp['matched_packet_accept']==[32,16] and sharp['application_accept']==[48,16]
    assert sharp['middle_cap']==16 and sharp['full_cap']==32
    # Each real public prefix is identical, but surviving the protected-state
    # equality event changes the hidden key ratio from 1:1 to 2:1.
    assert len({(l[1],l[2]) for l,_,_ in hidden})==1
    closed = atom('rejected',0,1,False)
    stopped = compare(hidden+[(closed,closed,3)],4)
    assert stopped['matched_stopped']==3 and stopped['full_cap']==sharp['full_cap']
    clipped = compare([(zero,zero,1),(u,v,3)],4)
    assert clipped['middle_cap']==16 and clipped['signed_gap']+3*16>16
    no_handoffs = compare([(closed,closed,2),(atom('x',0,1,False),closed,1)],4)
    assert no_handoffs['middle_cap']==0 and no_handoffs['full_packet_accept']==[0,0]
    null = compare([(zero,zero,0)],0)
    # True global enrollment and a product of its marginals need not have
    # the same packet observations. Equal denominators here use four tickets.
    correlated = [(0,0,2),(1,1,2)]
    independent = [(t,k,1) for t,k in product(range(2),repeat=2)]
    def vote(xs):
        return [sum(w*by_setup[4,t,True,k,0][arm] for t,k,w in xs) for arm in (0,1)]
    assert vote(correlated)==[48,16] and vote(independent)==[32,32]
    return {'native_orientation_runs':runs,'hidden_survivor_bias':sharp,'closed_handoffs':stopped,
            'clipped_middle':clipped,'empty_matched_law':no_handoffs,'null_support':null,
            'true_joint_and_product_of_marginals':[vote(correlated),vote(independent)]}
