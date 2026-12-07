"""Replay the denied/silent observer separation on the frozen, same-execution capture."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction

import check_recorded_setup_export as parent
from setup_population_certificate_data import canonical, load_json


def vectors():
    captured = load_json(parent.SAMPLES)
    if captured != parent.expected():
        raise ValueError('different ordinary public capture')
    rows = captured['rows']
    denied, silent = [next(r for r in rows if r['attempts'][-1]['result']==code) for code in (11,15)]
    assert denied['weight']==2 and silent['weight']==1 and not denied['handoff'] and not silent['handoff']
    assert denied['end']==silent['end']=='Terminal' and denied['history']==silent['history']==['0002']
    a,b = (row['attempts'][-1] for row in (denied,silent))
    assert a['offer'] is None and b['offer'] is not None
    assert len(b['orders'])>len(a['orders']) and len(b['packets'])>len(a['packets'])
    assert b['packets'][-1]['call'][0]==2 and b['packets'][-1]['reply'] is None
    # Reuse the same captured public documents and all other weights. The second
    # finite law is synthetic; the first is the actual ordinary fixture's distribution.
    swapped=deepcopy(rows)
    for row in swapped:
        tag=row['attempts'][-1]['result']
        if tag==11:row['weight']=1
        if tag==15:row['weight']=2
    def counts(pop,view):
        r=Counter()
        for row in pop:
            r[canonical(view(row))]+=row['weight']
        return r
    summary=lambda row: (row['history'],row['end'],row['handoff'])
    full=lambda row: (row['attempts'],row['end'])
    left,right=counts(rows,summary),counts(swapped,summary)
    assert left==right and sum(left.values())==sum(right.values())==7
    first,second=counts(rows,full),counts(swapped,full)
    delta=sum(abs(first[k]-second[k]) for k in first.keys()|second.keys())
    assert Fraction(delta,14)==Fraction(1,7)
    coarse=lambda row: 2 if row['end']=='Terminal' else 1 if row['end']=='Limit' and row['attempts'][-1]['result']==18 else 0
    assert all((coarse(row)).to_bytes(2,'big').hex()==row['history'][0] for row in rows)
    # Both stopped cases have empty subsequent history. For a running case an
    # observer that freezes its host action at setup supplies a different signal
    # once a later private reply changes the environment's next command.
    def suffix(env,host):
        transcript=[]
        for i in range(2):
            signal=env(transcript)
            action=host(tuple(t[1] for t in transcript),signal)
            transcript.append((signal,action,'delivered' if i==0 else 'done'))
        return transcript
    env=lambda history: bool(history and history[-1][2]=='delivered')
    host=lambda history,signal: signal and bool(history)
    feedback=suffix(env,host)
    assert feedback!=suffix(env,lambda history,signal:False)
    return dict(fixture_sha256=parent.packet.sha(parent.SAMPLES),weight_per_arm=7,denied_tickets=[2,1],
                silent_tickets=[1,2],rich_gap='1/7',all_stop_summary_tests_gap='0',stop_label='0002',
                denial_last_packet_count=len(a['packets']),silence_last_packet_count=len(b['packets']),
                denial_last_order_count=len(a['orders']),silence_last_order_count=len(b['orders']),
                suffix_feedback_actions=[entry[1] for entry in feedback])
