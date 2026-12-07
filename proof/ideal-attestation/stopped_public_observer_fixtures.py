"""Exact byte/order comparisons against an executable public stopping monitor."""
import subprocess
import native_relay_stopping as archive

FIELDS = ('kind','phase','source','destination','bytes')


def run(exe, rows, selection, end=0, tail=''):
    def line(row):
        if set(row)!=set(FIELDS):
            raise ValueError('different relay token fields')
        return '\t'.join(row[k] for k in FIELDS)
    data=''.join(line(row)+'\n' for row in rows)+tail
    proc=subprocess.run([str(exe),*map(str,selection),str(end)],input=data,text=True,capture_output=True,check=True)
    head,*seen=proc.stdout.splitlines()
    n,by_rule,terminal=head.split()
    if int(n)!=len(seen) or seen!=[line(r) for r in rows[:int(n)]]:
        raise ValueError('monitor changed an observed byte, field or order')
    return int(n),by_rule=='true',terminal=='true'


def cut(rows,selection):
    kind,phase,destination,occurrence,first=selection
    def stop(seen):
        return sum(row['kind']==kind and row['phase']==phase and row['destination']==destination and
                   (first=='-' or row['bytes'].startswith(first)) for row in seen)>=occurrence
    out=archive.cut(rows,stop)
    return len(out['events']),out['reason']=='public stop',False


def examples(exe):
    a=archive.archived('honest','max');b=archive.archived('honest','cortex-a53');model=archive.archived('model-answer','max')
    if len(a)!=156 or a!=b or len(model)!=168:
        raise ValueError('different recorded public schedule')
    choices={
        'at_empty':('write','first','framed/service',0,'-'),
        'first_complete_read':('read','first','relay',1,'-'),
        'second_partial_write':('write','first','framed/service',2,'-'),
        'honest_response_fragment':('write','response','framed/client',1,'1a'),
        'model_response_fragment':('write','response','framed/client',1,'24'),
        'unreached':('write','receipt','original/service',100,'-'),
    }
    results={}
    for label,rows in (('max/honest',a),('cortex-a53/honest',b),('max/model-answer',model)):
        results[label]={}
        for name,choice in choices.items():
            actual=run(exe,rows,choice)
            if actual!=cut(rows,choice):
                raise ValueError('Rust rule disagrees with public-prefix reader')
            results[label][name]=list(actual)
    assert results['max/honest']==results['cortex-a53/honest']
    assert results['max/honest']['honest_response_fragment']==[122,True,False]
    assert results['max/model-answer']['model_response_fragment']==[130,True,False]
    assert a[3]['bytes']=='307bb1' and results['max/honest']['second_partial_write']==[4,True,False]
    # Neither a first nor a later item may be requested/decoded after the stopping decision.
    junk='malformed record that must not be parsed\n'
    assert run(exe,[],choices['at_empty'],tail=junk)==(0,True,False)
    assert run(exe,a[:4],choices['second_partial_write'],tail=junk)==(4,True,False)
    assert run(exe,a[:1],choices['unreached'],end=1,tail=junk)==(1,False,True)
    # Give the scanner an altered suffix after the same fourth public token; the latched view is exact.
    later=a[:4]+[dict(a[0],bytes='01')]
    assert run(exe,later,choices['second_partial_write'])==(4,True,False)
    # A host switching the fourth public transfer before the passive cut violates prefix realization.
    early=a[:3]+[dict(a[3],destination='original/service')]
    assert run(exe,early,choices['second_partial_write'])==(4,False,False)
    # A separate synthetic source presents small read fragments and an explicit observed terminal.
    # None of the archive rows carries a terminal flag or a raw guest syscall boundary.
    fragment=[dict(a[0],bytes='01'),dict(a[0],bytes='beef'),dict(a[0],bytes='ff')]
    read_byte=('read','first','relay',1,'be')
    assert run(exe,fragment,read_byte)==(2,True,False)
    assert run(exe,fragment,choices['unreached'],end=2)==(2,False,True)
    assert run(exe,fragment,read_byte,end=2)==(2,True,True)
    assert run(exe,[],choices['unreached'])==(0,False,False)
    # Same complete trace marginal and same public seed marginal; only their joint law changes.
    # The rule accepts if the first visible read starts with the publicly sampled byte.
    dependent=[]
    for mismatch in (False,True):
        votes=0
        for bit in (0,1):
            key=f'{bit:02x}'
            io=[dict(a[0],bytes=f'{bit^int(mismatch):02x}')]
            _,matched,_=run(exe,io,('read','first','relay',1,key))
            votes+=int(matched)
        dependent.append(votes)
    assert dependent==[2,0]
    return dict(archive=results,malformed_unread_after=['empty-prefix rule','fourth public transfer','explicit terminal'],synthetic_explicit_terminal=[2,False,True],synthetic_simultaneous_rule_and_terminal=[2,True,True],
                synthetic_partial_read=[2,True,False],same_prefix_altered_continuation=[4,True,False],
                premature_routing_change=[4,False,False],same_marginals_different_correlation={'per_arm':2,'rule_votes':dependent},
                selected_fourth_public_bytes=a[3]['bytes'])
