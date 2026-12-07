"""Enumerate both arms and the shared game under one adaptive finite observer."""
from collections import Counter, defaultdict
from itertools import product
from callback_private_loss_vectors import row

BLOCKS=range(16)
SETUP=((0,8),(1,2),(2,1),(3,1),(4,0))
OWNER=(1,9)
REF={b'\x01\x00':7,b'\x00':2}
CLASSES=('left_withheld','right_withheld','collision','different_qualified','other_private')


def private_record(payload):
    return () if payload is None else ((OWNER,payload),)


def key(history):
    if not history:
        return ((),False)
    if history[-1][0][-1]=='stop':
        return None
    # The public signal discloses this one predicate of the addressed history.
    signal=(OWNER,b'go') in history[-1][1]
    return (tuple(h[0] for h in history),signal)


def event(side,bit,z,prefix,b,history,frames):
    k=len(prefix)
    if k==0:
        group='listed' if z in (1,2) else ('unlisted' if z==3 else 'quiet')
        mark='stop' if (b==15 or (z==0 and b%4==0)) else 'go'
        return (('begin',group,False,mark),private_record(b'go' if b%2 else b'wait')),None,None
    if z==0:
        return (('idle',0,False,'go'),private_record(b'go')),None,None
    if k==1:
        variant=(b+int(key(history)[1]))%16
        x,y,classification=row(prefix,variant)
        view=(x,y)[side]; is_writer=b%4!=3
        chunk=None
        if is_writer:
            body=0 if (z+prefix[0]+b+bit)%5==0 else 230
            n=1+(b%2)
            source,peer=frames[body,n]
            chunk=source if side==0 else peer
            transfer=('writer',OWNER,chunk)
        else:
            transfer=('idle',)
        marker=bool(bit and z==2 and b%4==1)
        return ((transfer,view[0],marker,'stop' if view[0]==12 else 'go'),tuple(view[1])),classification,chunk
    # This round has aligned qualified inputs, matching side frames and no
    # unsupported reply. Its only possible private charges are unilateral.
    unavailable=(side==0 and b==3) or (side==1 and b==4)
    label='left_withheld' if b==3 else ('right_withheld' if b==4 else None)
    return (('final',0,False,'go'),private_record(None if unavailable else b'done')),label,None


def run(side,bit,z,tape,frames):
    history=[]
    for k,b in enumerate(tape):
        if key(history) is None:break
        item,_,_=event(side,bit,z,tape[:k],b,history,frames)
        history.append(item)
    return history


def first(x,y):
    for l,r in zip(x,y):
        if l[0]!=r[0]:return 'public'
        if l[1]!=r[1]:return 'private'
    assert x==y
    return None


def test(history):
    read_zero=any(isinstance(h[0][0],tuple) and h[0][0][0]=='writer' and h[0][0][2].startswith(b'\x00') for h in history)
    return read_zero or any(h[0][2] for h in history) or bool(history and (OWNER,b'go') in history[-1][1])


def cap(hist,known,offer):
    a=sum(hist.values());r=sum(REF.values())
    assert all(0<=known[c]<=hist[c] for c in known)
    overlap=sum(min(n*r,REF.get(c,0)*a) for c,n in known.items())
    e=a*r-overlap
    score=sum(n for c,n in REF.items() if offer.startswith(c))
    projected=min(a,(a*(r-score)+e)//r)
    actual=sum(n for c,n in hist.items() if not offer.startswith(c))
    assert actual<=projected
    return actual,projected,e


def arm(bit,frames,depth):
    counts=Counter()
    frontier=[(z,(),[],w) for z,w in SETUP if w]
    spent=0
    for k in range(depth):
        future=[];delta=Counter();groups=defaultdict(Counter)
        for z,p,h,w in frontier:
            g=key(h)
            if g is None:
                delta['stopped']+=w*len(BLOCKS)
                continue
            listed=k==1 and g[0][0][1]=='listed'
            for b in BLOCKS:
                x,kind,chunk=event(0,bit,z,p,b,h,frames)
                y,rkind,_=event(1,bit,z,p,b,h,frames)
                assert kind==rkind
                if listed and chunk is not None:
                    groups[g][chunk]+=w
                if x[0]!=y[0]:
                    delta['public']+=w
                    if x[1]!=y[1]:delta['coincident']+=w
                    if not listed: delta['unlisted_public']+=w
                    elif chunk is None or b'\x01\x00'.startswith(chunk):delta['other_public']+=w
                elif x[1]!=y[1]:
                    assert kind in CLASSES
                    delta[kind]+=w
                    if k==2:
                        assert kind in CLASSES[:2]
                        delta['timing']+=w
                else:
                    future.append((z,p+(b,),h+[x],w))
        actual=upper=0
        for g,hist in groups.items():
            known={c:max(0,n-1) for c,n in hist.items()}
            missed,projected,_=cap(hist,known,b'\x01\x00')
            actual+=missed;upper+=projected
            assert sum(known.values())<sum(hist.values())
        assert delta['public']==actual+delta['other_public']+delta['unlisted_public']
        delta['header_misses']=actual;delta['calibrated_upper']=upper
        increment=upper+delta['other_public']+delta['unlisted_public']+sum(delta[c] for c in CLASSES)
        spent=len(BLOCKS)*spent+increment
        for c in list(counts):counts[c]*=len(BLOCKS)
        counts.update(delta)
        frontier=future
    return counts,spent


def check(frames,depth=3):
    assert frames=={(0,1):(b'\x00',b'\x01'),(0,2):(b'\x00\x1a',b'\x01\x00'),
                    (230,1):(b'\x01',b'\x01'),(230,2):(b'\x01\x00',b'\x01\x00')}
    actual=Counter();direct=[Counter(),Counter()]
    for z,w in SETUP:
        if not w:continue
        for tape in product(BLOCKS,repeat=depth):
            for bit in (0,1):
                x=run(0,bit,z,tape,frames);y=run(1,bit,z,tape,frames)
                direct[bit][first(x,y)]+=w
                actual['source',bit]+=w*test(x);actual['game',bit]+=w*test(y)
    caps=[]
    examples=[]
    for bit in (0,1):
        bins,bound=arm(bit,frames,depth)
        assert direct[bit]['public']==bins['public']
        assert direct[bit]['private']==sum(bins[c] for c in CLASSES)
        assert bins['public']+direct[bit]['private']<=bound
        if depth==3:
            assert all(bins[c]>0 for c in (*CLASSES,'stopped','coincident','timing','other_public','unlisted_public'))
            assert 0<bins['header_misses']<bins['calibrated_upper']
        caps.append(bound)
        examples.append(dict(sorted(bins.items())))
    eps=abs(actual['game',0]-actual['game',1]);w=sum(n for _,n in SETUP)*16**depth
    cost=caps[0]+eps+caps[1]
    x,y=actual['source',0],actual['source',1]
    assert abs(x-y)<=cost and w-x+y<=w+cost and w-y+x<=w+cost
    if depth==3:
        assert 0<eps<cost<w
        assert all(actual['game',bit]!=actual['source',bit] for bit in (0,1))
        assert (w,x,y,eps,caps,cost)==(49152,27904,28672,960,[16438,16390],33788)
    return dict(depth=depth,total_weight=w,source_accepts=[x,y],game_accepts=[actual['game',0],actual['game',1]],
                game_gap=eps,arm_caps=caps,application_cap=cost,arms=examples)
