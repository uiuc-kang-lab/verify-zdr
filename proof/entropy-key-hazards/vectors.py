"""Public chosen-input examples of overlapping exceptions and correlated returned keys."""
from copy import deepcopy
import hashlib
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
from price import evaluate, N

C=27742317777372353535851937790883648493


def public(i):
    seed=(8*(N+i)).to_bytes(32,'little')
    return X25519PrivateKey.from_private_bytes(seed).public_key().public_bytes_raw().hex()


def examples(images, native, fallback):
    paths=fallback['joined_handoffs']
    if paths['modern refusal']['publication'] or not paths['device suffix']['publication']:
        raise ValueError('different original primary source cuts')
    def event(kind,slot,l,r):
        return {'kind':kind,'slot':slot,'left':l,'right':r}
    def pair(slot,l,r):
        return event('generation',slot,public(l),public(r))
    def seed(l,r):
        return event('source','client-primary#0',l,r)
    def row(ticket,weight,active,*events):
        return dict(ticket=ticket,weight=weight,active=active,events=list(events))
    # All indices below appear in both original linked-setter vector runs.
    a=pair('server-A/draw0',1,C-1)
    b=pair('server-B/draw0',C-1,1)
    d=pair('server-B/draw0',C+1,C+1)
    if a['left']!=b['left'] or a['left']==d['left'] or native['original']['indices']!=45:
        raise ValueError('wrong returned public key fixture')
    rows=[
        row('refusal before repeated key',3,True,seed('refused','direct'),a,b),
        row('recovery matches direct then first key repeat',5,True,seed('recovered','direct'),a,b),
        row('same recovered prefix, fresh key',7,True,seed('recovered','direct'),a,d),
        row('copied refusal',11,False,seed('refused','refused')),
        row('agreed in-flight collection',13,True,seed('pending','pending')),
        row('different cut',17,True,seed('pending','direct')),
        row('source-only suppression',19,True,seed('recovered','refused'),a,b),
        row('other prior disagreement',23,True,event('other','observer checkpoint',1,2),a,b),
        row('different public keys first',29,True,pair('server-A/draw0',1,C+2),b),
    ]
    run=dict(schema='paired-entropy-prefix-v1',fixed_subjects={s:hashlib.sha256(('public example '+s).encode()).hexdigest()
        for s in ('simulator','observer','source_laws','time_and_address_projection','row_association')},
        source_projection={'pending':0,'refused':1,'direct':2,'recovered':2},exclude_repeats=True,
        prior_arities={public(1):{'value':2,'evidence':hashlib.sha256(b'public index 1 and reflection').hexdigest()}},
        declared_weight=sum(r['weight'] for r in rows),rows=rows)
    out={}
    for profile in ('original','framed'):
        run.update(profile=profile,images={'client':images['client'],'service':images[profile]})
        got=evaluate(run,images)
        if got['first']!=dict(pending=17,refusal=3,recovery=19,other_source=0,
            different_key=29,repeated_key=5,other_view=23) or got['uniform_reference_numerator']!=24:
            raise ValueError('wrong disjoint prices')
        if got['positive_excess_numerator']!=5*N-24 or got['weight']!=127 or got['collision_upper']!='5/127':
            raise ValueError('wrong correlated conditional risk')
        changed=deepcopy(run)
        changed['source_projection']['recovered']=3
        finer=evaluate(changed,images)
        if finer['first']['recovery']!=31 or finer['first']['repeated_key']!=0:
            raise ValueError('route disclosure failed to move the first charge')
        keep=deepcopy(run)
        keep['exclude_repeats']=False
        permitted=evaluate(keep,images)
        if permitted['first']['repeated_key'] or permitted['charged']+5!=got['charged']:
            raise ValueError('unrequested key exclusion was included')
        out[profile]={'paired':got,'disclosed_route_first':finer['first'],'repeats_permitted_first':permitted['first']}
    negative={}
    def reject(label,modify):
        data=deepcopy(run); modify(data)
        try: evaluate(data,images)
        except ValueError:
            negative[label]=True
        else: raise ValueError('admitted '+label)
    reject('different client',lambda x:x['images'].update(client='0'*64))
    reject('wrong service profile',lambda x:x.update(profile='original'))
    reject('incomplete mass',lambda x:x.update(declared_weight=x['declared_weight']+1))
    reject('uncopied outside support',lambda x:x['rows'][0].update(active=False))
    reject('same generation twice',lambda x:x['rows'][1]['events'][-1].update(slot='server-A/draw0'))
    reject('absent common observer',lambda x:x['fixed_subjects'].pop('observer'))
    reject('impossible multiplicity',lambda x:x['prior_arities'][public(1)].update(value=3))
    return out,negative
