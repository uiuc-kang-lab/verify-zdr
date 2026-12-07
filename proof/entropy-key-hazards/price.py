"""Price the first entropy or key exception in complete, finite paired stopped histories."""
import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path

N = 2**251
SOURCES = {'pending', 'refused', 'direct', 'recovered'}
CAUSES = ('pending', 'refusal', 'recovery', 'other_source', 'different_key', 'repeated_key', 'other_view')


def exact(obj, fields):
    if not isinstance(obj, dict) or set(obj) != set(fields):
        raise ValueError('unexpected fields; required ' + ', '.join(fields))


def natural(x):
    if type(x) is not int or x < 0:
        raise ValueError('expected a nonnegative integer')
    return x


def text(x):
    if type(x) is not str or not x:
        raise ValueError('expected a nonempty label')
    return x


def digest(x):
    if not isinstance(x,str) or len(x)!=64 or any(c not in '0123456789abcdef' for c in x):
        raise ValueError('expected 32 bytes in lowercase hex')
    return x


def public_source(left, right, project):
    if project[left] == project[right]:
        return None
    if 'pending' in (left, right):
        return 'pending'
    return {'recovered':'recovery', 'refused':'refusal'}.get(left, 'other_source')


def evaluate(pop, images):
    exact(pop, ['schema','profile','images','fixed_subjects','source_projection','exclude_repeats',
                'prior_arities','declared_weight','rows'])
    if pop['schema']!='paired-entropy-prefix-v1' or pop['profile'] not in ('original','framed'):
        raise ValueError('unknown schema or profile')
    expected={'client':images['client'],'service':images[pop['profile']]}
    if pop['images']!=expected:
        raise ValueError('different selected client or service')
    subjects=pop['fixed_subjects']
    exact(subjects,['simulator','observer','source_laws','time_and_address_projection','row_association'])
    for value in subjects.values():
        digest(value)
    proj=pop['source_projection']
    exact(proj, sorted(SOURCES))
    for x in proj.values():
        natural(x)
    excluded=pop['exclude_repeats']
    if type(excluded) is not bool or not isinstance(pop['prior_arities'],dict):
        raise ValueError('invalid collision policy')
    arities={}
    for key,record in pop['prior_arities'].items():
        digest(key)
        exact(record,['value','evidence'])
        k=natural(record['value'])
        if k not in (1,2):
            raise ValueError('public key class has one or two preimages')
        digest(record['evidence'])
        arities[key]=k
    amount=Counter()
    buckets={}
    source_occurrences=Counter()
    identities=set()
    total=0
    tape=pop['rows']
    if not isinstance(tape,list):
        raise ValueError('expected a finite row list')
    for row in tape:
        exact(row,['ticket','weight','active','events'])
        ticket=text(row['ticket'])
        if ticket in identities:
            raise ValueError('duplicate paired ticket')
        identities.add(ticket)
        active=row['active']
        if type(active) is not bool or not isinstance(row['events'],list):
            raise ValueError('invalid row')
        w=natural(row['weight'])
        total+=w
        prior=[]
        history=[]
        seen_ids=set()
        charged=None
        for e in row['events']:
            exact(e,['kind','left','right','slot'])
            tag=text(e['kind'])
            slot=text(e['slot'])
            l,r=e['left'],e['right']
            if tag in ('source','generation'):
                if (tag,slot) in seen_ids:
                    raise ValueError('repeated operation ID; repeated enrollment is not a new draw')
                seen_ids.add((tag,slot))
            cause=None
            if tag=='source':
                if l not in SOURCES or r not in SOURCES:
                    raise ValueError('unknown primary collection status')
                source_occurrences[l]+=w
                visible=proj[l]!=proj[r]
                cause=public_source(l,r,proj)
            elif tag=='generation':
                digest(l)
                digest(r)
                visible=l!=r
                if visible:
                    cause='different_key'
                elif active and charged is None and excluded:
                    if w:
                        h=tuple(history)+(('next-generation',slot),)
                        if h not in buckets:
                            buckets[h]=(tuple(prior), Counter())
                        previous, counts=buckets[h]
                        if previous!=tuple(prior):
                            raise ValueError('incompatible selected histories')
                        counts[l]+=w
                    if l in prior:
                        cause='repeated_key'
                prior.append(l)
            elif tag=='other':
                visible=natural(l)!=natural(r)
                cause='other_view' if visible else None
            else:
                raise ValueError('unknown operation kind')
            if not active and visible:
                raise ValueError('outside-support projection differs')
            if active and charged is None and cause:
                charged=cause
            # This is offline conditioning. The fixed observer sees only its named projection.
            history.append((tag,slot,l,r))
        if charged:
            amount[charged]+=w
    if total!=natural(pop['declared_weight']) or not total:
        raise ValueError('wrong common mass')
    hits=scaled=positive_excess=0
    for previous, counts in buckets.values():
        if len(set(previous))!=len(previous):
            raise ValueError('collision before live risk set')
        W=sum(counts.values())
        for key in previous:
            # Without a certified class arity, two is the qualified upper bound.
            nominal=W*arities.get(key,2)
            actual=N*counts[key]
            hits+=counts[key]
            scaled+=nominal
            positive_excess+=max(0,actual-nominal)
    if hits!=amount['repeated_key'] or hits*N>scaled+positive_excess:
        raise ValueError('first-hit partition does not match the conditional risk sets')
    charged=sum(amount.values())
    subject_sha=hashlib.sha256(json.dumps(subjects,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    return {'profile':pop['profile'],'fixed_subjects_sha256':subject_sha,'weight':total,
            'first':{k:amount[k] for k in CAUSES},'charged':charged,'uncharged':total-charged,
            'vote_difference_bound':str(Fraction(charged,total)),'conditional_histories':len(buckets),
            'source_occurrences':{k:source_occurrences[k] for k in sorted(SOURCES)},
            'equal_key_first_hits':hits,'uniform_reference_numerator':scaled,
            'positive_excess_numerator':positive_excess,'risk_denominator':N*total,
            'collision_upper':str(min(Fraction(1),Fraction(scaled+positive_excess,N*total)))}


def load(path):
    def unique(pairs):
        result={}
        for k,v in pairs:
            if k in result:
                raise ValueError('duplicate JSON key '+k)
            result[k]=v
        return result
    return json.loads(Path(path).read_bytes(),object_pairs_hook=unique)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('population',type=Path)
    args=parser.parse_args()
    images=load(Path(__file__).with_name('evidence.json'))['images']
    print(json.dumps(evaluate(load(args.population),images),indent=2,sort_keys=True))
