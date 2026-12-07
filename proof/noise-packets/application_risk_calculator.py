#!/usr/bin/env python3
"""Evaluate the conditional setup_population_complete theorem in integer ticket units."""
import argparse
import json
import sys
from contextlib import contextmanager
from copy import deepcopy
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

import sequential_packet_calculator as packet

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
POPULATION = HERE.parent/'ideal-attestation/setup_population_evidence.json'
PACKET = HERE/'sequential_packet_calculator_evidence.json'
PINS = {
    POPULATION: '8d82326c7ded9268fd7b8267d20bf70bf56462a01bf1a0c0537401ecde24a581',
    PACKET: 'd2c322a4a43aacecde7f870f96043ca881bf4ac2c02137865fbccf7d1587c3cb',
}
ARTICLES = (
    'setup_population_complete.rs','setup_population_application.rs','measured_application_endpoints.rs',
    'reached_packet_application.rs','joint_header_callback_bound.rs','packet_advantage_arithmetic.rs',
)
SCHEMA = 'fv-zdr-conditional-application-risk-v1'
ARMS = ('left','right')
DEFAULT_MAX_FAIR_BITS = 8192


def selected():
    for p,h in PINS.items():
        if packet.sha(p) != h:
            raise ValueError('different checked receipt '+p.name)
    pop = json.loads(POPULATION.read_bytes())
    signed = json.loads(PACKET.read_bytes())
    if pop['selected_game_sha256'] != signed['game_sha256']:
        raise ValueError('application and signed calculator select different games')
    for name in ARTICLES:
        p = POPULATION.parent/name
        if packet.sha(p)!=pop['staged_experiment_sha256'][str(p.relative_to(ROOT))]:
            raise ValueError('different application theorem dependency '+name)
    for name,digest in signed['inputs_sha256'].items():
        if packet.sha(ROOT/name)!=digest:
            raise ValueError('different signed calculator dependency '+name)
    return signed['game_sha256']


def fields(value, names, label):
    if not isinstance(value,dict) or set(value)!=set(names):
        raise ValueError(label+' requires exactly '+', '.join(names))
    return value


def natural(value, label):
    if type(value) is not int or value<0:
        raise ValueError(label+' must be a nonnegative integer')
    return value


def template(epochs, attempts, setup_limit, suffix_rounds, bits_per_round):
    natural(bits_per_round,'bits_per_round')
    horizon = dict(epochs=epochs,attempts=attempts,setup_limit=setup_limit,suffix_rounds=suffix_rounds,
                   bits_per_round=bits_per_round)
    validate_horizon(horizon)
    doc,_ = packet.prepare('risk',epochs,attempts,setup_limit,suffix_rounds)
    # An empty list is also the complete arm input for a zero-round suffix.
    return {'schema':SCHEMA,'horizon':horizon,'prefix':dict(total=None,matched_open=None,bad=None),
            'arms':{side:{'setup':dict(scale=None,public_first=None,residual=None),'rounds':[]} for side in ARMS},
            'packet':doc}


def validate_horizon(value):
    names=('epochs','attempts','setup_limit','suffix_rounds','bits_per_round')
    fields(value,names,'horizon')
    for key in names:
        n=natural(value[key],key)
        if n>=2**64:
            raise ValueError(key+' exceeds the pinned 64-bit executable domain')
    if value['suffix_rounds']*value['bits_per_round']>=2**64:
        raise ValueError('suffix tape length exceeds the executable domain')


def population(value):
    fields(value,('total','matched_open','bad'),'prefix')
    total,live,bad=(natural(value[k],k) for k in ('total','matched_open','bad'))
    if live+bad>total:
        raise ValueError('matched-open and first-difference masses exceed the total prefix mass')
    return total,live,bad


def setup_cost(data, total, tapes):
    fields(data,('scale','public_first','residual'),'arm setup')
    scale=natural(data['scale'],'integer refinement')
    public=natural(data['public_first'],'refined public-first loss')
    residual=natural(data['residual'],'refined residual loss')
    if scale==0 or public+residual>scale*total:
        raise ValueError('arm setup loss requires positive refinement and disjoint loss within refined population')
    numerator=(public+residual)*tapes
    return (numerator+scale-1)//scale


def arm_cost(data,total,tapes,rounds,width):
    fields(data,('setup','rounds'),'arm')
    setup=setup_cost(data['setup'],total,tapes)
    layers=data['rounds']
    if not isinstance(layers,list) or len(layers)!=rounds:
        raise ValueError('one public/private integer mass pair is required for each suffix round of each arm')
    budget=0
    for i,layer in enumerate(layers):
        fields(layer,('public','private'),f'round {i}')
        public=natural(layer['public'],'round public cap')
        private=natural(layer['private'],'round private mass')
        budget=(budget<<width)+public+private
    return {'setup_allowance':setup,'suffix_allowance':budget}


@contextmanager
def decimal_output(bits):
    # Raising an explicit evaluation work limit should permit serializing that
    # many exact bits on Python builds with the default decimal digit limit.
    get_limit=getattr(sys,'get_int_max_str_digits',None)
    previous=get_limit() if get_limit is not None else 0
    required=(bits*30103)//100000+5
    raised=previous and required>previous
    if raised:
        sys.set_int_max_str_digits(min(required,2**31-1))
    try:
        yield
    finally:
        if raised:
            sys.set_int_max_str_digits(previous)


def normalized(numerator,denominator):
    if not denominator:
        return None
    value=Fraction(numerator,denominator)
    # Decimal(int) converts exactly, including ratios longer than Python's
    # default int-to-string digit limit. This does not alter process settings.
    n=format(Decimal(value.numerator),'f')
    return n if value.denominator==1 else n+'/'+format(Decimal(value.denominator),'f')


def evaluate(document, *, max_fair_bits=DEFAULT_MAX_FAIR_BITS):
    """Return conditional ticket bounds from raw masses. No floating point is used."""
    game=selected()
    fields(document,('schema','horizon','prefix','arms','packet'),'application input')
    if document['schema']!=SCHEMA:
        raise ValueError('different application-risk input schema')
    h=document['horizon']
    validate_horizon(h)
    total,matched,bad=population(document['prefix'])
    rounds,width=h['suffix_rounds'],h['bits_per_round']
    bits=rounds*width
    if bits>natural(max_fair_bits,'max_fair_bits'):
        raise ValueError('materializing this exact report requires a larger max_fair_bits setting')
    q=1<<bits
    w=total*q
    flat_bad=bad*q
    middle=0
    global_allowance=0
    arm_sum=0
    arm_report=None
    packet_report=None
    if matched:
        fields(document['arms'],ARMS,'arms')
        arm_report={key:arm_cost(document['arms'][key],total,q,rounds,width) for key in ARMS}
        risk=document['packet']
        if not isinstance(risk,dict) or not isinstance(risk.get('domain'),dict):
            raise ValueError('a signed sequential risk document is required for matched-open mass')
        budget={key:h[key] for key in ('epochs','attempts','setup_limit','suffix_rounds')}
        if risk['domain'].get('kind')!='risk' or risk['domain'].get('budget')!=budget:
            raise ValueError('packet estimates must use this sequential risk horizon')
        packet_report=packet.evaluate(risk,w)
        global_allowance=packet_report['game_gap_tickets_upper']+sum(a['setup_allowance'] for a in arm_report.values())
        arm_sum=sum(a['suffix_allowance'] for a in arm_report.values())
        middle=min(matched*q,global_allowance+flat_bad)
    cost=min(w,flat_bad+(arm_sum+middle if matched else 0))
    guess=w+cost
    return {
        'schema':SCHEMA,'game_sha256':game,'theorem_receipt_sha256':PINS[POPULATION],
        'packet_calculator_receipt_sha256':PINS[PACKET],'assumptions_sha256':packet.risk.digest(document),
        'horizon':dict(h),'prefix':{**document['prefix'],'matched_closed':total-matched-bad},
        'fair_suffix_tapes':q,'weight_per_arm':w,'arms':arm_report,'packet':packet_report,
        'middle_global_tickets':global_allowance,'middle_on_matched_tickets':middle,
        'prefix_bad_tickets':flat_bad,'suffix_arms_tickets':arm_sum,'absolute_gap_tickets_upper':cost,
        'oriented_guess_correct_tickets_upper':guess,'oriented_guess_total_tickets':2*w,
        'absolute_accept_probability_gap_upper':normalized(cost,w),
        'fair_bit_guess_success_upper':normalized(guess,2*w),
        'fair_bit_guess_excess_over_half_upper':normalized(cost,2*w),
        'scope':'Conditional on the measured prefix law, causal arm acquisitions, per-round couplings and a common public observer. Positive matched mass also requires both signed packet orientations, applicable primitive estimates, carrier, runtime and program correspondence.',
    }


def evaluate_with_setup(document, left_summary, right_summary, *, max_fair_bits=DEFAULT_MAX_FAIR_BITS):
    """Fill two empty setup slots from separately authenticated certificate summaries."""
    if not isinstance(document,dict):
        raise ValueError('expected an application input')
    data=deepcopy(document)
    total,matched,_=population(data.get('prefix'))
    h=data.get('horizon')
    validate_horizon(h)
    if not matched and left_summary is None and right_summary is None:
        return evaluate(data,max_fair_bits=max_fair_bits)
    fields(data.get('arms'),ARMS,'arms')
    for side,summary in zip(ARMS,(left_summary,right_summary)):
        fields(summary,('total','setup_limit','suffix_bits','strict','scale','public_first','residual'),side+' setup summary')
        if (type(summary['strict']) is not bool or natural(summary['total'],'certificate population')!=total
                or natural(summary['setup_limit'],'certificate setup limit')!=h['setup_limit']
                or natural(summary['suffix_bits'],'certificate suffix bits')!=h['suffix_rounds']*h['bits_per_round']):
            raise ValueError(side+' certificate population or horizon differs from the application')
        arm=fields(data['arms'][side],('setup','rounds'),side+' arm')
        if arm['setup'] is not None:
            raise ValueError('paired-certificate mode requires empty raw setup slots')
        arm['setup']={key:summary[key] for key in ('scale','public_first','residual')}
        setup_cost(arm['setup'],total,1)
    result=evaluate(data,max_fair_bits=max_fair_bits)
    result['setup_summary_sha256']={side:packet.risk.digest(s) for side,s in zip(ARMS,(left_summary,right_summary))}
    return result


def load(path):
    def unique(pairs):
        result={}
        for key,value in pairs:
            if key in result:
                raise ValueError('duplicate JSON field '+key)
            result[key]=value
        return result
    return json.loads(path.read_bytes(),object_pairs_hook=unique)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    modes=cli.add_subparsers(dest='mode',required=True)
    tmpl=modes.add_parser('template')
    for name in ('epochs','attempts','setup-limit','suffix-rounds','bits-per-round'):
        tmpl.add_argument('--'+name,required=True,type=int)
    single=modes.add_parser('evaluate')
    paired=modes.add_parser('paired')
    for mode in (single,paired):
        mode.add_argument('input',type=Path)
        mode.add_argument('--max-fair-bits',type=int,default=DEFAULT_MAX_FAIR_BITS)
    paired.add_argument('left_summary',type=Path)
    paired.add_argument('right_summary',type=Path)
    try:
        if (opts:=cli.parse_args()).mode=='template':
            result=template(opts.epochs,opts.attempts,opts.setup_limit,opts.suffix_rounds,opts.bits_per_round)
        elif opts.mode=='paired':
            result=evaluate_with_setup(load(opts.input),load(opts.left_summary),load(opts.right_summary),max_fair_bits=opts.max_fair_bits)
        else:
            result=evaluate(load(opts.input),max_fair_bits=opts.max_fair_bits)
        # Individual mass budgets may be much larger than their normalized
        # probability. Budget fields are already materialized Python integers.
        def digits(value):
            if isinstance(value,dict):
                return max((digits(v) for v in value.values()),default=0)
            if isinstance(value,list):
                return max((digits(v) for v in value),default=0)
            return value.bit_length() if type(value) is int else 0
        with decimal_output(digits(result)):
            print(json.dumps(result,indent=2,sort_keys=True))
    except (ValueError,OSError,OverflowError) as e:
        cli.exit(1,str(e)+'\n')

if __name__=='__main__':
    main()
