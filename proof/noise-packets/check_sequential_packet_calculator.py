#!/usr/bin/env python3
"""Cross-check the program and signed-query coordinates with the compiled application receipt."""
from copy import deepcopy
import json
from pathlib import Path

import sequential_packet_calculator as calc

HERE = Path(__file__).resolve().parent


def verify():
    evidence = calc.selected()
    cases = []
    for vector in evidence['cap_vectors']:
        args = [vector[key] for key in ('epochs','attempts','setup_limit','suffix_rounds')]
        risk, _ = calc.prepare('risk',*args)
        timing, _ = calc.prepare('runtime',*args,operation_upper='2',adversary_upper='20')
        domain = risk['domain']
        order = evidence['signed_field_order']
        if (vector['counts'] != [domain['outer_resource_caps'][key] for key in order]
                or domain['outer_resource_caps'] != timing['domain']['outer_resource_caps']
                or domain['program_caps'] != timing['domain']['program_caps']):
            raise ValueError('a calculator uses different resources from the verified executable')
        if len(calc.evaluate(timing)['runtime_upper']) != 35:
            raise ValueError('incomplete signed runtime envelope')
        # Complete this particular test with artificial primitive values.
        open_families = [name for name,value in risk['primitive_upper'].items() if value is None]
        if len(open_families) != 5:
            raise ValueError('different unknown primitive families')
        risk['primitive_upper'].update(dict.fromkeys(open_families,'1/65536'))
        result = calc.evaluate(risk,weight=8192)
        cases.append({'budget': domain['budget'], 'program_caps': domain['program_caps'],
                      'signed_counts': vector['counts'], 'fixture_ticket_allowance': result['game_gap_tickets_upper']})
    base, _ = calc.prepare('risk',80,30,1,2)
    charges = base['domain']['program_caps']
    if charges != {'maximum_scheduler_commands':9,'maximum_setup_phase_submissions':3,
                   'maximum_traffic_submissions':2,'maximum_all_submissions':5,
                   'whole_program_setup_channel_caps':{'c_start':1,'c_new_context':3,'c_public_prologue':3}}:
        raise ValueError('lost full setup and suffix program accounting')
    controls = {}
    for label, edit in (
        ('drop_setup_commands',lambda d:d['domain']['program_caps'].update(maximum_scheduler_commands=2)),
        ('reset_counters_before_suffix',lambda d:d['domain']['program_caps'].update(maximum_all_submissions=2)),
        ('change_signed_traffic_cap',lambda d:d['domain']['outer_resource_caps'].update({'#c_config_initiator':30})),
        ('drop_signed_time_alias',lambda d:d['domain']['time_aliases'].pop('time_1')),
        ('alter_setup_horizon',lambda d:d['domain']['budget'].update(setup_limit=0)),
    ):
        changed = deepcopy(base)
        edit(changed)
        try:
            calc.evaluate(changed,weight=1)
        except ValueError as exc:
            if 'different full program' not in str(exc):
                raise
            controls[label] = str(exc)
        else:
            raise ValueError('accepted changed evidence ' + label)
    inputs = [Path(__file__).resolve(),Path(calc.__file__),Path(calc.risk.__file__),
              Path(calc.carrier.__file__),Path(calc.runtime.__file__),Path(calc.risk.resources.__file__)]
    return {'parents_sha256':{str(p.relative_to(calc.ROOT)):pin for p,pin in calc.PINS.items()},
            'inputs_sha256':{str(p.relative_to(calc.ROOT)):calc.sha(p) for p in inputs},
            'game_sha256':evidence['selected_game_sha256'],'signed_field_order':evidence['signed_field_order'],
            'cap_vector_digest':calc.risk.digest(evidence['cap_vectors']), 'examples':cases,'input_controls':controls}


if __name__=='__main__':
    print(json.dumps(verify(),sort_keys=True,indent=2))
