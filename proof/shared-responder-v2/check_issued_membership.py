#!/usr/bin/env python3
"""Check the projected-first table against the actual one-use responder in the issued V2 game."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import tempfile

import check_issued_game as issued
import flight_history_game as history

HERE = issued.HERE
PARENT = HERE / 'issued-game-evidence.json'
PARENT_PIN = 'bf761c1107fa20f700300c7ed8c758322f34502c604937d9d189196a507e9f47'
PRIOR = issued.PACKETS / 'flight-history-evidence.json'
PRIOR_PIN = 'b9d0ceb34064cf12a7164e487ce4ac5272affc8b75d269c556df73e4a0ddb943'
SCRIPT = 'set autoExpand = false.\nproof { allowed_collisions; expand; simplify; success }'
CLAIM = '''in(c_init2resp_recv, (E_i_pub_rcvd: G_t, payload1_enc_rcvd: bitstring));
  get v2_peer_used(=(context,is_responder)) in yield else
  insert v2_peer_used((context,is_responder));'''
STATEMENTS = '''
table published_class(bitstring,G8_t).
event class_history_disagreement.
event first_flight_output(bitstring,G8_t).
event protected_flight_output(bitstring,G8_t).
query event(class_history_disagreement) ==> false.
query ctx:bitstring, cls:G8_t;
    event(protected_flight_output(ctx,cls)) ==> event(first_flight_output(ctx,cls)).

'''


def models(original):
    """Preserve the original queries and proof script when applying the four private monitor insertions."""
    if original.count(CLAIM) != 1:
        raise ValueError('different one-use responder admission')
    edits = (
        ('let initiator(', STATEMENTS),
        ('out(c_init2resp_send, (E_i_pub_sent', f'{history.INSERT}\n    {history.FIRST}\n    '),
        ('let process1succ(H_r3:', f'let published = ({history.GET} in true else false) in\n    '
         'if published <> honest_session_r then event_abort class_history_disagreement else\n    '),
        ('out(c_resp2init_send, (E_r_pub_sent, payload2_enc, Ok',
         'event protected_flight_output((context,is_initiator),pow8(E_i_pub_rcvd));\n    '),
    )
    monitored = original
    for anchor, addition in edits:
        monitored = issued.once(monitored, anchor, addition + anchor)
    erased = monitored
    for anchor, addition in reversed(edits):
        erased = issued.once(erased, addition + anchor, anchor)
    if erased != original:
        raise ValueError('observer changed original game')
    # Check the inherited verifier's structural proof view independently. Only these four
    # pre-existing computational queries and their script move to the pinned parent proof.
    computational = re.findall(r'(?ms)^query\b.*?\.', original)
    scripts = re.findall(r'(?s)\bproof\s*\{.*?\}', original)
    if len(computational) != 4 or len(scripts) != 1 or len(re.findall(r'(?m)^query\b', monitored)) != 6:
        raise ValueError('changed issued-game query set or script')
    structural = monitored
    for statement in computational:
        structural = issued.once(structural, statement, '')
    structural = issued.once(structural, scripts[0], SCRIPT)
    if structural != history.instrument(original):
        raise ValueError('membership proof differs from the pinned published-class checker')
    return monitored, structural


def verdicts(output, expected):
    proved = re.findall(r'^RESULT Proved (.+)$', output, re.M)
    failed = [line.removesuffix('.') for line in re.findall(r'^RESULT Could not prove (.+)$', output, re.M)]
    exact = {history.QUERIES[k] for k in expected}
    rejected = {history.QUERIES[k] for k in history.QUERIES.keys() - expected}
    if (len(proved) != len(exact) or set(proved) != exact or len(failed) != len(rejected)
            or set(failed) != rejected or output.splitlines().count('All queries proved.') != int(not rejected)
            or '\nError:' in output):
        raise ValueError('different exact correspondence verdicts ' + str((proved, failed)))
    return {'exact': sorted(expected), 'unproved': sorted(history.QUERIES.keys() - expected)}


def entities():
    if issued.noise.digest(PARENT) != PARENT_PIN or issued.noise.digest(PRIOR) != PRIOR_PIN:
        raise ValueError('different predecessor proof records')
    parent = json.loads(PARENT.read_bytes())
    prior = json.loads(PRIOR.read_bytes())
    for record, field in [(parent,'source_sha256'), (prior,'input_sha256')]:
        for path, expected in record[field].items():
            if issued.noise.digest(issued.ROOT / path) != expected:
                raise ValueError('different predecessor input '+path)
    version = subprocess.check_output([issued.noise.TOOL, '-help'],text=True).splitlines()[0]
    original = issued.generate()
    if (version != parent['cryptoverif'] or issued.noise.digest(issued.noise.TOOL) != parent['tool_sha256']
            or issued.noise.digest(issued.noise.LIBRARY) != parent['library_sha256']
            or issued.noise.digest(issued.ROOT / '.tools/formal/cryptoverif2.13.tar.gz') != parent['archive_sha256']
            or issued.digest(original) != parent['game_sha256']
            or history.QUERIES != prior['structural_game']['queries']
            or set(parent['computational_bounds']) != set(issued.packet.TARGETS)
            or set(parent['correspondences']) != set(issued.STATEMENTS)):
        raise ValueError('different issued game, verifier, library or statements')
    return parent, original


def replay(work):
    parent, original = entities()
    monitored, structural = models(original)
    (work / 'annotated-all-queries.cv').write_text(monitored)
    all_queries = set(history.QUERIES)
    cases = {'issued_membership': (structural, all_queries)}
    for bit in ('false', 'true'):
        fixed = issued.once(structural, 'new secret_bit : bool;', f'let secret_bit = {bit} in')
        cases['fixed_' + bit] = (fixed, all_queries)
    lose_context = lambda site: site.replace('(context,is_initiator)', 'empty_bitstring')
    cases['lost_context'] = (issued.once(issued.once(structural,history.INSERT,lose_context(history.INSERT)),
                                         history.GET,lose_context(history.GET)), {'origin'})
    cases['wrong_publication_label'] = (issued.once(structural,history.FIRST,history.FIRST.replace('is_initiator','is_responder')),
                                        {'membership'})

    def check(case):
        name, (model, expected) = case
        result = verdicts(issued.run(work,name,model), expected)
        return name, {'game_sha256':issued.digest(model), **result}

    with ThreadPoolExecutor(max_workers=2) as pool:
        results = dict(pool.map(check,cases.items()))
    # Keep the computational and cost expressions referenced by the exact parent record;
    # the new statements are structural and add no public oracle channel or operation.
    accounting = {name:parent[name] for name in ('computational_bounds','time_aliases')}
    return {'issued_game_sha256':parent['game_sha256'], 'erased_game_sha256':issued.digest(original),
            'annotated_all_queries_sha256':issued.digest(monitored), 'proofs':results, 'queries':history.QUERIES,
            'parent_issued_receipt_sha256':PARENT_PIN, 'parent_history_receipt_sha256':PRIOR_PIN,
            'inherited_computational_queries':sorted(parent['computational_bounds']),
            'inherited_issuer_correspondences':sorted(parent['correspondences']),
            'inherited_resource_aliases':len(parent['time_aliases']),
            'inherited_bounds_and_costs_sha256':issued.digest(json.dumps(accounting,sort_keys=True,separators=(',',':'))),
            'checker_sha256':issued.noise.digest(Path(__file__)),
            **{key:parent[key] for key in ('cryptoverif','tool_sha256','archive_sha256','library_sha256')}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work', type=Path, help='retain generated models and complete verifier proofs in a new directory')
    args = parser.parse_args()
    if args.work:
        work = args.work.resolve()
        work.mkdir(parents=True)
        evidence = replay(work)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            evidence = replay(Path(tmp))
    print(json.dumps(evidence, indent=2, sort_keys=True))
