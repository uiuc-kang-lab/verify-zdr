#!/usr/bin/env python3
"""Replay the two endpoint constructors and their same-session application result."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import sys
import tempfile

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
STAGE=runpy.run_path(str(HERE/'stage.py'))
RUNNER=runpy.run_path(str(ROOT/'proof/offer-qualification/check.py'))
SOURCE='owned_duplex_session.rs'
SIBLINGS=('monitored-client-session','monitored-session-owner','duplex-application-response')
CONTROLS=[
    ('omit one end of the request relay','completed',
     'c.sent.skip(c.tx.len() as int)==s.received.skip(s.rx.len() as int)',
     'c.sent.skip(c.tx.len() as int)==c.sent.skip(c.tx.len() as int)'),
    ('exchange the owning epoch key and challenge','transfer_epoch',
     'epochs[i].key@==e.transport.session().key@','epochs[i].key@==e.challenge@'),
    ('use another receipt at the completed service','completed',
     'e.receipt==h.receipt && e.receipt==D::digest(e.response_cipher)@',
     'e.receipt==h.receipt && e.receipt==D::digest(e.request_cipher)@'),
]


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def stage(work):
    return STAGE['stage'](work)[0]


def source_control(lib):
    text=lib.with_name('effects.rs').read_text()
    body=STAGE['function'](text,'pub fn connect_at_decision<')
    store='    proof { *cut=Ghost(Some(crate::owned_decision::at(port,log@,time@))); }\n'
    anchor='    let accepted=match client::approve_monitored('
    changed=STAGE['once'](STAGE['once'](body,store,''),anchor,store+anchor)
    if STAGE['normalized'](body)!=STAGE['normalized'](changed):
        raise ValueError('the cut-site mutation also changed runtime code')
    try:
        STAGE['capture_site'](changed,store)
    except ValueError as error:
        if 'approval snapshot moved away' not in str(error):raise
        return 'rejected a pre-approval snapshot with identical executable erasure'
    raise ValueError('accepted a snapshot from before approval')


def receipts():
    pins=json.loads((HERE/'parents.json').read_bytes())
    if set(pins)!={f'proof/{name}/evidence.json' for name in SIBLINGS}:
        raise ValueError('expected all three direct proof receipts')
    out={}
    for name,h in pins.items():
        if sha(ROOT/name)!=h:raise ValueError('changed parent '+name)
        receipt=json.loads((ROOT/name).read_bytes())
        for file,digest in (receipt['inputs_sha256']|receipt.get('parents_sha256',{})).items():
            if sha(ROOT/file)!=digest:raise ValueError('changed parent source '+file)
        out[Path(name).parent.name]=receipt
    return pins,out


def trees(lib):
    return {str(p.relative_to(lib.parent)):sha(p) for p in sorted(lib.parent.rglob('*.rs'))}


def declaration(path, head, indentation=""):
    source = path.read_text()
    start = source.index(head)
    opening = source.index("\n" + indentation + "{", start) + len(indentation) + 1
    return source[start:STAGE["erase"]["block_end"](source, opening)]


def parent_bindings(lib, prior, work):
    # The three independent stages differ. Validate each complete parent, then
    # check that its public declarations used by the combination stayed exact.
    modules = {
        "monitored-session-owner": ["monitored_session_owner.rs", "monitored_owner_approval.rs"],
        "duplex-application-response": ["duplex_response.rs"],
        "monitored-client-session": ["attested_client_session.rs"],
    }
    declarations = {
        "duplex-application-response": [
            ("effects.rs", "pub fn serve<", ""),
            ("server.rs", "pub proof fn offered_deployment<", "    "),
        ],
        "monitored-client-session": [
            ("effects.rs", "pub fn connect_monitored<", ""),
            ("monitored_client_session.rs", "fn connect<", ""),
            ("monitored_client_session.rs", "pub fn authorize<'a", ""),
        ],
    }
    obligations = {}
    for name in SIBLINGS:
        with tempfile.TemporaryDirectory(dir=work) as temporary:
            entry = "check.py" if name == "monitored-session-owner" else "stage.py"
            separate = runpy.run_path(str(ROOT / "proof" / name / entry))["stage"](Path(temporary))
            if trees(separate) != prior[name]["staged_modules_sha256"]:
                raise ValueError("changed independent " + name + " stage")
            for filename in modules[name]:
                if sha(separate.with_name(filename)) != sha(lib.with_name(filename)):
                    raise ValueError("changed integrated " + filename)
            for filename, head, indentation in declarations.get(name, []):
                original = declaration(separate.with_name(filename), head, indentation)
                integrated = declaration(lib.with_name(filename), head, indentation)
                if original != integrated:
                    raise ValueError("different integrated " + head)
        obligations[name] = prior[name]["strict_verus_obligations"]
    return obligations


def prove(verus,work):
    lib,erased=STAGE['stage'](work)
    args=[verus,'--crate-type','lib','--num-threads','1','--rlimit','60','--triggers-mode','silent']
    count=RUNNER['strict']([*args,'--no-cheating',lib],work)
    tests={}
    target=lib.with_name(SOURCE)
    original=target.read_text()
    for label,fn,old,new in CONTROLS:
        try:
            target.write_text(STAGE['once'](original,old,new))
            status,report=RUNNER['capture']([*args,'--verify-only-module','owned_duplex_session',
                '--verify-function','*'+fn,lib],work,ok=False)
        finally:
            target.write_text(original)
        errors=sorted(set(re.findall(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$',report,re.M)))
        if (not status or not errors or SOURCE+':' not in report or re.search(r'timeout|timed out|rlimit|resource limit|error\[E',report,re.I)
                or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',report,re.M)):
            raise ValueError('unexpected mutation result for '+label+'\n'+report)
        tests[label]=errors
    return {'staged_modules_sha256':trees(lib),'source_binding_sha256':erased,'strict_verus_obligations':count,
        'semantic_controls':tests,'capture_control':source_control(lib),'tools_sha256':{
            name:sha(verus.parent/name) for name in ['verus','rust_verify','vstd.vir','z3']}}


def freeze(results,work):
    pins,prior=receipts()
    lib,erased=STAGE['stage'](work)
    if trees(lib)!=results['staged_modules_sha256'] or erased!=results['source_binding_sha256']:
        raise ValueError('final stage differs from the verified sources')
    for p in prior.values():
        if results['tools_sha256']!=p['tools_sha256']:raise ValueError('different parent theorem toolchain')
    obligations=parent_bindings(lib,prior,work)
    files=[HERE/name for name in ['check.py','stage.py','cut.rs','session.rs','parents.json','README.md']]
    files+=[ROOT/'proof'/name/entry for name,entry in (
        ('monitored-client-session','stage.py'),('monitored-session-owner','check.py'),('duplex-application-response','stage.py'),
        ('offer-verifier-queries','erasure.py'),('offer-qualification','check.py'),
        ('noise-packets','check_executable_observer.py'))]
    return {'schema':1,**results,'parents_sha256':pins,'parent_obligations':obligations,
        'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in files},
        'client_producer':'owned_duplex_session::authorize','service_producer':'owned_duplex_session::serve',
        'theorem':'owned_duplex_session::completed','epoch_theorem':'owned_duplex_session::transfer_epoch',
        'approval_snapshot_after_success_before_first_noise_write':True,
        'verus_threads':1,'service_result_independent_of_issuer_history_assumptions':True,'at_decision_ownership_exceptions':5,
        'requires_complete_relay_segments':True,'directed_record_opening_premises':2,
        'requires_genuine_issuer_history_and_root_enrollment_for_ownership':True,
        'verified_operator_release_or_live_hardware':False}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.verus is None:
        parser.error("source scripts/env.sh or supply --verus")
    with tempfile.TemporaryDirectory(prefix="owned-duplex-proof-") as run:
        results = prove(args.verus.resolve(), Path(run))
    with tempfile.TemporaryDirectory(prefix="owned-duplex-pins-") as final:
        record = json.dumps(freeze(results, Path(final)), indent=2, sort_keys=True) + "\n"
    if args.check:
        if record != (HERE / "evidence.json").read_text():
            raise ValueError("different owned duplex session evidence")
        print("matched owned duplex session evidence")
    else:
        print(record, end="")
