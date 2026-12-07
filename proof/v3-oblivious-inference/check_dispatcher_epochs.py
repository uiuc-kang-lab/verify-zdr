"""Authenticate the historical x86 dispatcher epochs against the inspected service image.

ZDR_VERUS selects the toolchain for the checked module-ID parser. The default
offer-verifier digest is the enrolled x86 build. An alternate digest must come
from an independently trusted build. The archive identifies the external client
and supervisor. The Nitro signature authenticates the service.
"""
import argparse
from collections import Counter
from datetime import datetime
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from addressed_reference import digest
from check_receiver_image import match_launch
from development_profiles import DISPATCH_CLIENTS, PROFILES, SEPARATE_DEADLINES_POLICY
from relay_extent import module_tools, signed_module
from replay_session import VERIFIER, read_frames
from staged_dispatch import RECEIPT_GATE

HERE = Path(__file__).resolve().parent
# Sorted directory names and enrolled role pins fix the historical cohort.
ROSTER = '972040004620d9837a3252c72299350535bf4a4533dc5b6c217a77b4c9fd6139'
WITHOUT_IMAGE_RECORD = {'dispatcher-mailbox-real-peer-fixture', 'dispatcher-mailbox-real-shadow-fixture'}


def load(path):
    return json.loads(path.read_bytes())


def check_approval(approval, frames, at, policy_sha256):
    expected = dict(version=1, challenge=frames["challenge"].hex(), verification_time=at,
                    offer_sha256=hashlib.sha256(frames["offer"]).hexdigest(), policy_sha256=policy_sha256,
                    responder_key=frames["offer"][4:36].hex(), max_request_bytes=1052, max_response_bytes=16)
    if approval != expected or any(type(approval[k]) is not int for k in
                                   ("version", "verification_time", "max_request_bytes", "max_response_bytes")):
        raise ValueError("offer approval differs from the observed dispatcher epoch")


def check_epoch(folder, summary, measured, verifier, work, tools, *, profiles=PROFILES, policy_pin=SEPARATE_DEADLINES_POLICY):
    policy = folder/'policy.json'
    if digest(policy) != policy_pin or summary['policy_sha256'] != policy_pin:
        raise ValueError('different dispatcher policy')
    pcrs = measured['pcrs']
    enrolled = load(policy)
    if (set(pcrs) != {'PCR0','PCR1','PCR2'} or any(enrolled[k.lower()] != v for k,v in pcrs.items())
            or (measured['image_sha256'], summary['client_sha256'], policy_pin) not in profiles):
        raise ValueError('different measured image or enrolled client')
    image_record = folder/'image-replay.json'
    if image_record.is_file():
        if load(image_record) != measured:
            raise ValueError('different per-session image record')
    elif folder.name not in WITHOUT_IMAGE_RECORD:
        raise ValueError('missing per-session image record')
    run = load(folder/'result.json')
    first, last = (int(datetime.fromisoformat(run[k]).timestamp()) for k in ('started_utc','finished_utc'))
    # The two mailbox archives recorded launch times without an offer sample.
    if folder.name in WITHOUT_IMAGE_RECORD:
        at = last
    else:
        at = summary['offer_observed_at']
        if not first <= at <= summary['first_flight_observed_at'] <= last:
            raise ValueError('offer outside launch bracket')
    if first > last or run['passed'] is not True or run['remaining_enclaves']:
        raise ValueError('incomplete dispatcher launch')
    frames = read_frames((folder/'public-frames.bin').read_bytes())
    approval = json.loads(subprocess.check_output(
        [verifier, policy, frames['challenge'].hex(), str(at)], input=frames['offer']))
    check_approval(approval, frames, at, policy_pin)
    module = signed_module(frames['offer'], run['launch'], work, tools)
    match_launch(module, run, pcrs, tools[1])
    return module


def audit(verifier, pin):
    if digest(verifier) != pin:
        raise ValueError('different offer verifier')
    measured = load(HERE/'receiver-image-evidence.json')['image']
    sessions = {}
    for p in sorted(HERE.glob('*-fixture/summary.json')):
        summary = load(p)
        if summary.get('client_sha256') in DISPATCH_CLIENTS:
            sessions[p.parent] = summary
    roster = ''.join(f"{p.name} {s['client_sha256']}\n" for p,s in sessions.items())
    if hashlib.sha256(roster.encode()).hexdigest() != ROSTER:
        raise ValueError('historical dispatcher roster or role differs')
    roles = Counter()
    modules = set()
    shared_writer_markers = 0
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        tools = module_tools(work)
        for folder, summary in sessions.items():
            module = check_epoch(folder, summary, measured, verifier, work, tools)
            if module in modules:
                raise ValueError('reused signed enclave module')
            modules.add(module)
            role = 'genuine' if summary['client_sha256'] == DISPATCH_CLIENTS[0] else 'cover'
            roles[role] += 1
            shared_writer_markers += summary.get('staged_publication',{}).get('receipt_gate') == RECEIPT_GATE
    return dict(signed_epochs=roles, distinct_modules=len(modules), image_sha256=measured['image_sha256'],
                per_session_image_records=sum((p/'image-replay.json').is_file() for p in sessions),
                reported_shared_writer_markers=shared_writer_markers)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('verifier', type=Path)
    parser.add_argument('--verifier-sha256', default=VERIFIER)
    args = parser.parse_args()
    print(json.dumps(audit(args.verifier.resolve(), args.verifier_sha256), indent=2))
