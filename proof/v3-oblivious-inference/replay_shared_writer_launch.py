"""Replay two completed session.launch output trees for the x86 shared-writer profile.

Point --image at the service.eif used for both launches. Use an original launch
tree for each role, including the raw checkpoint.timer files beside session/.
Run with Python 3.11+ and ZDR_VERUS for the signed module-ID extractor. The capture trees are read only.

For the matched public boundary64 control, capture sequentially on the eligible host:
  session.py launch BUNDLE GENUINE REAL_RUN --checkpoint-seconds 210 --gate-publication --receipt-gated-output --fixture-case boundary64
  session.py launch BUNDLE COVER COVER_RUN --checkpoint-seconds 210 --gate-publication --receipt-gated-output --addressed-reference REFERENCE
Replay with:
  replay_shared_writer_launch.py BUNDLE/service.eif VERIFIER REAL_RUN COVER_RUN
Supply --private-prompt and --reference-binary to replay a private-input capture.
"""
import argparse
import json
from pathlib import Path
import tempfile

from addressed_reference import digest_size
from check_dispatcher_epochs import check_epoch
from compare_cover_transport import compare
from development_profiles import DISPATCH_COVER, DISPATCH_REAL, FIXTURE_CASES, PROFILES
from relay_extent import module_tools
from replay_session import VERIFIER
from staged_dispatch import RECEIPT_GATE

HERE = Path(__file__).resolve().parent


def load(path):
    return json.loads(path.read_bytes())


def measured_image(path):
    measured = load(HERE / 'receiver-image-evidence.json')['image']
    enrolled, = {p.image for p in PROFILES if p.client in (DISPATCH_REAL, DISPATCH_COVER)}
    if digest_size(path) != (enrolled, measured['image_bytes']) or measured['image_sha256'] != enrolled:
        raise ValueError('different EIF from the inspected dispatcher service')
    return measured


def session_view(run, destination, client, measured):
    raw = run / 'session'
    report = load(raw / 'summary.json')
    if (report['client_sha256'] != client
            or report.get('staged_publication', {}).get('receipt_gate') != RECEIPT_GATE):
        raise ValueError('different dispatcher role or shared receipt wait')
    session = destination / 'session'
    session.mkdir(parents=True)
    for file in raw.iterdir():
        if file.is_file() and file.name not in ('result.json', 'image-replay.json'):
            (session / file.name).symlink_to(file.resolve())
    # The launcher writes the result next to session/. Old exported fixtures
    # put it inside session/. Reject conflicting records instead of masking one.
    result = run / 'result.json'
    if (raw / 'result.json').exists() and load(raw / 'result.json') != load(result):
        raise ValueError('different nested and outer launch results')
    (session / 'result.json').symlink_to(result.resolve(strict=True))
    if (raw / 'image-replay.json').exists() and load(raw / 'image-replay.json') != measured:
        raise ValueError('recorded image differs from the supplied EIF')
    (session / 'image-replay.json').write_text(json.dumps(measured))

    # Direct-joined replay re-extracts the full receiver syscall census
    # whenever its two raw traces are present. Require both on fresh runs.
    reader = load(raw / 'notification-reader.json')
    for name in ('pid', 'tid'):
        value = reader[name]
        if type(value) is not int or value <= 0:
            raise ValueError('invalid receiver task ID')
        trace = run / f'checkpoint.timer.{value}'
        (destination / trace.name).symlink_to(trace.resolve(strict=True))
    return session, report


def replay_pair(image, verifier, genuine, cover, fixture_case='boundary64', private_prompt=None,
                reference_binary=None, reference_checkpoint=None):
    verifier = verifier.resolve()
    if digest_size(verifier)[0] != VERIFIER:
        raise ValueError('different enrolled x86 offer verifier')
    measured = measured_image(image)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        actual, actual_report = session_view(genuine, work/'genuine', DISPATCH_REAL, measured)
        prepared, cover_report = session_view(cover, work/'cover', DISPATCH_COVER, measured)
        comparison = compare(verifier, actual, prepared, fixture_case=fixture_case, private_prompt=private_prompt,
                             reference_binary=reference_binary, reference_checkpoint=reference_checkpoint,
                             require_common_receipt_wait=True)
        tools = module_tools(work)
        modules = [check_epoch(folder, report, measured, verifier, work, tools)
                   for folder, report in ((actual, actual_report), (prepared, cover_report))]
        if modules[0] == modules[1]:
            raise ValueError('reused signed service module')
    return dict(signed_modules=dict(genuine=modules[0], cover=modules[1]),
                image_sha256=measured['image_sha256'], paired_replay=comparison)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('image', 'verifier', 'genuine', 'cover'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--fixture-case', choices=FIXTURE_CASES, default='boundary64')
    parser.add_argument('--private-prompt', type=Path)
    parser.add_argument('--reference-binary', type=Path)
    parser.add_argument('--reference-checkpoint', type=Path)
    print(json.dumps(replay_pair(**vars(parser.parse_args())), indent=2))
