"""Replay or reproduce one native Arm64 Qwen control for the gated addressed receiver.

The local child supplies a credentialed ticket and readiness datagram. The
response receipt comes from the archived cover session. The reference pin
belongs to this control. The production x86 dispatcher profile is separate.

Run `replay` for the default checked-in positive archive. On an Arm64 Linux
host with strace and pidfs support, use `capture OUT --model MODEL
--reference REFERENCE`. A separately built and reviewed native reference
can be selected with --reference-sha256 for both capture and replay.
For a full-model miss use --kernel-notification-wait --seconds 2 --expected-bit 0.
Replay that capture using its output directory and --expected-bit 0.
"""
import argparse
from contextlib import ExitStack
import fcntl
import hashlib
from io import BytesIO
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from unittest.mock import patch

import addressed_reference as reference
import checkpoint_observer as observer
import dispatcher_reads
import mailbox_placement
import publication_timer
from replay_session import read_frames
import sender_exit_trace
import staged_dispatch
import ticket_endpoint
import writer_retirement


HERE = Path(__file__).resolve().parent
FIXTURE = HERE / 'arm64-direct-checkpoint-fixture'
COVER = HERE / 'dispatcher-cover-absolute-wait-fixture'
ARM_SHA = '07bd41beac395ecb80ecad05c38a38f419367dbb26e537a1f75072f82a19c380'
FORMAT = 'v3-arm64-direct-checkpoint-control-v1'
PROMPT = 'Привет!'


def load(path):
    return json.loads(path.read_bytes())


def save(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + '\n')


def archived_receipt():
    frames = read_frames((COVER / 'public-frames.bin').read_bytes())
    if hashlib.sha256(frames['response']).digest() != frames['receipt']:
        raise ValueError("archived receipt differs from the response")
    return frames['receipt']


def arm_process_inode(pid):
    # Apply the pinned 64-byte Linux pidfs information check on this native
    # control host. Production enrollment enforces its separate x86 ABI.
    if os.uname().machine != 'aarch64' or struct.calcsize('P') != 8:
        raise ValueError("capture requires native 64-bit Arm Linux")
    fd = os.pidfd_open(pid)
    try:
        mask, _, _, tgid = struct.unpack_from('=QQII', fcntl.ioctl(fd, 0xc040ff0b, bytes(64)))
        if not mask & 1 or tgid != pid:
            raise ValueError("pidfd differs from enrolled process")
        return os.fstat(fd).st_ino
    finally:
        os.close(fd)


CHILD = """
import os, socket, sys, time
sys.path.insert(0, sys.argv[1])
from public_ticks import wait_until
cutoff = int(sys.argv[3])
wait_until(cutoff)
os.write(0, bytes([1]))
bit = os.read(0, 1)
if bit not in (bytes([0]), bytes([1])):
    raise ValueError("invalid local ticket reply")
wait_until(cutoff + int(sys.argv[4]))
with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as sender:
    sender.sendto(bit, sys.argv[2])
time.sleep(.04)
sys.exit(int(bit != bytes([1])))
"""


def run_epoch(run, model, executable, pin, seconds, direct_joined_handoff=False, kernel_notification_wait=False, expected_bit=1, common_receipt_wait=False):
    if reference.digest(executable) != pin:
        raise ValueError("different enrolled Arm64 reference")
    session = run / 'session'
    session.mkdir()
    receipt = archived_receipt()
    with ExitStack() as resources:
        # Stage one immutable fixture input before admission. The strict
        # direct producer then hashes and inherits it without another copy.
        model_fd = resources.enter_context(mailbox_placement.sealed_image(
            model, mailbox_placement.CHECKPOINT_BYTES, reference.WEIGHTS, 'control-qwen-model'))
        resources.enter_context(patch.object(reference, 'REFERENCE_BUILDS', {pin}))
        resources.enter_context(patch.object(observer, 'enrolled_inode', arm_process_inode))
        reader = reference.DispatchReceiptReference(session / 'ready', seconds, executable,
                private_prompt=PROMPT.encode(), private_read_chunks=True, count_before_wait=True,
                direct_joined_handoff=direct_joined_handoff)
        reader.weights = Path(f'/proc/self/fd/{model_fd}')
        reader.immutable_direct_checkpoint = True
        reader.public_received = observer.MeasuredReceiptPublication(observer.PUBLICATION_DELAY_NS)
        reader.use_sender_exit_read_set()
        if kernel_notification_wait:
            reader.use_kernel_notification_wait()
        resources.enter_context(reader)
        wait = dict(receipt=reader.public_received, receipt_deadline=time.monotonic()+seconds+40) if common_receipt_wait else {}
        stage = resources.enter_context(staged_dispatch.StagedDispatch(reader.deadline, reader.forward_reader, **wait))
        child = resources.enter_context(subprocess.Popen(
            [sys.executable, '-c', CHILD, str(HERE), str(reader.path), str(reader.deadline),
             str(observer.DISPATCH_DELAY_NS)], stdin=reader.client_end))
        try:
            reader.enroll_client(child.pid)
            ticket = reader.supply(child, session, watch_pending=False)
            reader.request_forwarded()
            reader.forwarded(dict(receipt_matches_observed_response=True), BytesIO(receipt))
            reader.request_wake.result()
            if reference.digest(Path('/proc') / str(reader.decoder_child.pid) / 'exe') != pin:
                raise ValueError("mapped decoder differs from selected code")
            if expected_bit:
                reader.producer.join(seconds)
                if reader.producer.is_alive() or reader.record is None:
                    raise ValueError("direct Qwen producer did not supply its bounded record")
            reader.collect_forwarded(time.monotonic() + seconds + 40, stage.reader)
            if child.wait(timeout=5) != 1 - expected_bit:
                raise ValueError("stimulus child failed")
            ticket.join(5)
            if ticket.is_alive():
                raise ValueError("ticket exchange did not complete")
            retirement, publication = stage.finish()
            # A missed cutoff withholds the record while real preparation
            # continues. Keep the recipient reading through EOF during it.
            reader.producer.join(250)
            if reader.producer.is_alive() or reader.record is None:
                raise ValueError("direct Qwen preparation did not finish")
            checkpoint = reader.result(expected_bit)
            if direct_joined_handoff:
                checkpoint["joined_handoff"] = reference.DIRECT_JOINED_HANDOFF
        finally:
            if child.poll() is None:
                child.kill()
    record = dict(format=FORMAT, prompt=PROMPT, model_bytes=mailbox_placement.CHECKPOINT_BYTES,
                  checkpoint=checkpoint, addressed=reference.read_addressed_report(session/'addressed-reference.json', checkpoint),
                  notification_endpoint=load(session/'notification-endpoint.json'),
                  ticket_endpoint=load(session/'ticket-endpoint.json'),
                  ticket=load(session/'local-ticket.json'), ticket_stream=load(session/'ticket-stream.json'),
                  publication=publication, retirement=retirement)
    record['expected_bit'] = expected_bit
    save(run / 'control.json', record)


def replay(run, pin=ARM_SHA, expected_bit=None, common_receipt_wait=False):
    control = load(run / 'control.json')
    receiver = load(run / 'session/notification-reader.json')
    checkpoint = control['checkpoint']
    bit = control.get('expected_bit', 1)
    if type(bit) is not int or bit not in (0, 1) or (expected_bit is not None and bit != expected_bit):
        raise ValueError("different selected control outcome")
    addressed = control['addressed']
    expected = load(COVER / 'addressed-reference.json')
    if (control['format'] != FORMAT or control['prompt'] != PROMPT
            or control['model_bytes'] != mailbox_placement.CHECKPOINT_BYTES
            or addressed['binary'] != pin or addressed['weights'] != reference.WEIGHTS
            or addressed['reference_images'] != {'executable':'sealed-memfd','checkpoint':'immutable-fd'}
            or addressed['receipt'] != archived_receipt().hex() or addressed['record_hex'] != expected['record_hex']
            or addressed['answer_hex'] != (expected['answer_hex'] if bit else '')
            or addressed['answer'] != (expected['answer'] if bit else '')
            or addressed['private_text_present'] is not bool(bit) or addressed['private_input'] is not True
            or addressed['reader_after_forward'] is not True):
        raise ValueError("different control, checkout pins, archived Qwen result or handoff")
    if not (type(checkpoint['bit']) is int and checkpoint['bit'] == bit and checkpoint['sender_exit_wait'] == sender_exit_trace.READ_SET_PROFILE
            and checkpoint['publication_delay_ns'] == observer.PUBLICATION_DELAY_NS
            and checkpoint['publication_poll_ns'] == observer.RECEIPT_POLL_NS):
        raise ValueError("different notification or wait profile")
    start, cutoff = checkpoint['start_ns'], checkpoint['deadline_ns']
    seconds, remainder = divmod(cutoff - start, 10**9)
    if remainder or not 1 <= seconds <= 210:
        raise ValueError("invalid public cutoff budget")
    dispatch = cutoff + observer.DISPATCH_DELAY_NS
    receipt = checkpoint['observed_ns']
    lo, hi = checkpoint['publication_ns']
    events = addressed['events']
    direct = 'joined_handoff' in addressed or 'joined_handoff' in checkpoint
    if direct and (addressed.get('joined_handoff') != reference.DIRECT_JOINED_HANDOFF
            or checkpoint.get('joined_handoff') != reference.DIRECT_JOINED_HANDOFF
            or {'private_send_return_ns','private_read_return_ns'} & events.keys()):
        raise ValueError("different direct slot profile")
    published = 'slot_published_ns' if direct else 'private_send_return_ns'
    taken = 'slot_taken_ns' if direct else 'private_read_return_ns'
    success = events.get('client_success_seen_ns')
    if (not start <= events['request_forwarded_ns'] <= events['startup_wake_ns']
            <= events['decoder_started_ns'] <= events['prepared_ns']
            or events['forwarded_ns'] < events['request_forwarded_ns']
            or not dispatch <= receipt <= lo <= hi):
        raise ValueError("different request, receipt or model preparation chronology")
    if bit:
        if (events['prepared_ns'] >= cutoff or success is None or hi > success
                or not receipt + observer.PUBLICATION_DELAY_NS <= success <= events[published]
                <= events[taken] <= events['decoded_ns']):
            raise ValueError("different positive cutoff or delivery chronology")
    else:
        from notification_receiver import KERNEL_NOTIFICATION_WAIT
        if (not direct or checkpoint.get('notification_wait') != KERNEL_NOTIFICATION_WAIT
                or events['prepared_ns'] <= cutoff or set(events) != {
                    'request_forwarded_ns','startup_wake_ns','decoder_started_ns','prepared_ns','forwarded_ns'}):
            raise ValueError("zero control requires late preparation and no joined delivery")
    pid, inode = checkpoint['sender_pid'], checkpoint['enrolled_inode']
    endpoint = control['notification_endpoint']
    ticket = control['ticket']
    if (endpoint != dict(pid=pid,process_inode=inode,receiver=control['ticket_endpoint']['endpoints'][2])
            or any(type(ticket[key]) is not int for key in ('client_pid','local_receipt','bit'))
            or ticket['client_pid'] != pid or ticket['local_receipt'] != 1 or ticket['bit'] != bit):
        raise ValueError("different ticket, sender or receiver endpoint")
    if not bit and not ticket['sampled_ns'] < events['prepared_ns']:
        raise ValueError("negative control requires model preparation after the local ticket")
    ticket_endpoint.check(control['ticket_endpoint'], pid, inode)
    ticket_endpoint.check_stream(control['ticket_stream'], ticket, checkpoint, dict(target_ns=dispatch))
    wait = sender_exit_trace.check(sender_exit_trace.extract(run), receiver, checkpoint,
                                   addressed_send=bool(bit), require_read_set=True)
    timer = publication_timer.check(publication_timer.extract(run), receiver, checkpoint, success)
    answer = bytes.fromhex(addressed['answer_hex'])
    gate = events[taken] if bit else receipt + observer.PUBLICATION_DELAY_NS
    reads = dispatcher_reads.check(addressed['private_output_reads'], answer,
                                   events['forwarded_ns'], gate)
    if 'queued_before_wait' not in reads or 'poll_masks' not in reads:
        raise ValueError("missing counted private read observations")
    guard = writer_retirement.check(control['retirement'], cutoff, reads)
    marker = control['publication'].get('receipt_gate')
    if marker is not None and (not direct or marker != staged_dispatch.RECEIPT_GATE):
        raise ValueError("invalid staged wait for the cover source")
    if common_receipt_wait and marker is None:
        raise ValueError("shared staged receipt wait required")
    stage = staged_dispatch.check(control['publication'], cutoff, reads, gate, retirement=guard,
                                  checkpoint=checkpoint if marker else None)
    extra = {}
    if marker:
        extra["staged_receipt_wait"] = marker
        extra["checked_after_receipt_ns"] = stage["receipt_checked_ns"] - receipt
    if "final_writer_close_bracket_ns" in stage:
        extra["final_writer_close_bracket_ns"] = stage["final_writer_close_bracket_ns"]
    if direct:
        from direct_joined_trace import check as check_receiver, extract as extract_receiver
        enrolled = extract_receiver(run)
        extra["direct_joined_receiver"] = check_receiver(enrolled, receiver, checkpoint,
                                                         addressed_publication=bool(bit))
        if not bit:
            if (any(call in ('poll', 'ppoll', 'select', 'pselect6') for call in enrolled['calls'])
                    or stage['publication_bracket_ns'] is not None or 'final_writer_close_bracket_ns' not in stage):
                raise ValueError("zero control requires no readiness poll or payload and a measured final close")
            extra['late_preparation_after_cutoff_ns'] = events['prepared_ns'] - cutoff
            extra['credentialed_local_ticket'] = ticket['local_receipt']
            extra['notification_bit'] = bit
            extra['queued_before_wait'] = reads['queued_before_wait']
            extra['poll_masks'] = reads['poll_masks']
    return dict(**extra, arm64_reference_sha256=pin, model_sha256=addressed['weights'], record=addressed['record_hex'],
                answer=answer.decode(), cumulative_read_bytes=reads['cumulative_bytes'], eof_ns=reads['eof_ns'],
                sender_wait=wait, publication_timer=timer)


def capture(args):
    if args.output.exists():
        raise FileExistsError(args.output)
    # The short scratch pathname fits sockaddr_un independently of the final
    # archive location. Keep just the enrolled receiver's complete trace.
    with tempfile.TemporaryDirectory() as temporary:
        run = Path(temporary)
        calls = 'trace=recvmsg,poll,ppoll,pselect6,clock_nanosleep,close'
        raw = []
        if args.direct_joined_handoff:
            calls += ',clone,clone3,sendto,sendmsg,sendmmsg,write,writev,exit,exit_group'
            raw = ['-e','raw=sendto,sendmsg,sendmmsg,write,writev']
        profile_flags = ['--direct-joined-handoff'] if args.direct_joined_handoff else []
        if args.common_receipt_wait:
            profile_flags.append('--common-receipt-wait')
        if args.kernel_notification_wait:
            profile_flags.append('--kernel-notification-wait')
        subprocess.run(['strace', '-ff', '-qq', '-o', str(run/'checkpoint.timer'), '-e',
                        calls, *raw,
                        sys.executable, '-B', __file__, 'exercise', str(run), '--model', str(args.model.resolve()),
                        '--reference', str(args.reference.resolve()), '--reference-sha256',args.reference_sha256,
                        '--seconds',str(args.seconds), '--expected-bit', str(args.expected_bit), *profile_flags], check=True, timeout=args.seconds+300)
        result = replay(run, args.reference_sha256, args.expected_bit, args.common_receipt_wait)
        reader = load(run / 'session/notification-reader.json')
        args.output.mkdir(parents=True, exist_ok=False)
        (args.output / 'session').mkdir()
        for path in ('control.json','session/notification-reader.json',f"checkpoint.timer.{reader['tid']}"):
            shutil.copyfile(run/path,args.output/path)
        if args.direct_joined_handoff:
            from direct_joined_trace import extract as extract_receiver
            (args.output / f"checkpoint.timer.{reader['pid']}").write_text(extract_receiver(run)['clone'] + "\n")
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command',required=True)
    replay_parser = commands.add_parser('replay',help='validate an archived native control')
    replay_parser.add_argument('output',type=Path,nargs='?',default=FIXTURE)
    for mode in ('capture','exercise'):
        command = commands.add_parser(mode,help='run the traced control' if mode=='capture' else 'internal traced worker')
        command.add_argument('output',type=Path)
        command.add_argument('--reference',type=Path,required=True)
        command.add_argument('--kernel-notification-wait', action='store_true')
        command.add_argument('--direct-joined-handoff', action='store_true')
        command.add_argument('--model',type=Path,required=True)
        command.add_argument('--expected-bit', type=int, choices=(0,1), default=1,
                             help='select the completed local ticket outcome; zero requires late preparation')
        command.add_argument('--seconds',type=int,choices=range(1,211),metavar='1..210',default=90)
    replay_parser.add_argument('--expected-bit', type=int, choices=(0,1))
    for command in commands.choices.values():
        command.add_argument('--common-receipt-wait',action='store_true',help='require the shared qualified receipt wait at the final staged writer')
        command.add_argument('--reference-sha256',default=ARM_SHA,
                             help='independently enrolled native control executable digest')
    args = parser.parse_args()
    if args.command != 'replay' and (args.kernel_notification_wait or args.common_receipt_wait):
        args.direct_joined_handoff = True
    if args.command != 'replay' and not args.expected_bit and not args.kernel_notification_wait:
        parser.error("the late-preparation zero control requires --kernel-notification-wait")
    if args.command == 'exercise':
        run_epoch(args.output,args.model,args.reference,args.reference_sha256,args.seconds,args.direct_joined_handoff,args.kernel_notification_wait,args.expected_bit,args.common_receipt_wait)
        return
    result = capture(args) if args.command == 'capture' else replay(args.output,args.reference_sha256,args.expected_bit,args.common_receipt_wait)
    print(json.dumps(result,indent=2,ensure_ascii=False))


if __name__ == '__main__':
    main()
