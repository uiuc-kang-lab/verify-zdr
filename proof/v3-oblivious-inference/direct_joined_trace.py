"""Audit receiver output syscall entries from enrolled thread creation through clean exit."""
import argparse
import json
from pathlib import Path
import re

from addressed_reference import DIRECT_JOINED_HANDOFF as PROFILE
from checkpoint_observer import DISPATCH_DELAY_NS
from dispatcher_trace import CLONE
from notification_receiver import KERNEL_NOTIFICATION_WAIT
from sender_exit_trace import check as check_sender_wait, project as project_sender_wait


OUTPUT_CALLS = ('sendto', 'sendmsg', 'sendmmsg', 'write', 'writev')
EXIT = re.compile(r'exit\(0\)\s+= \?')
CALL = re.compile(r'([a-z_][a-z_0-9]*)\(')


def extract(run, reader=None):
    if reader is None:
        reader = json.loads((run / 'session/notification-reader.json').read_bytes())
    parent_trace = run / f"checkpoint.timer.{reader['pid']}"
    births = [row for row in parent_trace.read_text().splitlines()
              if (child := CLONE.fullmatch(row)) and int(child[1]) == reader['tid']]
    if len(births) != 1:
        raise ValueError("missing or ambiguous receiver thread creation")
    raw = (run / f"checkpoint.timer.{reader['tid']}").read_text().splitlines()
    if not raw or not EXIT.fullmatch(raw[-1]):
        raise ValueError("receiver trace missing terminal exit(0)")
    calls = []
    syscall_rows = []
    for row in raw:
        if row.startswith('--- SIG') and row.endswith(' ---'):
            continue
        call = CALL.match(row)
        if not call or '<unfinished ...>' in row or '= ' not in row:
            raise ValueError("incomplete or unclassified enrolled receiver trace row")
        calls.append(call[1])
        syscall_rows.append(row)
    wait = project_sender_wait(reader, raw)
    end = syscall_rows.index(wait["rows"][-1], calls.index("recvmsg"))
    # Project all output attempts, including failures, to names only. The
    # accepted packet and pidfd wait are public and rechecked independently.
    return {"creator_pid": reader['pid'], "clone": births[0], "calls": calls,
            "terminal": raw[-1], "wait_close_index": end, "sender_wait": wait}


def check(record, reader, checkpoint, *, addressed_publication=False, require_kernel_notification_wait=False):
    if (set(record) != {'creator_pid', 'clone', 'calls', 'terminal', 'wait_close_index', 'sender_wait'}
            or type(record['creator_pid']) is not int or not 0 < record['creator_pid'] == reader['pid']
            or reader['pid'] == reader['tid'] or checkpoint.get('joined_handoff') != PROFILE):
        raise ValueError("different direct-slot receiver or profile")
    deadline = checkpoint.get('deadline_ns')
    observed = checkpoint.get('observed_ns')
    if (type(deadline) is not int or type(observed) is not int
            or observed < deadline + DISPATCH_DELAY_NS):
        raise ValueError("missing or early dispatcher receipt in direct handoff")
    birth = CLONE.fullmatch(record['clone'])
    if not birth or int(birth[1]) != reader['tid']:
        raise ValueError("different receiver thread creation")
    calls = record['calls']
    if (not isinstance(calls, list) or not all(isinstance(call, str) and re.fullmatch('[a-z_][a-z_0-9]*', call)
                                               for call in calls)
            or calls.count('recvmsg') != 1 or calls.count('exit') != 1 or calls[-1] != 'exit'
            or 'exit_group' in calls or not EXIT.fullmatch(record['terminal'])):
        raise ValueError("incomplete enrolled receiver trace through clean exit")
    if any(call in OUTPUT_CALLS for call in calls):
        raise ValueError("enrolled receiver issued a send or write syscall")
    wait = check_sender_wait(record['sender_wait'], reader, checkpoint, addressed_publication, require_read_set=True)
    first = calls.index('recvmsg')
    extra = {}
    if require_kernel_notification_wait or 'notification_wait' in checkpoint:
        if checkpoint.get('notification_wait') != KERNEL_NOTIFICATION_WAIT:
            raise ValueError("different kernel notification wait profile")
        if any(call in ('poll', 'ppoll', 'pselect6', 'select') for call in calls[:first]):
            raise ValueError("readiness wait before blocking notification recvmsg")
        # The typed sender wait requires a unique, successful credentialed
        # recvmsg on reader['fd']. Failed or interrupted receives cannot
        # certify this completed-receipt profile.
        extra['notification_wait'] = dict(profile=KERNEL_NOTIFICATION_WAIT, fd=reader['fd'],
                                          recvmsg_returns=1, preliminary_readiness_calls=0)
    end = record['wait_close_index']
    if type(end) is not int or not first < end < len(calls) - 1 or calls[end] != 'close':
        raise ValueError("sender wait missing from receiver syscall census")
    watched = {'recvmsg', 'clock_nanosleep', 'poll', 'ppoll', 'pselect6', 'select'}
    actual = [name for name in calls[first:end] if name in watched] + ['close']
    if actual != [CALL.match(row)[1] for row in record['sender_wait']['rows']]:
        raise ValueError("sender wait differs from complete receiver syscall census")
    return dict(tid=reader['tid'], thread_inode=reader['thread_inode'], output_calls=list(OUTPUT_CALLS),
                output_attempts=0, terminal='exit(0)', traced_calls=len(calls), sender_wait=wait, **extra)


def check_available_sources(record, session, reader):
    standalone = session / 'sender-exit-trace.json'
    if standalone.exists() and record['sender_wait'] != json.loads(standalone.read_bytes()):
        raise ValueError("different raw wait in direct handoff and sender exit records")
    run = session.parent
    paths = [run / f"checkpoint.timer.{reader[key]}" for key in ('tid', 'pid')]
    if any(path.exists() for path in paths):
        if not all(path.is_file() for path in paths) or record != extract(run, reader):
            raise ValueError("direct handoff differs from original receiver traces")


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('run', type=Path, help='completed launch with session and per-thread checkpoint traces')
    print(json.dumps(extract(cli.parse_args().run), indent=2))
