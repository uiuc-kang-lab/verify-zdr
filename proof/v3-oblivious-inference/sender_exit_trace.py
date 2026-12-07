"""Audit a completed receiver trace from its credentialed recvmsg to pidfd close.

The per-thread projection comes from the launcher's trace. Descriptor identity
across the interval also relies on the receiver retaining its SCM_PIDFD and
the launcher controlling its descriptor table. A stopped or interrupted poll
outside the accepted trace format cannot certify a completed wait.
"""
import argparse
import json
from pathlib import Path
import re

from replay_wake_order import restarted_stamp, stamp
from sender_exit_readset import EXIT_TIMEOUT_NS, PROFILE as READ_SET_PROFILE


def credentialed_receive(data, capacity):
    return re.compile(
        r'recvmsg\((\d+), \{msg_name=(?:NULL|0x[0-9a-f]+), msg_namelen=\d+ => 0, '
        r'msg_iov=\[\{iov_base="' + data + r'", iov_len=' + str(capacity) + r'\}\], msg_iovlen=1, '
        r'msg_control=\[\{cmsg_len=28, cmsg_level=SOL_SOCKET, cmsg_type=SCM_CREDENTIALS, '
        r'cmsg_data=\{pid=(\d+), uid=\d+, gid=\d+\}\}, '
        r'\{cmsg_len=20, cmsg_level=SOL_SOCKET, cmsg_type=SCM_PIDFD, cmsg_data=(\d+)\}\], '
        r'msg_controllen=56, msg_flags=MSG_CMSG_CLOEXEC\}, MSG_CMSG_CLOEXEC\)\s+= 1'
    )


RECEIVE = credentialed_receive(r'\\([01])', 2)
CLOSE = re.compile(r'close\((\d+)\)\s+= 0')
TIMESPEC = r'\{tv_sec=(\d+), tv_nsec=(\d+)\}'


def extract(run):
    reader = json.loads((run / 'session/notification-reader.json').read_bytes())
    raw = (run / f"checkpoint.timer.{reader['tid']}").read_text().splitlines()
    return project(reader, raw)


def project(reader, raw):
    receives = [i for i, row in enumerate(raw) if row.startswith('recvmsg(')]
    if len(receives) != 1 or not (receipt := RECEIVE.fullmatch(raw[receives[0]])):
        raise ValueError("expected one decoded credentialed receipt on the enrolled thread")
    rows = []
    for row in raw[receives[0]:]:
        if re.match(r'<\.\.\. (?:recvmsg|poll|ppoll|pselect6|select|close|clock_nanosleep) resumed>', row):
            raise ValueError("split syscall in sender wait trace")
        if row.startswith(('recvmsg(', 'clock_nanosleep(', 'poll(', 'ppoll(', 'pselect6(', 'select(')):
            rows.append(row)
        elif row.startswith(f'close({receipt[4]})'):
            rows.append(row)
            if CLOSE.fullmatch(row):
                break
    else:
        raise ValueError("missing close of received pidfd")
    return dict(tid=reader['tid'], thread_inode=reader['thread_inode'], rows=rows)


def poll_result(row, fd):
    request = rf'\(\[\{{fd={fd}, events=POLLIN\}}\], 1, '
    if row.startswith('ppoll('):
        request = 'ppoll' + request + r'\{tv_sec=250, tv_nsec=0\}, NULL, (?:0|8)\)'
    else:
        request = 'poll' + request + r'250000\)'
    completion = rf'1 \(\[\{{fd={fd}, revents=(POLL(?:IN|HUP|ERR|NVAL)(?:\|POLL(?:IN|HUP|ERR|NVAL))*)\}}\]'
    if row.startswith('ppoll('):
        completion += ', left ' + TIMESPEC
    match = re.fullmatch(request + r'\s+= ' + completion + r'\)', row)
    if match:
        mask = match[1].split('|')
        if len(set(mask)) != len(mask):
            raise ValueError("duplicate pidfd poll return flags")
        result = dict(syscall=row.partition('(')[0], timeout_ms=250000, revents=mask)
        if len(match.groups()) == 3:
            sec, ns = int(match[2]), int(match[3])
            if ns >= 10**9 or sec * 10**9 + ns > 250 * 10**9:
                raise ValueError("invalid remaining pidfd poll timeout")
            result['remaining_ns'] = sec * 10**9 + ns
        return result
    if re.fullmatch(request + r'\s+= 0 \(Timeout\)', row):
        return dict(syscall=row.partition('(')[0], timeout_ms=250000, revents=[])
    raise ValueError("different sender pidfd, requested timeout, event mask or poll result")


def read_set_result(rows, begin, fd):
    """Retain every requested timeout and the visible return on a singleton read set."""
    request = re.compile(rf'pselect6\({fd+1}, \[{fd}\], NULL, NULL, ' + TIMESPEC
                         + r', \{sigmask=NULL, sigsetsize=8\}\)\s+= (.*)')
    ready = re.compile(rf'1 \(in \[{fd}\], left ' + TIMESPEC + r'\)')
    interrupted = {'? ERESTARTNOHAND (To be restarted if no handler)', '-1 EINTR (Interrupted system call)'}
    requests = []
    summary = dict(syscall='pselect6', requested_ns=requests)
    for i in range(begin, len(rows)):
        attempt = request.fullmatch(rows[i])
        if not attempt:
            break
        sec, ns = int(attempt[1]), int(attempt[2])
        timeout = sec * 10**9 + ns
        if ns >= 10**9 or timeout > EXIT_TIMEOUT_NS:
            raise ValueError("invalid read-set timespec")
        if (not requests and timeout != EXIT_TIMEOUT_NS) or (requests and timeout > requests[-1]):
            raise ValueError("invalid initial or retry read-set timeout")
        requests.append(timeout)
        if attempt[3] in interrupted:
            summary.setdefault('interruptions', []).append(attempt[3].split()[1])
            # The userspace deadline may expire while handling the interruption.
            # The close attests only that no further wait result was observed.
            if i + 1 < len(rows) and CLOSE.fullmatch(rows[i + 1]):
                return dict(summary, readable=False, interrupted_before_close=True), i + 1
            continue
        if attempt[3] == '0 (Timeout)':
            return dict(summary, readable=False), i + 1
        completed = ready.fullmatch(attempt[3])
        if completed:
            sec, ns = int(completed[1]), int(completed[2])
            left = sec * 10**9 + ns
            if ns >= 10**9 or left > timeout:
                raise ValueError("invalid remaining read-set timeout")
            return dict(summary, readable=True, remaining_ns=left), i + 1
        break
    raise ValueError("missing completed single-descriptor sender read-set wait")


def check(record, reader, checkpoint, addressed_send=False, require_read_set=False):
    if not isinstance(record, dict) or set(record) != {'tid', 'thread_inode', 'rows'}:
        raise ValueError("invalid sender exit trace record")
    for key in ('tid', 'thread_inode'):
        if type(record[key]) is not int or record[key] <= 0 or record[key] != reader[key]:
            raise ValueError("different enrolled notification thread")
    if type(reader.get('fd')) is not int or reader['fd'] < 0:
        raise ValueError("invalid enrolled reader descriptor")
    rows = record['rows']
    if not isinstance(rows, list) or len(rows) < 3 or not all(isinstance(row, str) for row in rows):
        raise ValueError("missing receipt, gate or descriptor close")
    receipt = RECEIVE.fullmatch(rows[0])
    if not receipt:
        raise ValueError("invalid credentialed receive row")
    sock, bit, pid, fd = map(int, receipt.groups())
    if (sock != reader['fd'] or fd == sock or bit != checkpoint.get('bit')
            or pid <= 0 or pid != checkpoint.get('sender_pid')
            or type(checkpoint.get('sender_inode')) is not int or checkpoint['sender_inode'] <= 0
            or checkpoint['sender_inode'] != checkpoint.get('enrolled_inode')
            or type(checkpoint.get('observed_ns')) is not int
            or type(checkpoint.get('publication_delay_ns')) is not int or checkpoint['publication_delay_ns'] <= 0):
        raise ValueError("different enrolled receipt socket, readiness, process identity or gate")
    target = checkpoint['observed_ns'] + checkpoint['publication_delay_ns']
    i = 1
    while i < len(rows) and restarted_stamp(rows[i]) == target:
        i += 1
    if i >= len(rows) or stamp(rows[i]) != target:
        raise ValueError("sender wait must follow completion of the absolute receipt gate")
    i += 1
    profile = checkpoint.get('sender_exit_wait')
    if (require_read_set or 'sender_exit_wait' in checkpoint) and profile != READ_SET_PROFILE:
        raise ValueError("different sender exit wait profile")
    result = dict(pidfd=fd, gate_ns=target, gate_interruptions=i - 2)
    both = "sender_exit_receipts" in checkpoint
    if both and (checkpoint["sender_exit_receipts"] != "both" or profile != READ_SET_PROFILE):
        raise ValueError("invalid sender exit receipt selection")
    readable = False
    if profile == READ_SET_PROFILE:
        result['profile'] = profile
        if bit or both:
            result['read_set'], i = read_set_result(rows, i, fd)
            readable = result['read_set']['readable']
    elif bit:
        if i >= len(rows):
            raise ValueError("missing sender exit poll")
        result['poll'] = poll_result(rows[i], fd)
        readable = 'POLLIN' in result['poll']['revents']
        i += 1
    if addressed_send and not (bit and readable):
        raise ValueError("addressed send without a readable sender pidfd")
    if i + 1 != len(rows) or not (close := CLOSE.fullmatch(rows[i])) or int(close[1]) != fd:
        raise ValueError("unexpected observed syscall before the pidfd close")
    return result


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('run', type=Path, help='launch directory with session/ and checkpoint.timer.TID')
    print(json.dumps(extract(cli.parse_args().run), indent=2))
