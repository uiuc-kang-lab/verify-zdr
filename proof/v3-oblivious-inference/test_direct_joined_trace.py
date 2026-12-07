"""Exercise a full Linux trace of the enrolled direct slot receiver."""
import hashlib
import json
import os
from pathlib import Path
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch

from checkpoint_observer import DISPATCH_DELAY_NS, PUBLICATION_DELAY_NS
from direct_joined_trace import OUTPUT_CALLS, PROFILE, check, check_available_sources, extract
from notification_receiver import KERNEL_NOTIFICATION_WAIT, PASS_PIDFD, TIMEVAL, received_packet
from public_ticks import wait_until
from sender_exit_readset import PROFILE as READ_SET, wait_for_sender_exit_read_set


def live(run, bit, send_after, kernel_wait):
    session = run / 'session'
    session.mkdir()
    receiver, sender = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
    if kernel_wait:
        receiver.setblocking(True)
        receiver.setsockopt(socket.SOL_SOCKET, socket.SO_RCVTIMEO, TIMEVAL.pack(5, 0))
    else:
        receiver.settimeout(5)
    receiver.setsockopt(socket.SOL_SOCKET, socket.SO_PASSCRED, 1)
    receiver.setsockopt(socket.SOL_SOCKET, PASS_PIDFD, 1)
    signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGCHLD})
    pid = os.fork()
    if pid == 0:
        sender.send(bytes([bit]))
        os._exit(0)
    process_fd = os.pidfd_open(pid)
    enrolled_inode = os.fstat(process_fd).st_ino
    os.close(process_fd)
    os.waitpid(pid, 0)
    reader = dict(pid=os.getpid(), fd=receiver.fileno())
    checkpoint = {}

    def receive():
        tid = threading.get_native_id()
        thread_fd = os.pidfd_open(tid, os.O_EXCL)
        reader.update(tid=tid, thread_inode=os.fstat(thread_fd).st_ino)
        os.close(thread_fd)
        with received_packet(receiver) as (data, observed, sender_pid, sender_fd):
            assert sender_pid == pid and data[0] == bit
            checkpoint.update(bit=bit, sender_pid=pid, sender_inode=os.fstat(sender_fd).st_ino,
                              enrolled_inode=enrolled_inode, observed_ns=observed, deadline_ns=observed - DISPATCH_DELAY_NS,
                              publication_delay_ns=PUBLICATION_DELAY_NS, sender_exit_wait=READ_SET,
                              joined_handoff=PROFILE)
            if kernel_wait:
                checkpoint['notification_wait'] = KERNEL_NOTIFICATION_WAIT
            wait_until(observed + PUBLICATION_DELAY_NS)
            if bit:
                assert wait_for_sender_exit_read_set(sender_fd)
        if send_after:
            receiver.send(b'private-payload-control')

    thread = threading.Thread(target=receive)
    thread.start()
    thread.join()
    sender.close()
    receiver.close()
    (session/'notification-reader.json').write_text(json.dumps(reader))
    (session/'checkpoint.json').write_text(json.dumps(checkpoint))


class Tests(unittest.TestCase):
    def test_marked_archive_requires_full_trace_even_without_strict_flag(self):
        from replay_session import replay

        original = Path(__file__).parent / 'dispatcher-genuine-absolute-wait-fixture'
        with tempfile.TemporaryDirectory() as tmp:
            session = Path(tmp)
            for name in ('policy.json', 'public-frames.bin'):
                (session / name).symlink_to((original / name).resolve())
            summary = json.loads((original / 'summary.json').read_bytes())
            verifier = session / 'test-verifier'
            verifier.write_bytes(b'')
            for marked, required in ((True, False), (False, True)):
                with self.subTest(marked=marked, required=required):
                    event = dict(summary['readiness'])
                    if marked:
                        event.update(joined_handoff=PROFILE, sender_exit_wait=READ_SET)
                    (session / 'summary.json').write_text(json.dumps(dict(summary, readiness=event)))
                    with patch('replay_session.VERIFIER', hashlib.sha256(b'').hexdigest()), patch(
                            'replay_session.subprocess.run') as run, self.assertRaisesRegex(ValueError, 'direct-handoff trace'):
                        replay(verifier, session, require_direct_joined_handoff=required)
                    run.assert_not_called()

    def test_full_thread(self):
        for bit, send_after, kernel_wait in ((1, False, False), (1, False, True),
                                             (0, False, True), (1, True, True)):
            with self.subTest(bit=bit, send_after=send_after, kernel_wait=kernel_wait), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                outputs = ','.join(OUTPUT_CALLS)
                calls = 'clone,clone3,recvmsg,pselect6,poll,ppoll,clock_nanosleep,close,exit,exit_group,' + outputs
                subprocess.run(['strace', '-ff', '-qq', '-o', str(root/'checkpoint.timer'),
                                '-e', 'trace=' + calls, '-e', 'raw=' + outputs,
                                sys.executable, __file__, str(root), str(bit), str(int(send_after)), str(int(kernel_wait))], check=True, timeout=15)
                reader = json.loads((root/'session/notification-reader.json').read_bytes())
                checkpoint = json.loads((root/'session/checkpoint.json').read_bytes())
                record = extract(root)
                self.assertNotIn('private-payload-control', json.dumps(record))
                if send_after:
                    self.assertGreater(record['calls'].index('sendto'), record['calls'].index('pselect6'))
                    with self.assertRaisesRegex(ValueError, 'send or write'):
                        check(record, reader, checkpoint)
                else:
                    result = check(record, reader, checkpoint, addressed_publication=bool(bit))
                    if kernel_wait:
                        strict = check(record, reader, checkpoint, require_kernel_notification_wait=True)
                        self.assertEqual(strict['notification_wait'], dict(profile=KERNEL_NOTIFICATION_WAIT,
                                         fd=reader['fd'], recvmsg_returns=1, preliminary_readiness_calls=0))
                        no_marker = {k: v for k, v in checkpoint.items() if k != 'notification_wait'}
                        with self.assertRaisesRegex(ValueError, 'notification wait profile'):
                            check(record, reader, no_marker, require_kernel_notification_wait=True)
                        with self.assertRaises(ValueError):
                            check(record, dict(reader, fd=reader['fd'] + 1), checkpoint)
                        for wait in ('poll', 'ppoll', 'pselect6', 'select'):
                            extra_wait = dict(record, calls=[wait, *record['calls']],
                                              wait_close_index=record['wait_close_index'] + 1)
                            with self.assertRaisesRegex(ValueError, 'before blocking'):
                                check(extra_wait, reader, checkpoint)
                    else:
                        self.assertNotIn('notification_wait', result)
                        claimed = dict(checkpoint, notification_wait=KERNEL_NOTIFICATION_WAIT)
                        with self.assertRaisesRegex(ValueError, 'before blocking'):
                            check(record, reader, claimed)
                    self.assertEqual(result['output_attempts'], 0)
                    self.assertEqual(result['terminal'], 'exit(0)')
                    check_available_sources(record, root/'session', reader)
                    other = json.loads(json.dumps(record))
                    other['sender_wait']['rows'][0] = other['sender_wait']['rows'][0].replace('uid=', 'uid=1')
                    with self.assertRaisesRegex(ValueError, 'original receiver'):
                        check_available_sources(other, root/'session', reader)
                    standalone = root / 'session/sender-exit-trace.json'
                    standalone.write_text(json.dumps(other['sender_wait']))
                    with self.assertRaisesRegex(ValueError, 'different raw wait'):
                        check_available_sources(record, root/'session', reader)
                    standalone.unlink()
                    for invalid in (dict(checkpoint, deadline_ns=checkpoint['deadline_ns'] + 1),
                                    dict(checkpoint, bit=None, observed_ns=None)):
                        with self.assertRaisesRegex(ValueError, 'missing or early'):
                            check(record, reader, invalid)
                    for state in ({k: v for k, v in checkpoint.items() if k != 'sender_exit_wait'},
                                  dict(checkpoint, sender_exit_wait='poll')):
                        with self.assertRaises(ValueError):
                            check(record, reader, state)

                    for name in OUTPUT_CALLS:
                        for at in (0, len(record['calls']) - 1):
                            bad = record['calls'][:at] + [name] + record['calls'][at:]
                            with self.assertRaises(ValueError):
                                check(dict(record, calls=bad), reader, checkpoint)
                    for bad in (dict(record, calls=record['calls'][:-1]), dict(record, terminal=''),
                                dict(record, calls=['recvmsg', 'exit']), dict(record, clone=''),
                                dict(record, calls=record['calls'] + ['close'])):
                        with self.assertRaises(ValueError):
                            check(bad, reader, checkpoint)
                # A prefix at the authenticated fd close lacks thread-exit evidence.
                path = root / f"checkpoint.timer.{reader['tid']}"
                raw = path.read_text().splitlines()
                recv = next(i for i, row in enumerate(raw) if row.startswith('recvmsg('))
                for status in ('-1 EAGAIN (Resource temporarily unavailable)', '-1 EINTR (Interrupted system call)',
                               '? ERESTARTSYS (To be restarted if SA_RESTART is set)'):
                    failed = f"recvmsg({reader['fd']}, 0x1, MSG_CMSG_CLOEXEC) = {status}"
                    for end in (recv, recv + 1):
                        path.write_text('\n'.join(raw[:recv] + [failed] + raw[end:]) + '\n')
                        with self.assertRaisesRegex(ValueError, 'one decoded credentialed receipt'):
                            extract(root)
                path.write_text('\n'.join(raw[:-1]) + '\n')
                with self.assertRaisesRegex(ValueError, 'missing terminal'):
                    extract(root)


if __name__ == '__main__':
    if len(sys.argv) == 5:
        live(Path(sys.argv[1]), int(sys.argv[2]), bool(int(sys.argv[3])), bool(int(sys.argv[4])))
    else:
        unittest.main()
