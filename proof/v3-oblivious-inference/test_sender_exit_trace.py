"""Replay the Linux sender wait with held, reaped and zero-bit senders."""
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

from checkpoint_observer import PUBLICATION_DELAY_NS, wait_for_sender_exit
from notification_receiver import PASS_PIDFD, received_packet
from public_ticks import wait_until
from sender_exit_readset import PROFILE, wait_for_sender_exit_read_set
from sender_exit_trace import check, extract, poll_result, read_set_result


def captured(run, bit, reaped, read_set, both):
    session = run / 'session'
    session.mkdir()
    receiver, sender = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
    receiver.setsockopt(socket.SOL_SOCKET, socket.SO_PASSCRED, 1)
    receiver.setsockopt(socket.SOL_SOCKET, PASS_PIDFD, 1)
    read, write = os.pipe()
    signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGCHLD})
    pid = os.fork()
    if pid == 0:
        os.close(write)
        sender.send(bytes([bit]))
        os.read(read, 1)
        os._exit(0)
    os.close(read)
    enrolled_fd = os.pidfd_open(pid)
    enrolled_inode = os.fstat(enrolled_fd).st_ino
    os.close(enrolled_fd)
    if reaped:
        os.close(write)
        os.waitpid(pid, 0)
    tid = threading.get_native_id()
    own_pidfd = os.pidfd_open(os.getpid())
    reader = dict(tid=tid, thread_inode=os.fstat(own_pidfd).st_ino, fd=receiver.fileno())
    os.close(own_pidfd)
    with received_packet(receiver) as (data, observed, sender_pid, fd):
        assert sender_pid == pid and data[0] == bit
        checkpoint = dict(bit=bit, observed_ns=observed, publication_delay_ns=PUBLICATION_DELAY_NS,
                          sender_pid=pid, sender_inode=os.fstat(fd).st_ino, enrolled_inode=enrolled_inode)
        if read_set:
            checkpoint['sender_exit_wait'] = PROFILE
        if both:
            checkpoint["sender_exit_receipts"] = "both"
        wait_until(observed + PUBLICATION_DELAY_NS)
        if not reaped:
            os.close(write)
        if bit or both:
            wait = wait_for_sender_exit_read_set if read_set else wait_for_sender_exit
            assert wait(fd)
    if not reaped:
        os.waitpid(pid, 0)
    sender.close()
    receiver.close()
    (session / 'notification-reader.json').write_text(json.dumps(reader))
    (session / 'checkpoint.json').write_text(json.dumps(checkpoint))


class Tests(unittest.TestCase):
    def test_linux(self):
        cases = [(bit, reaped, read_set) for read_set in (False, True)
                 for bit, reaped in ((1, True), (1, False), (0, True))]
        cases = [(*case, False) for case in cases] + [(0,True,True,True),(0,False,True,True),(1,True,True,True)]
        for bit, reaped, read_set, both in cases:
            with self.subTest(bit=bit, reaped=reaped, read_set=read_set), tempfile.TemporaryDirectory() as directory:
                run = Path(directory)
                subprocess.run(['strace', '-ff', '-qq', '-o', str(run / 'checkpoint.timer'),
                                '-e', 'trace=recvmsg,poll,ppoll,pselect6,clock_nanosleep,close',
                                sys.executable, __file__, str(run), str(bit), str(int(reaped)), str(int(read_set)), str(int(both))],
                               check=True, timeout=15)
                reader = json.loads((run / 'session/notification-reader.json').read_bytes())
                state = json.loads((run / 'session/checkpoint.json').read_bytes())
                record = extract(run)
                replay = check(record, reader, state, addressed_send=bool(bit), require_read_set=read_set)
                if read_set and (bit or both):
                    self.assertTrue(replay['read_set']['readable'])
                    self.assertEqual(replay['read_set']['requested_ns'], [250_000_000_000])
                elif bit:
                    self.assertIn('POLLIN', replay['poll']['revents'])
                    if reaped:
                        self.assertIn('POLLHUP', replay['poll']['revents'])
                else:
                    self.assertNotIn('poll', replay)
                    self.assertNotIn('read_set', replay)
                if not read_set:
                    with self.assertRaises(ValueError):
                        check(record, reader, state, require_read_set=True)
                if both and not bit:
                    with self.assertRaises(ValueError):
                        check(record, reader, state, addressed_send=True)
                    with self.assertRaises(ValueError):
                        check(record, reader, {k:v for k,v in state.items() if k != "sender_exit_receipts"})
                rows = record['rows']
                broken = [
                    rows[1:], rows[:-1], rows + [rows[-1]], [rows[0], rows[-1], *rows[1:]],
                    [rows[0].replace('SCM_PIDFD', 'SCM_RIGHTS'), *rows[1:]],
                    [rows[0].replace('MSG_CMSG_CLOEXEC}', 'MSG_CTRUNC}'), *rows[1:]],
                    [rows[0], rows[1].replace('TIMER_ABSTIME', '0'), *rows[2:]],
                ]
                if bit or both:
                    broken.extend([[*rows[:-2], rows[-1]], [*rows[:-1], rows[-2], rows[-1]],
                                   [*rows[:-2], rows[-2].replace('events=POLLIN', 'events=POLLOUT').replace(', NULL, NULL,', ', [], NULL,'), rows[-1]]])
                for bad in broken:
                    with self.assertRaises(ValueError):
                        check(dict(record, rows=bad), reader, state)
                with self.assertRaises(ValueError):
                    check(dict(record, tid=record['tid'] + 1), reader, state)
                with self.assertRaises(ValueError):
                    check(record, dict(reader, fd=reader['fd'] + 1), state)
                if not bit:
                    with self.assertRaises(ValueError):
                        check(record, reader, state, addressed_send=True)
                for key in ('bit', 'sender_inode', 'sender_pid', 'observed_ns'):
                    with self.assertRaises(ValueError):
                        check(record, reader, dict(state, **{key: state[key] + 1}))

    def test_paired_replay_routes_strict_evidence_to_both_arms(self):
        from compare_cover_transport import compare
        from development_profiles import FIXTURE_CASES

        root = Path(__file__).parent
        arms = [root / f'dispatcher-{role}-absolute-wait-fixture' for role in ('genuine', 'cover')]
        # Isolate paired routing from the signed-offer verifier and the single-arm
        # decoder tested above. The archived pair supplies its other observations.
        evidence = {arm: {'pidfd': 10 + i, 'poll': {'revents': mask}} for i, (arm, mask)
                    in enumerate(zip(arms, (['POLLIN'], ['POLLIN', 'POLLHUP'])))}
        present = set(arms)

        kernel_arms = set()

        def replay_arm(verifier, arm, **flags):
            result = json.loads((arm / 'replay.json').read_bytes())
            if flags.get('require_kernel_notification_wait'):
                from notification_receiver import KERNEL_NOTIFICATION_WAIT
                self.assertTrue(flags.get('require_direct_joined_handoff'))
                result['checkpoint']['notification_wait'] = KERNEL_NOTIFICATION_WAIT
                kernel_arms.add(arm)
            if flags.get('require_sender_exit_read_set'):
                result['checkpoint']['sender_exit_wait'] = PROFILE
            if flags.get('require_direct_joined_handoff'):
                from direct_joined_trace import PROFILE as DIRECT
                result['checkpoint'].update(joined_handoff=DIRECT, sender_exit_wait=PROFILE)
                if arm not in present:
                    raise ValueError("missing direct handoff evidence for " + arm.name)
                result['direct_joined_handoff'] = evidence[arm]
            if flags.get('require_sender_exit_trace') or flags.get('require_sender_exit_read_set'):
                if arm not in present:
                    raise ValueError("missing sender exit evidence for " + arm.name)
                result['sender_exit_trace'] = evidence[arm]
            return result

        with patch('compare_cover_transport.replay', side_effect=replay_arm), patch.object(
                sys, 'path', [str(root.parents[1] / 'tee/release'), *sys.path]):
            prompt = FIXTURE_CASES['cyrillic'][0].encode()
            for flag, key in (('require_sender_exit_trace', 'sender_exit_trace'),
                              ('require_sender_exit_read_set', 'sender_exit_trace'),
                              ('require_direct_joined_handoff', 'direct_joined_handoff'),
                              ('require_kernel_notification_wait', 'direct_joined_handoff')):
                result = compare(None, *arms, private_prompt=prompt, **{flag: True})
                self.assertEqual(result[key], dict(zip(('genuine', 'cover'), evidence.values())))
                for missing in arms:
                    present.remove(missing)
                    with self.assertRaisesRegex(ValueError, missing.name):
                        compare(None, *arms, private_prompt=prompt, **{flag: True})
                    present.add(missing)
            self.assertEqual(kernel_arms, set(arms))
            self.assertNotIn('sender_exit_trace', compare(None, *arms, private_prompt=prompt))

    def test_checkpoint_profile(self):
        from replay_session import checkpoint_result

        path = Path(__file__).parent / 'dispatcher-genuine-absolute-wait-fixture/summary.json'
        report = json.loads(path.read_bytes())
        event = dict(report['readiness'], sender_exit_wait=PROFILE)
        self.assertEqual(checkpoint_result(dict(report, readiness=event))['sender_exit_wait'], PROFILE)
        both = dict(event, sender_exit_receipts="both")
        self.assertEqual(checkpoint_result(dict(report, readiness=both))["sender_exit_receipts"], "both")
        for bad in (dict(both, sender_exit_receipts="positive"), {k:v for k,v in both.items() if k != "sender_exit_wait"},
                    dict(event, sender_exit_wait=None), dict(event, sender_exit_wait='poll'),
                    {k: v for k, v in event.items() if k != 'publication_delay_ns'}):
            with self.assertRaises(ValueError):
                checkpoint_result(dict(report, readiness=bad))

    def test_kernel_wait_checkpoint_requires_direct_profile(self):
        from direct_joined_trace import PROFILE as direct
        from notification_receiver import KERNEL_NOTIFICATION_WAIT
        from replay_session import checkpoint_result

        for role in ('genuine', 'cover'):
            path = Path(__file__).parent / f'dispatcher-{role}-absolute-wait-fixture/summary.json'
            report = json.loads(path.read_bytes())
            event = dict(report['readiness'], joined_handoff=direct, sender_exit_wait=PROFILE,
                         notification_wait=KERNEL_NOTIFICATION_WAIT)
            self.assertEqual(checkpoint_result(dict(report, readiness=event))['notification_wait'], KERNEL_NOTIFICATION_WAIT)
            for invalid in (dict(event, notification_wait='poll'),
                            {k: v for k, v in event.items() if k != 'joined_handoff'},
                            {k: v for k, v in event.items() if k != 'sender_exit_wait'}):
                with self.assertRaises(ValueError):
                    checkpoint_result(dict(report, readiness=invalid))

    def test_read_set_interruptions_and_timeout(self):
        first = 'pselect6(8, [7], NULL, NULL, {tv_sec=250, tv_nsec=0}, {sigmask=NULL, sigsetsize=8})'
        retry = first.replace('tv_sec=250', 'tv_sec=240')
        interrupted = first + ' = ? ERESTARTNOHAND (To be restarted if no handler)'
        completed = retry + ' = 1 (in [7], left {tv_sec=239, tv_nsec=2})'
        result, used = read_set_result([interrupted, completed], 0, 7)
        self.assertEqual(used, 2)
        self.assertEqual(result, dict(syscall='pselect6', requested_ns=[250*10**9, 240*10**9],
                                      readable=True, remaining_ns=239*10**9 + 2, interruptions=['ERESTARTNOHAND']))
        for status in ('0 (Timeout)', '-1 EINTR (Interrupted system call)'):
            result, used = read_set_result([first + ' = ' + status, 'close(7) = 0'], 0, 7)
            self.assertFalse(result['readable'])
            self.assertEqual(result.get('interrupted_before_close', False), status.startswith('-1'))
            self.assertEqual(used, 1)
        for bad in (completed.replace('in [7]', 'in [8]'), completed.replace('tv_sec=240', 'tv_sec=251'),
                    completed.replace('tv_sec=239', 'tv_sec=241'), completed.replace('pselect6(8', 'pselect6(9'),
                    completed.replace('[7], NULL', '[7 8], NULL'), completed.replace('sigmask=NULL', 'sigmask=[]')):
            with self.assertRaises(ValueError):
                read_set_result([interrupted, bad], 0, 7)

    def test_poll_spellings(self):
        request = 'poll([{fd=7, events=POLLIN}], 1, 250000)'
        self.assertEqual(poll_result(request + ' = 0 (Timeout)', 7)['revents'], [])
        ready = request + ' = 1 ([{fd=7, revents=POLLIN|POLLHUP}])'
        self.assertEqual(poll_result(ready, 7)['revents'], ['POLLIN', 'POLLHUP'])
        for bad in (ready.replace('250000', '249999'), ready.replace('fd=7', 'fd=8', 1),
                    ready.replace('fd=7, revents', 'fd=8, revents'), ready.replace('1 ([', '0 ([')):
            with self.assertRaises(ValueError):
                poll_result(bad, 7)


if __name__ == '__main__':
    if len(sys.argv) == 6:
        captured(Path(sys.argv[1]), int(sys.argv[2]), bool(int(sys.argv[3])), bool(int(sys.argv[4])), bool(int(sys.argv[5])))
    else:
        unittest.main()
