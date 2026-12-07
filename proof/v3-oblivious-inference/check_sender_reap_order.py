"""Check reporting an exit and consuming the same exit on a held Linux pidfd."""
import json
import os
import select


def check(exit_code):
    pid = os.fork()
    if pid == 0:
        os._exit(exit_code)
    reaped = False
    try:
        fd = os.pidfd_open(pid)
        try:
            poller = select.poll()
            poller.register(fd, select.POLLIN)
            assert poller.poll(5000) == [(fd, select.POLLIN)]
            # This successful wait supplies even the genuine exit code while
            # retaining the zombie. No competing parent thread waits here.
            status = os.waitid(os.P_PIDFD, fd, os.WEXITED | os.WNOWAIT)
            assert (status.si_pid, status.si_code, status.si_status) == (pid, os.CLD_EXITED, exit_code)
            before = poller.poll(0)
            waited, raw = os.waitpid(pid, 0)
            reaped = True
            assert waited == pid and os.waitstatus_to_exitcode(raw) == exit_code
            after = poller.poll(0)
            assert before == [(fd, select.POLLIN)]
            assert after == [(fd, select.POLLIN | select.POLLHUP)]
            return dict(exit_code=exit_code, after_wnowait=before[0][1], after_waitpid=after[0][1])
        finally:
            os.close(fd)
    finally:
        if not reaped:
            os.waitpid(pid, 0)


if __name__ == "__main__":
    print(json.dumps(dict(kernel=os.uname().release, trials=[check(0), check(7)])))
