"""Exercise the public grant policy at the actual relay write and failure boundary."""
import errno
import os
import select
import socket
import time
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from threading import Event

from checkpoint_observer import grant_worker
from public_grant import GrantStopped,PublicGrant,check,collector_response_floor,policy


def exercise(action,delay,fail=False):
    r,w=os.pipe2(os.O_NONBLOCK)
    grant=PublicGrant(policy(action,delay))
    start=time.monotonic_ns()
    events={}
    def write(fd,events):
        assert grant.host==grant.simulator.events
        assert grant.host[-1]["kind"]=="grant" and grant.simulator.outcome is None
        grant_worker(fd,events)
    try:
        try:
            grant.run(-1 if fail else w,events,write)
        except GrantStopped:
            assert action=="stop"
        except OSError:
            assert fail
        else:
            assert action=="grant" and not fail
        os.close(w)
        assert os.read(r,2)==(b"\x01" if action=="grant" and not fail else b"")
        record=grant.record()
        outcome="stop" if action=="stop" else "write_error" if fail else "accepted"
        assert check(record,start)["outcome"]==grant.simulator.outcome==outcome
        assert collector_response_floor(record,start) == (record["host"][-1]["at_ns"] if outcome=="accepted" else None)
        for i in range(len(record["host"])):
            prefix=dict(record,host=record["host"][:i],simulator=record["simulator"][:i])
            assert check(prefix,start,complete=False)["outcome"] is None
            floor = collector_response_floor(prefix,start)
            if i == 0:
                assert floor == start
            elif prefix["host"][-1]["kind"] == "delay":
                assert floor == prefix["host"][-1]["at_ns"] + delay*1_000_000
            else:
                assert floor == prefix["host"][-1]["at_ns"]
            try:
                check(prefix,start)
            except ValueError:
                pass
            else:
                raise AssertionError("pending host prefix treated as completed")
        if outcome=="accepted":
            events["startup_wake_ns"]=time.monotonic_ns()
            check(record,start,events)
            forged=deepcopy(record)
            for name in ("host","simulator"):
                forged[name][-1]["at_ns"]=events["standby_signal_ns"]-1
            try:
                check(forged,start,events)
            except ValueError:
                pass
            else:
                raise AssertionError("grant outcome published before its kernel write")
        for change in ("early","duplicate","private"):
            bad=deepcopy(record)
            if change=="early":
                bad["simulator"][-1]["at_ns"]-=1
            elif change=="duplicate":
                for name in ("host","simulator"):
                    bad[name].append(bad[name][-1])
            else:
                for name in ("host","simulator"):
                    bad[name][-1]["private_state"]="ready"
            try:
                check(bad,start)
            except ValueError:
                pass
            else:
                raise AssertionError(f"accepted {change} outcome")
    finally:
        os.close(r)


def check_pending_return():
    # The kernel may deliver the grant while the issuing thread is off CPU.
    # Coordinate on the pipe byte itself and hold the write callback open.
    read_fd, write_fd = os.pipe()
    resume = Event()
    grant = PublicGrant(policy("grant", 0))
    start = time.monotonic_ns()

    def write(fd, times):
        if os.write(fd, b"\x01") != 1 or not resume.wait(timeout=5):
            raise AssertionError("grant control did not complete")

    with os.fdopen(read_fd, "rb", buffering=0) as reader, os.fdopen(write_fd, "wb", buffering=0) as writer:
        with ThreadPoolExecutor(max_workers=1) as pool:
            task = pool.submit(grant.run, writer.fileno(), {}, write)
            try:
                if not select.select([reader], [], [], 5)[0] or reader.read(1) != b"\x01":
                    raise AssertionError("peer did not receive the issued grant")
                before_snapshot = time.monotonic_ns()
                pending = grant.record()
                assert [e["kind"] for e in pending["simulator"]] == ["grant"]
                assert grant.simulator.outcome is None
                assert collector_response_floor(pending,start,before_snapshot_ns=before_snapshot) == before_snapshot
                assert check(pending, start, complete=False)["outcome"] is None
            finally:
                resume.set()
            task.result(timeout=5)
    accepted = grant.record()
    assert check(accepted, start)["outcome"] == "accepted"
    assert collector_response_floor(accepted,start,before_snapshot_ns=time.monotonic_ns()) == accepted["host"][-1]["at_ns"]
    assert check(pending, start, complete=False)["outcome"] is None


def check_full_pipe():
    r,w=os.pipe2(os.O_NONBLOCK)
    try:
        while True:
            try:
                os.write(w,b"x"*4096)
            except BlockingIOError:
                break
        plan=PublicGrant(policy("grant",0))
        start=time.monotonic_ns()
        try:
            plan.run(w,{},grant_worker)
        except BlockingIOError as exc:
            assert exc.errno==errno.EAGAIN
        else:
            raise AssertionError("enrolled full pipe accepted the grant")
        assert plan.simulator.outcome=="write_error"
        assert plan.record()["host"][-1]["value"]==errno.EAGAIN
        assert check(plan.record(),start)["outcome"]=="write_error"
    finally:
        os.close(w)
        os.close(r)


def check_mailbox():
    body=bytes(range(251))*4+bytes(48)
    local,worker=socket.socketpair(socket.AF_UNIX,socket.SOCK_DGRAM)
    with local,worker:
        plan=PublicGrant(policy("grant",0))
        for malformed in (body[:-1],body+b"x"):
            try:
                plan.admit(local,malformed)
            except ValueError:
                pass
            else:
                raise AssertionError("published a noncanonical envelope width")
        assert not plan.host
        start=time.monotonic_ns()
        plan.admit(local,body)
        assert check(plan.record(),start)["outcome"]=="accepted"
        assert worker.recv(1053)==body
        try:
            plan.admit(local,body)
        except ValueError:
            pass
        else:
            raise AssertionError("second admission in the same epoch")
        local.setblocking(False)
        try:
            while True:
                local.send(body)
        except BlockingIOError:
            pass
        rejected=PublicGrant(policy("grant",0))
        start=time.monotonic_ns()
        try:
            rejected.admit(local,body)
        except BlockingIOError:
            pass
        else:
            raise AssertionError("admitted on a full socket")
        assert check(rejected.record(),start)["outcome"]=="write_error"
    stream,peer=socket.socketpair()
    with stream,peer:
        try:
            PublicGrant(policy("grant",0)).admit(stream,body)
        except ValueError:
            pass
        else:
            raise AssertionError("admitted on a stream")


if __name__=="__main__":
    check_pending_return()
    check_mailbox()
    check_full_pipe()
    exercise("grant",0)
    exercise("grant",2)
    exercise("grant",1,True)
    exercise("stop",0)
    exercise("stop",2)
    print("grant, delay, stop and failed writes preserve the observed host prefix")
