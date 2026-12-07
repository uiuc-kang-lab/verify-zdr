"""Exercise the dispatcher reader with a live child held before process exit."""
from pathlib import Path
import os
import select
import socket
from io import BytesIO
from types import SimpleNamespace
from unittest.mock import patch
import subprocess
import sys
import tempfile
import threading
import time

from addressed_reference import DispatchReceiptReference
from checkpoint_observer import (CheckpointObserver, DispatcherObserver, PUBLICATION_DELAY_NS,
                                 ReceiptPublication, RequestWake, wait_for_sender_exit)


def check(exit_code, early=False, reap_before_poll=False, *, cover=True, gated=False,
          bit=1, foreign=False, timeout=False, direct=False):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "notification"
        origin = time.monotonic_ns() if early else time.monotonic_ns() - 2_000_000_000
        if cover:
            reader = DispatchReceiptReference(path, 1, None, start_ns=origin, direct_joined_handoff=direct)
            reader.authorized = bit
            reader.ready_record = b"V3A1" + bytes(12)
            if not direct:
                reader.rx.setblocking(False)
        else:
            reader = DispatcherObserver(path, 1, start_ns=origin)
        if gated:
            reader.public_received = ReceiptPublication(PUBLICATION_DELAY_NS)

        entered = threading.Event()
        polled = []

        def observe_wait(fd):
            polled.append(os.fstat(fd).st_ino)
            entered.set()
            return False if timeout else wait_for_sender_exit(fd)

        program = """
import socket, sys
sys.stdin.buffer.read(1)
with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as sender:
    sender.sendto(bytes([int(sys.argv[3])]), sys.argv[1])
sys.stdin.buffer.read(1)
sys.exit(int(sys.argv[2]))
"""
        try:
            args = [sys.executable, "-c", program, str(path), str(exit_code), str(bit)]
            with subprocess.Popen(args, stdin=subprocess.PIPE) as child:
                CheckpointObserver.enroll_client(reader, os.getpid() if foreign else child.pid)
                if cover:
                    reader.child = child
                if reap_before_poll:
                    child.communicate(b"xx", timeout=3)
                with patch("checkpoint_observer.wait_for_sender_exit", side_effect=observe_wait):
                    reader.thread.start()
                    try:
                        if not reap_before_poll:
                            child.stdin.write(b"x")
                            child.stdin.flush()
                        if early or foreign:
                            reader.thread.join(3)
                            assert reader.invalid_packet and reader.message is None
                        else:
                            assert reader.public_received.wait(3)
                            assert reader.message[0] == bytes([bit])
                        if (cover or gated) and bit and not (early or foreign):
                            assert entered.wait(3)
                            if not (reap_before_poll or timeout):
                                assert reader.thread.is_alive()
                        else:
                            reader.thread.join(3)
                            assert not reader.thread.is_alive()
                        if cover and not reap_before_poll:
                            if direct:
                                assert reader.joined_slot is None
                            else:
                                assert not select.select([reader.rx], [], [], 0)[0]
                    finally:
                        child.stdin.close()
                        reader.thread.join(3)
                assert not reader.thread.is_alive()
                should_poll = (cover or gated) and bit and not (early or foreign)
                assert polled == ([reader.enrolled_inode] if should_poll else [])
                if cover:
                    assert reader.announced.is_set()
                    if should_poll and exit_code == 0 and not timeout:
                        if direct:
                            assert reader.take_record() == reader.ready_record
                            assert reader.events["client_success_seen_ns"] <= reader.events["slot_published_ns"] <= reader.events["slot_taken_ns"]
                        else:
                            assert reader.rx.recv(17) == reader.ready_record
                            assert reader.events["client_success_seen_ns"] <= reader.events["private_send_return_ns"]
                    else:
                        assert "client_success_seen_ns" not in reader.events
                    if direct:
                        assert reader.take_record() is None
                    else:
                        assert not select.select([reader.rx], [], [], 0)[0]
        finally:
            reader.__exit__(None, None, None)


def check_child_binding():
    # Use the real ticket exchange. Keep the child blocked on its stdin
    # socket until enrollment and the exchange thread have both started.
    program = """
import os, socket, sys
assert os.read(0, 1) == b"s"
os.write(0, bytes([1]))
bit = os.read(0, 1)
with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as sender:
    sender.sendto(bit, sys.argv[1])
"""
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "notification"
        reader = DispatchReceiptReference(path, 1, None, start_ns=0)
        reader.public_received = ReceiptPublication(PUBLICATION_DELAY_NS)
        reader.record = b"V3A1" + bytes(12)
        reader.mark_prepared(reader.deadline - 1)

        def reject(candidate):
            try:
                reader.supply(candidate, path.parent, watch_pending=False)
            except ValueError:
                return
            raise AssertionError("mismatched or duplicate dispatcher child accepted")

        try:
            with subprocess.Popen([sys.executable, "-c", program, str(path)], stdin=reader.client_end) as child:
                try:
                    reader.enroll_client(child.pid)
                    reject(SimpleNamespace(pid=os.getpid()))
                    exchange = reader.supply(child, path.parent, watch_pending=False)
                    reject(child)
                    reader.thread.start()
                    reader.port.sendall(b"s")
                    exchange.join(3)
                    reader.thread.join(3)
                    assert not exchange.is_alive() and not reader.thread.is_alive()
                    assert reader.authorized == 1 and reader.child is child and child.wait(3) == 0
                    reader.rx.settimeout(1)
                    assert reader.rx.recv(17) == reader.record
                finally:
                    if child.poll() is None:
                        child.kill()
        finally:
            reader.__exit__(None, None, None)


def check_forwarding_gate(fail,signal=None):
    from session import BASE
    sys.path.insert(0,str(BASE.parent/"padded-client-successor"))
    import dev_session
    names=("challenge","offer","first","second","request","response","receipt")
    events=[]
    class Endpoint(BytesIO):
        def settimeout(self,seconds):
            pass

        recv=BytesIO.read

        def sendall(self,data):
            phase=names[data[-1]]
            if fail and phase=="request":
                raise BrokenPipeError()
            events.append(phase)

    frames=[bytes((0,0,0,1,i)) for i in range(len(names))]
    ends=[Endpoint(b"".join(frames[i::2])) for i in range(2)]
    profile=SimpleNamespace(NAMES=names,WIDTHS=[(1,1)]*7,check_identity=lambda *_:None,check_frames=lambda *_:None)
    def forwarded():
        events.append("start")
        if signal is not None:
            signal()

    with patch.object(dev_session,"padded",profile):
        try:
            dev_session.forward(*ends,time.monotonic()+3,b"",BytesIO(),{"observed_payload_bytes":{}},
                                request_forwarded=forwarded)
        except BrokenPipeError:
            assert fail
    expected=list(names[:4]) if fail else [*names[:5],"start",*names[5:]]
    assert events==expected


def check_stalled_startup(fail):
    entered=threading.Event()
    unblock=threading.Event()

    def stall(binary):
        entered.set()
        if not unblock.wait(3):
            raise TimeoutError("relay waited for private startup")
        return "invalid"

    with tempfile.TemporaryDirectory() as directory:
        reader=DispatchReceiptReference(Path(directory)/"notification",1,None,start_ns=time.monotonic_ns())
        with patch.object(reader,"receive"),patch("addressed_reference.digest",side_effect=stall):
            with reader:
                try:
                    check_forwarding_gate(fail,reader.request_forwarded)
                    if not fail:
                        assert entered.wait(3)
                    assert not reader.events.get("decoder_started_ns")
                finally:
                    unblock.set()
            assert not reader.request_wake.thread.is_alive()
            if fail:
                assert not entered.is_set() and reader.request_wake.error is None
            else:
                assert isinstance(reader.request_wake.error,ValueError)


def check_public_wake():
    with RequestWake() as wake:
        wake.request_forwarded()
        events=wake.result()
        try:
            wake.request_forwarded()
        except ValueError:
            pass
        else:
            raise AssertionError("duplicate request signal accepted")
        assert events==wake.result()
        assert events["request_forwarded_ns"]<=events["startup_wake_ns"]
    read,write=os.pipe2(os.O_NONBLOCK)
    try:
        for abort in (True,False):
            with RequestWake(grant_fd=write) as reserved:
                check_forwarding_gate(abort,reserved.request_forwarded)
                if abort:
                    assert not select.select([read],[],[],0)[0]
                else:
                    assert os.read(read,2)==b"\x01"
                    e=reserved.result()
                    assert e["request_forwarded_ns"]<=e["standby_signal_ns"]<=e["standby_return_ns"]<=e["startup_wake_ns"]
                    try:
                        reserved.request_forwarded()
                    except ValueError:
                        pass
                    else:
                        raise AssertionError("duplicate reservation grant accepted")
                    assert not select.select([read],[],[],0)[0]
    finally:
        os.close(read)
        os.close(write)
    # A failed grant also prevents the context manager's shutdown signal
    # from starting the decoder. The write and its caller see the failure.
    ran=threading.Event()
    with RequestWake(ran.set,grant_fd=-1) as failed:
        for action in (failed.request_forwarded,failed.result):
            try:
                action()
            except OSError:
                pass
            else:
                raise AssertionError("failed grant treated as a successful wake")
    assert not ran.is_set() and "startup_wake_ns" not in failed.events
    with RequestWake() as abandoned:
        check_forwarding_gate(True,abandoned.request_forwarded)
    assert abandoned.events=={} and not abandoned.thread.is_alive()


def check_standby_record_before_exit():
    from standby_worker import forward_record
    # The source retains its writer after a complete record. The receiver
    # must still see it; neither EOF nor process teardown is a prerequisite.
    source,writer=os.pipe()
    dest,sender=os.pipe()
    body=b"V3A1"+bytes(12)
    with os.fdopen(source,"rb") as stream,os.fdopen(writer,"wb",buffering=0) as worker:
        try:
            worker.write(body)
            thread=threading.Thread(target=forward_record,args=(stream,sender,{}),daemon=True)
            thread.start()
            assert select.select([dest],[],[],2)[0] and os.read(dest,17)==body
            thread.join(2)
            assert not thread.is_alive()
        finally:
            os.close(dest)
            os.close(sender)


def check_reserved_grant(abort):
    with tempfile.TemporaryDirectory() as directory:
        root=Path(directory)
        for name in ("grant","record"):
            os.mkfifo(root/name)
        grant=os.open(root/"grant",os.O_RDWR|os.O_NONBLOCK)
        result=os.open(root/"record",os.O_RDWR|os.O_NONBLOCK)
        reader=DispatchReceiptReference(root/"notification",1,None,start_ns=time.monotonic_ns())
        reader.standby=root
        unblock=threading.Event()

        def hold_decoder(binary):
            if not unblock.wait(3):
                raise TimeoutError("relay waited on recipient decoder")
            return "invalid"

        try:
            with patch.object(reader,"receive"),patch("addressed_reference.digest",side_effect=hold_decoder):
                with reader:
                    try:
                        check_forwarding_gate(abort,reader.request_forwarded)
                        if abort:
                            assert not select.select([grant],[],[],0)[0]
                        else:
                            assert os.read(grant,2)==b"\x01"
                            record=b"V3A1"+bytes(12)
                            os.write(result,record)
                            reader.producer.join(2)
                            assert reader.record==record and "decoder_started_ns" not in reader.events
                    finally:
                        unblock.set()
                assert not reader.producer.is_alive()
        finally:
            os.close(grant)
            os.close(result)


def check_eof_retirement():
    from session import genuine_retirement_port,send_eof_retirement
    import json
    with tempfile.TemporaryDirectory() as directory:
        root=Path(directory)
        (root/"session").mkdir()
        with genuine_retirement_port(root,root):
            with os.fdopen(os.open(root/"eof-retire",os.O_WRONLY|os.O_NONBLOCK),"wb",buffering=0) as port:
                report={}
                send_eof_retirement(port,report)
                event=report["eof_retirement"]
                assert event["begin_ns"]<=event["end_ns"] and event["bytes"]==1
        receipt=json.loads((root/"session/eof-retirement-consumed.json").read_bytes())
        assert receipt["command"]==2 and receipt["seen_ns"]>=event["end_ns"]
    with tempfile.TemporaryDirectory() as directory:
        root=Path(directory)
        (root/"session").mkdir()
        try:
            with genuine_retirement_port(root,root):
                raise InterruptedError("public session aborted before EOF")
        except InterruptedError:
            assert not (root/"session/eof-retirement-consumed.json").exists()
    read,write=os.pipe2(os.O_NONBLOCK)
    try:
        with os.fdopen(write,"wb",buffering=0) as port:
            while port.write(b"x"*4096):
                pass
            while port.write(b"x"):
                pass
            failed={}
            try:
                send_eof_retirement(port,failed)
            except ValueError:
                assert not failed
            else:
                raise AssertionError("a full retirement pipe recorded success")
    finally:
        os.close(read)


def check_retirement_trace_controls():
    import json
    from eof_retirement_trace import check as check_trace
    with tempfile.TemporaryDirectory() as directory:
        root=Path(directory)
        entry=root/"eof-retirement-entry.json"
        trace=root/"eof-retirement.trace"
        writer=dict(fd=3,flags=os.O_WRONLY|os.O_NONBLOCK,tid=5,start=0,seen_ns=10)
        write="write(0x3, BUF, 0x1) = 0x1\n"
        close="close(3) = 0\n"
        entry.write_text(json.dumps(writer))
        trace.write_text(write+close)
        assert check_trace(root,11)==dict(accepted_bytes=1)
        for sample,rows in ((dict(writer,flags=os.O_WRONLY),write+close),
                            (dict(writer,seen_ns=11),write+close),
                            (writer,write+write+close),(writer,write.replace("= 0x1","= 0")+close)):
            entry.write_text(json.dumps(sample))
            trace.write_text(rows)
            try:
                check_trace(root,11)
            except ValueError:
                pass
            else:
                raise AssertionError("invalid retirement FIFO trace accepted")


if __name__=="__main__":
    check_eof_retirement()
    check_retirement_trace_controls()
    check_reserved_grant(False)
    check_reserved_grant(True)
    check_standby_record_before_exit()
    check_public_wake()
    check_stalled_startup(False)
    check_stalled_startup(True)
    check(0)
    check(1)
    check(0,early=True)
    check(0,reap_before_poll=True)
    check(1,reap_before_poll=True)
    check_child_binding()
    for cover in (False, True):
        check(0, cover=cover, gated=True)
        check(1, cover=cover, gated=True)
        check(0, cover=cover, gated=True, bit=0)
        check(0, cover=cover, gated=True, foreign=True)
        check(0, cover=cover, gated=True, timeout=True)
    check(0, cover=False)
    print("pending and failed child withheld the record; successful child released it once")
