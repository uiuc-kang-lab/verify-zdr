"""Linux controls for prearmed notification receipt and replay attribution."""
import argparse
import errno
import json
from pathlib import Path
import os
import socket
import stat
import sys
import tempfile
import time

from notification_receiver import CREDENTIALS, Receiver, receive, validate, stamp_interval, TIMESTAMPNS_NEW, TIMEVAL


def rejects(check, *args):
    try:
        check(*args)
    except ValueError:
        return
    raise AssertionError("invalid observation accepted")


def main():
    for bit in (0,1):
        tx, rx = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
        # Capture passes a descriptor whose parent socket has a Python timeout.
        rx.settimeout(240)
        with tx, rx:
            with Receiver(rx) as observer:
                assert os.get_blocking(rx.fileno())
                timeout = rx.getsockopt(socket.SOL_SOCKET, socket.SO_RCVTIMEO, TIMEVAL.size)
                assert TIMEVAL.unpack(timeout) == (250, 0)
                deadline = time.monotonic_ns() + 80_000_000
                time.sleep(.20)
                tx.send(bytes([bit]))
                event = observer.result(os.getpid(),deadline)
                assert int(event["byte"],16) == bit
                rejects(validate,event,os.getpid()+1,deadline)
                rejects(validate,dict(event,returned_ns=deadline),os.getpid(),deadline)
            assert not os.get_blocking(rx.fileno())
            assert TIMEVAL.unpack(rx.getsockopt(socket.SOL_SOCKET, socket.SO_RCVTIMEO, TIMEVAL.size)) == (0, 0)
    tx, rx = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
    with tx, rx:
        tx.send(b"\x01")
        rejects(receive,rx)
        rx.setsockopt(socket.SOL_SOCKET,socket.SO_PASSCRED,1)
        for invalid in (b"", b"\x02", b"\x01\x00", b"abc"):
            tx.send(invalid)
            rejects(receive,rx)


def check_fixed_report():
    import fcntl
    from notification_receiver import REPORT, decode_report, encode_report

    assert REPORT.size == 57
    clock = dict(packet_realtime_ns=((1<<63)-1)*1_000_000_000+999_999_999,
                 sample_realtime_ns=(1<<63)-1, after_monotonic_ns=(1<<63)-1)
    for bit in ("00", "01"):
        event = dict(begin_ns=1, returned_ns=(1<<63)-1, byte=bit,
                     pid=(1<<31)-1, uid=1<<31, gid=(1<<32)-1)
        for timed in (False, True):
            sample = dict(event, clock=clock) if timed else event
            raw = encode_report(sample)
            assert len(raw)==57 and decode_report(raw,timed)==sample
            for name,offset in (("begin_ns",0),("returned_ns",8)):
                t = sample[name]
                for width in range(1,9):
                    m = 1<<(8*width)
                    residue = int.from_bytes(raw[offset:offset+width],"little")
                    assert residue==t%m
                    lo = max(0,t-m+1)
                    assert lo+(residue-lo)%m==t
            validate(decode_report(raw,timed),event["pid"],1)
            rejects(decode_report,raw[:-1],timed)
            rejects(decode_report,raw+b"!",timed)
            if timed:
                rejects(decode_report,raw,False)
            # An ordinary one-page pipe may still contain any suffix of the
            # startup greeting when the host leaves the reader to run.
            for drained in range(7):
                r,w = os.pipe2(os.O_NONBLOCK)
                try:
                    page = os.sysconf("SC_PAGE_SIZE")
                    assert fcntl.fcntl(w,getattr(fcntl,"F_SETPIPE_SZ",1031),page)==page
                    assert os.write(w,b"ready\n")==6
                    assert os.read(r,drained)==b"ready\n"[:drained]
                    assert os.write(w,raw)==57
                    assert os.read(r,page)==b"ready\n"[drained:]+raw
                finally:
                    os.close(w)
                    os.close(r)


def check_reader_owned_socket():
    from placed_notification_capture import receiver_descriptor, check_reader_ownership
    for bit in (0,1):
        with tempfile.TemporaryDirectory() as tmp, socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM) as tx:
            path = Path(tmp)/"notification"
            with Receiver(path,packet_clock=True) as observer:
                child = Path("/proc")/str(observer.process.pid)
                link = os.readlink(child/"fd"/str(receiver_descriptor(child)))
                for entry in Path("/proc/self/fd").iterdir():
                    try:
                        target = os.readlink(entry)
                    except FileNotFoundError:  # The directory iterator's own descriptor.
                        continue
                    assert target!=link
                deadline = time.monotonic_ns()+80_000_000
                time.sleep(.20)
                tx.sendto(bytes([bit]),str(path))
                observed = observer.result(os.getpid(),deadline)
                assert observed["byte"]==f"{bit:02x}" and "clock" in observed
            # The pathname still exists. Reaping the sole reader has closed the
            # receive endpoint, so later traffic is an observable failure.
            try:
                tx.sendto(b"\x00",str(path))
            except OSError as exc:
                assert exc.errno==errno.ECONNREFUSED
            else:
                raise AssertionError("send reached an exited sole receiver")
    with tempfile.TemporaryDirectory() as tmp, socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM) as tx, \
            socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM) as borrowed:
        path = str(Path(tmp)/"borrowed")
        borrowed.bind(path)
        with Receiver(borrowed) as observer:
            deadline = time.monotonic_ns()+80_000_000
            time.sleep(.20)
            tx.sendto(b"\x01",path)
            observer.result(os.getpid(),deadline)
        tx.sendto(b"\x00",path)
        assert borrowed.recv(1)==b"\x00"
    members = dict(launcher=[],reader=[3],collector=[],relay=[])
    sample = dict(launcher_pid=1,reader_pid=2,receiver_fd=3,receiver_setup="reader-bind",receiver_inode_fds=members)
    check_reader_ownership(sample)
    for role in members:
        change = [] if role=="reader" else [9]
        rejects(check_reader_ownership,dict(sample,receiver_inode_fds=dict(members,**{role:change})))


def check_credentials():
    # The raw 12 bytes can be returned only partly, even on the enrolled socket.
    pid = os.getpid()
    expected = b"".join(v.to_bytes(4,sys.byteorder) for v in (pid,os.getuid(),os.getgid()))
    tx,rx = socket.socketpair(socket.AF_UNIX,socket.SOCK_DGRAM)
    with tx,rx:
        rx.setsockopt(socket.SOL_SOCKET,socket.SO_PASSCRED,1)
        tx.send(b"\x01")
        for n in range(13):
            data,records,flags,_ = rx.recvmsg(1,socket.CMSG_LEN(n),socket.MSG_PEEK)
            assert data==b"\x01" and records==[(socket.SOL_SOCKET,socket.SCM_CREDENTIALS,expected[:n])]
            assert bool(flags & socket.MSG_CTRUNC)==(n<12)
        event = receive(rx)
        assert (event["pid"],event["uid"],event["gid"])==(pid,os.getuid(),os.getgid())

    # Use independently serialized words to check the high halves of both ID domains.
    raw = b"".join(v.to_bytes(4,sys.byteorder) for v in (pid,0x80000001,0xfffffffe))
    assert CREDENTIALS.unpack(raw)==(pid,0x80000001,0xfffffffe)
    event.update(begin_ns=1,returned_ns=100000002,pid=pid,uid=0x80000001,gid=0xfffffffe)
    validate(event,pid,2)
    for key,value in (("uid",-1),("gid",1<<32),("uid",1<<32),("gid",-1)):
        rejects(validate,dict(event,**{key:value}),pid,2)
    rejects(validate,dict(event,pid=1<<31),1<<31,2)


def check_consumed_rejection():
    with tempfile.TemporaryDirectory() as tmp, socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM) as rx, \
            socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM) as tx:
        address = str(Path(tmp)/"notice")
        rx.bind(address)
        rx.setsockopt(socket.SOL_SOCKET,socket.SO_PASSCRED,1)
        tx.sendto(b"long",address)
        tx.sendto(b"\x01",address)
        rejects(receive,rx)
        assert receive(rx)["byte"]=="01"
        rx.setblocking(False)
        try:
            rx.recvmsg(2)
        except BlockingIOError:
            return
        raise AssertionError("received a previously removed datagram")


def check_peek_stamp():
    from notification_receiver import CREDENTIALS, TIMESPEC
    room = socket.CMSG_SPACE(CREDENTIALS.size)+socket.CMSG_SPACE(TIMESPEC.size)
    tx,rx = socket.socketpair(socket.AF_UNIX,socket.SOCK_DGRAM)
    with tx,rx:
        rx.setsockopt(socket.SOL_SOCKET,socket.SO_PASSCRED,1)
        rx.setsockopt(socket.SOL_SOCKET,TIMESTAMPNS_NEW,1)
        rx.setblocking(False)
        for byte in (b"\0",b"\1"):
            tx.send(byte)
            prefixes = []
            for length in range(TIMESPEC.size+1):
                data,ancillary,status,_ = rx.recvmsg(2,socket.CMSG_LEN(length),socket.MSG_PEEK)
                assert data==byte and status & socket.MSG_CTRUNC
                (record,) = ancillary
                assert record[:2]==(socket.SOL_SOCKET,TIMESTAMPNS_NEW)
                assert len(record[2])==length
                prefixes.append(record[2])
            cred = CREDENTIALS.pack(os.getpid(),os.getuid(),os.getgid())
            for n in range(CREDENTIALS.size+1):
                room_to_prefix = socket.CMSG_SPACE(TIMESPEC.size)+socket.CMSG_LEN(n)
                data,records,status,_ = rx.recvmsg(2,room_to_prefix,socket.MSG_PEEK)
                assert data==byte and bool(status & socket.MSG_CTRUNC)==(n<CREDENTIALS.size)
                assert records==[(socket.SOL_SOCKET,TIMESTAMPNS_NEW,prefixes[-1]),
                                 (socket.SOL_SOCKET,socket.SCM_CREDENTIALS,cred[:n])]
            samples = []
            for flags in (socket.MSG_PEEK,socket.MSG_PEEK,0):
                data,ancillary,status,_ = rx.recvmsg(2,room,flags)
                assert data==byte and not status & (socket.MSG_TRUNC|socket.MSG_CTRUNC)
                records = {(level,kind):value for level,kind,value in ancillary}
                assert len(records)==len(ancillary)==2
                raw = records[socket.SOL_SOCKET,TIMESTAMPNS_NEW]
                sec,ns = TIMESPEC.unpack(raw)
                assert sec>0 and 0<=ns<1_000_000_000
                assert CREDENTIALS.unpack(records[socket.SOL_SOCKET,socket.SCM_CREDENTIALS])[0]==os.getpid()
                samples.append(raw)
            assert samples[0]==samples[1]==samples[2]
            assert all(prefix==samples[0][:n] for n,prefix in enumerate(prefixes))
            assert prefixes[12]+bytes(4)==samples[0]
            try:
                rx.recvmsg(2,room,socket.MSG_PEEK)
            except BlockingIOError:
                continue
            raise AssertionError("peek found a datagram after consumption")


def check_pending_sample():
    from placed_notification_capture import check_blocking_reader
    placed = {"samples":[{"end_ns":10,"tasks":{"reader":{"pid":20}}}]}
    row = dict(machine="x86_64",syscall=47,pid=20,fd=3,receiver_fd=3,
               begin_ns=11,end_ns=12,flags=os.O_RDWR)
    check_blocking_reader(row,placed)
    for change in ({"syscall":7},{"flags":os.O_RDWR|os.O_NONBLOCK},{"receiver_fd":4},
                   {"pid":21},{"end_ns":9},{"begin_ns":8},{"machine":"aarch64"}):
        rejects(check_blocking_reader,dict(row,**change),placed)


def check_client_descriptors():
    from placed_notification_capture import check_client_stdio
    def sample(*types):
        return {"tasks":{"client":{"stdio_types":list(types)}}}
    matched = sample(stat.S_IFSOCK,stat.S_IFIFO)
    check_client_stdio({"samples":[matched,matched]})
    for old in (sample(stat.S_IFIFO,stat.S_IFIFO),sample(stat.S_IFSOCK,stat.S_IFCHR)):
        rejects(check_client_stdio,{"samples":[old,matched]})
        rejects(check_client_stdio,{"samples":[matched,old]})
    rejects(check_client_stdio,{"samples":[]})


def check_receiver_clock():
    from check_trusted_mailbox_epoch import check_capture_clock
    from placed_notification_capture import check_public_clock_sample
    report = dict(receiver_ready_seen_ns=10, input_ready_ns=20,start_ns=40,
                  deadline_ns=210_000_000_010,receiver={})
    check_capture_clock(report,True)
    rejects(check_capture_clock,dict(report,deadline_ns=report["start_ns"]+210_000_000_000),True)
    rejects(check_capture_clock,dict(report,receiver_ready_seen_ns=30),True)
    rejects(check_capture_clock,report,False)
    placement = {"samples":[{"end_ns":60,"tasks":{"reader":{"pid":1},"client":{"pid":2}}}]}
    pending = dict(pid=1,fd=3)
    sample = dict(reader_pid=1,client_pid=2,receiver_fd=3,inode=4,begin_ns=70,end_ns=75,
                  socket_type=2,client_address="/tmp/notice",bound_address="/tmp/notice",
                  client_deadline_ns=report["deadline_ns"])
    check_public_clock_sample(sample,placement,pending,report)
    tagged = dict(sample,clock_source="public-launch")
    launched = dict(report,client_pid=sample["client_pid"])
    public = dict(client_pid=sample["client_pid"],deadline_ns=report["deadline_ns"],address=sample["client_address"])
    check_public_clock_sample(tagged,placement,pending,launched,public)
    for wrong in (None, dict(public,role="cover"), dict(public,client_pid=99),
                  dict(public,address="/other"), dict(public,deadline_ns=123)):
        rejects(check_public_clock_sample,tagged,placement,pending,launched,wrong)
    rejects(check_public_clock_sample,sample,placement,pending,launched,public)
    rejects(check_public_clock_sample,tagged,placement,pending,dict(report,client_pid=99),public)
    for change in ({"client_deadline_ns":report["deadline_ns"]+1},{"bound_address":"/tmp/other"},
                   {"receiver_fd":4},{"socket_type":1},{"begin_ns":50},{"reader_pid":2}):
        rejects(check_public_clock_sample,dict(sample,**change),placement,pending,report)


def check_packet_clock():
    # The sender and reader use the same realtime clock. Delay the read to
    # separate the packet stamp from a timestamp synthesized during the read.
    tx, rx = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
    with tx, rx:
        rx.setsockopt(socket.SOL_SOCKET, socket.SO_PASSCRED, 1)
        rx.setsockopt(socket.SOL_SOCKET, TIMESTAMPNS_NEW, 1)
        before = time.time_ns()
        tx.send(b"\x01")
        after = time.time_ns()
        time.sleep(.02)
        event = receive(rx, packet_clock=True)
        clock = event["clock"]
        assert before <= clock["packet_realtime_ns"] <= after < clock["sample_realtime_ns"]
        invalid = dict(clock,after_monotonic_ns=event["returned_ns"]-1)
        # Exercise replay validation on a qualifying synthetic gate.
        replay = dict(event,begin_ns=1)
        deadline = event["returned_ns"]-100_000_000
        validate(replay,os.getpid(),deadline)
        rejects(validate,dict(replay,clock=invalid),os.getpid(),deadline)
        rejects(validate,dict(replay,clock={}),os.getpid(),deadline)
    tx, rx = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
    with tx, rx:
        rx.setsockopt(socket.SOL_SOCKET,socket.SO_PASSCRED,1)
        tx.send(b"\x00")
        rejects(receive,rx,True)
        rx.setsockopt(socket.SOL_SOCKET,TIMESTAMPNS_NEW,1)
        tx.send(b"bad")
        rejects(receive,rx,True)
    # Exhaustively compare the interval to feasible sample times, including
    # both directions of offset change and a backwards realtime clock.
    for delta in range(-3, 8):
        event = dict(returned_ns=10,clock=dict(sample_realtime_ns=20+delta,
                     packet_realtime_ns=20,after_monotonic_ns=12))
        for drift in range(5):
            possible = [t for t in range(5,11) if any(
                abs((s-t)-delta) <= drift for s in range(10,13))]
            want = (possible[0],possible[-1]) if possible else None
            assert stamp_interval(event,5,drift) == want


def check_prompt_class(encoder):
    import struct
    import subprocess
    from addressed_reference import digest
    from trusted_mailbox_epoch import ATOMIC_RELEASE_CLIENT, SHARED_ENCODERS

    if digest(encoder) != SHARED_ENCODERS[ATOMIC_RELEASE_CLIENT]:
        raise ValueError("unexpected atomic client encoder")
    records = set()
    lengths = set()
    for label in b"abcdefghijklmnopqrstuvwxyz":
        record = subprocess.check_output([encoder.resolve()],input=bytes([label]))
        tag, used, *tokens = struct.unpack(">4sI261I",record)
        if (tag != b"V3Q1" or not 0 < used <= len(tokens) or max(tokens) >= 151936
                or any(tokens[used:])):
            raise ValueError("invalid bounded Qwen request")
        lengths.add(used)
        records.add(record)
    if len(records) != 26 or len(lengths) != 1:
        raise ValueError("distinct prompts did not produce distinct equal-length token sequences")
    print(f"26 distinct bounded request records, each with {lengths.pop()} occupied token slots")


def check_report_capture(folder):
    """Join the host's descriptor and post-attach syscall samples to the placed reader."""
    def load(name):
        return json.loads((folder/name).read_bytes())

    endpoints = load("report-endpoints.json")
    write = load("report-write.json")
    clock = load("public-clock.json")
    tasks = load("placement.json")["samples"][-1]["tasks"]
    if not clock["end_ns"] <= endpoints["begin_ns"] <= endpoints["end_ns"] <= clock["client_deadline_ns"]:
        raise ValueError("report pipe sample outside enrolled pre-cutoff interval")
    roles = endpoints["roles"]
    pids = {name:task["pid"] for name,task in tasks.items()}
    pids["launcher"] = clock["launcher_pid"]
    if {name:row["pid"] for name,row in roles.items()} != pids or roles["reader"]["pid"] != clock["reader_pid"]:
        raise ValueError("report descriptor sample from different cohort")
    for role,row in roles.items():
        descriptors = row["descriptors"]
        if role == "launcher":
            if len(descriptors)!=1 or descriptors[0][0]<0 or descriptors[0][1]!=os.O_RDONLY:
                raise ValueError("different launcher report descriptor")
        elif descriptors != ([[1,os.O_WRONLY]] if role=="reader" else []):
            raise ValueError("different report pipe owners")
    if (write["pid"] != clock["reader_pid"] or write["pipe"] != endpoints["pipe"]
            or write["writes"] != [dict(fd=1,count=57,result=57)]
            or write["reader_source_sha256"] != "28509a1c745935a272afad78fdd19eac8da4bdb490f89abdd194a12a92b85fb4"):
        raise ValueError("different receiver source, endpoint or write sequence")


def packet_measurements(folder, role, drift):
    cover = role == "cover"
    report = json.loads((folder / ("owner.json" if cover else "summary.json")).read_bytes())
    worker = report if cover else json.loads((folder / "shadow.json").read_bytes())
    event = report["receiver"]
    if "clock" not in event:
        raise ValueError("packet replay requires the attributed kernel clock in both arms")
    clock = event["clock"]
    gate = report["deadline_ns"] + 100_000_000
    span = stamp_interval(event, gate, drift)
    return dict(packet_to_realtime_sample_ns=clock["sample_realtime_ns"] - clock["packet_realtime_ns"],
                clock_bracket_width_ns=clock["after_monotonic_ns"] - event["returned_ns"],
                gate_to_return_ns=event["returned_ns"] - gate,
                worker_exit_seen_to_gate_ns=gate - worker["worker_exit_seen_ns"],
                assumed_offset_change_bound_ns=drift,
                feasible_packet_after_gate_ns=None if span is None else [t-gate for t in span])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=Path, metavar="OFFER_VERIFIER")
    parser.add_argument("--label-encoder", type=Path, metavar="PINNED_ENCODER")
    parser.add_argument("--packet-replay",type=Path,metavar="OFFER_VERIFIER")
    parser.add_argument("--offset-change-ns",type=int,default=0,
                        help="assumed absolute change in realtime minus monotonic during the packet interval")
    args = parser.parse_args()
    if args.offset_change_ns < 0 or (args.offset_change_ns and not args.packet_replay):
        parser.error("a nonnegative clock offset bound applies only to --packet-replay")
    check_packet_clock()
    check_pending_sample()
    check_client_descriptors()
    check_receiver_clock()
    check_consumed_rejection()
    check_peek_stamp()
    check_credentials()
    check_reader_owned_socket()
    check_fixed_report()
    if args.label_encoder:
        check_prompt_class(args.label_encoder)
    if args.replay or args.packet_replay:
        from check_bpe_tables_native import accepted_pair
        from trusted_mailbox_epoch import ATOMIC_RELEASE_CLIENT
        root = Path(__file__).resolve().parent
        for stem, verifier, packet in (("atomic-receiver",args.replay,False),
                                       ("atomic-packet-clock",args.packet_replay,True)):
            if verifier:
                cover = root/f"{stem}-accepted-cover-fixture"
                genuine = root/f"{stem}-accepted-genuine-fixture"
                accepted_pair(cover,genuine,verifier,pin=ATOMIC_RELEASE_CLIENT,require_receiver=True)
                if packet:
                    measurements = {role:packet_measurements(folder,role,args.offset_change_ns)
                                    for role,folder in (("cover",cover),("genuine",genuine))}
                    print(json.dumps(measurements,indent=2))
    main()
    print("verified both readiness bytes and rejected invalid or unattributed receives")
