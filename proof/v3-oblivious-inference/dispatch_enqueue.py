"""Observe the dispatcher's one-byte enqueue to the enrolled receiver queue."""
import argparse
from contextlib import ExitStack
import ctypes as ct
import json
import os
from pathlib import Path
import re
import select
import uuid

from ticket_vfs import TRACE, command


def queue_offset():
    # struct btf_type is three u32 fields followed by the btf_member array.
    bpf = ct.CDLL("libbpf.so.1")
    bpf.btf__load_vmlinux_btf.restype = ct.c_void_p
    btf = bpf.btf__load_vmlinux_btf()
    if not btf or ct.c_void_p(btf).value >= 2**64-4095:
        raise ValueError("missing running-kernel BTF")
    try:
        bpf.btf__find_by_name_kind.argtypes = [ct.c_void_p,ct.c_char_p,ct.c_uint32]
        index = bpf.btf__find_by_name_kind(btf,b"sock",4)
        if index <= 0:
            raise ValueError("missing struct sock")
        bpf.btf__type_by_id.argtypes = [ct.c_void_p,ct.c_uint32]
        bpf.btf__type_by_id.restype = ct.POINTER(ct.c_uint32)
        record = bpf.btf__type_by_id(btf,index)
        bpf.btf__name_by_offset.argtypes = [ct.c_void_p,ct.c_uint32]
        bpf.btf__name_by_offset.restype = ct.c_char_p
        for i in range(record[1] & 0xffff):
            pos = 3+3*i
            if bpf.btf__name_by_offset(btf,record[pos]) == b"sk_receive_queue":
                bits = record[pos+2]
                if bits % 8 or bits >= record[2]*8:
                    raise ValueError("invalid queue offset")
                return bits//8
        raise ValueError("missing sk_receive_queue")
    finally:
        bpf.btf__free.argtypes = [ct.c_void_p]
        bpf.btf__free(btf)


def observe(pid, tid, key, local_tid):
    name = "zdr_enqueue_" + uuid.uuid4().hex
    instance = TRACE/"instances"/name
    offset = queue_offset()
    with ExitStack() as cleanup:
        process = os.pidfd_open(pid)
        cleanup.callback(os.close,process)
        if os.fstat(process).st_ino != key:
            raise ValueError("different enrolled process")
        thread = os.pidfd_open(tid,os.O_EXCL)  # PIDFD_THREAD on Linux.
        cleanup.callback(os.close,thread)
        status = Path(f"/proc/{pid}/task/{tid}/status").read_text()
        ns = re.search(r"^NSpid:\s*([\d\t ]+)$",status,re.M)
        if not ns or int(ns[1].split()[-1]) != local_tid:
            raise ValueError("different enrolled dispatcher")
        instance.mkdir()
        cleanup.callback(instance.rmdir)
        (instance/"trace_clock").write_text("global")
        specs = [("queue","skb_queue_tail queue=$arg1:x64 length=newsk->len"),
                 ("wake","sock_def_readable sock=$arg1:x64 ino=sk->sk_socket->file->f_inode->i_ino dev=sk->sk_socket->file->f_inode->i_sb->s_dev")]
        events = [("syscalls","sys_enter_sendto"),("syscalls","sys_exit_sendto"),("sched","sched_process_exit")]
        for label, spec in specs:
            event = name+"_"+label
            command(TRACE/"kprobe_events",f"p:{event} {spec}")
            cleanup.callback(command,TRACE/"kprobe_events",f"-:{event}")
            events.append(("kprobes",event))
        for group,event in events:
            directory = instance/"events"/group/event
            (directory/"filter").write_text(f"common_pid == {tid}")
            (directory/"enable").write_text("1")
            cleanup.callback((directory/"enable").write_text,"0")
        thread_poll = select.poll()
        thread_poll.register(thread,select.POLLIN)
        if thread_poll.poll(0) or not thread_poll.poll(300000):
            raise ValueError("dispatcher exited before arming or failed to exit")
        (instance/"tracing_on").write_text("0")
        trace = (instance/"trace").read_text()
        counts = re.search(r"entries-in-buffer/entries-written:\s*(\d+)/(\d+)",trace)
        if not counts or counts[1] != counts[2]:
            raise ValueError("incomplete dispatcher trace")
        lines = [line for line in trace.splitlines() if line and not line.startswith("#")]
        if (len(lines)!=5 or "sched_process_exit:" not in lines[-1]
                or any(not re.search(rf"-{tid}\s+\[",l) for l in lines)):
            raise ValueError("unexpected dispatcher event count or task")
        entry = re.search(r"sys_sendto\(fd: (\w+), buff: \w+, len: (\w+), flags: (\w+), addr: (\w+), addr_len: (\w+)\)$",lines[0])
        queue = re.search(rf"{name}_queue: .* queue=(0x[0-9a-f]+) length=(\d+)$",lines[1])
        wake = re.search(rf"{name}_wake: .* sock=(0x[0-9a-f]+) ino=(\d+) dev=(\d+)$",lines[2])
        end = re.search(r"sys_sendto -> (\w+)$",lines[3])
        if not all((entry,queue,wake,end)):
            raise ValueError("incomplete send, enqueue and receiver wake sequence")
        if int(queue[1],16) != int(wake[1],16)+offset:
            raise ValueError("enqueue differs from receiver queue")
        dev = int(wake[3])
        return dict(process_inode=key,dispatcher_tid=local_tid,thread_inode=os.fstat(thread).st_ino,
                    sendto=[int(x,0) for x in entry.groups()],returned=int(end[1],0),
                    queued_bytes=int(queue[2]),queue_member_offset=offset,
                    receiver=[os.makedev(dev>>20,dev & 0xfffff),int(wake[2])])


def enrollment(session):
    path = session/"notification-endpoint.json"
    if path.exists():
        return json.loads(path.read_bytes())
    # Older addressed cover captures recorded all three endpoints together.
    ticket = json.loads((session/"ticket-endpoint.json").read_bytes())
    return dict(pid=ticket["pid"],process_inode=ticket["process_inode"],receiver=ticket["endpoints"][2])


def check(row, endpoint, dispatch, checkpoint, census):
    expected = {"process_inode","dispatcher_tid","thread_inode","sendto","returned","queued_bytes",
                "queue_member_offset","receiver"}
    if (set(endpoint) != {"pid","process_inode","receiver"}
            or type(endpoint["pid"]) is not int or endpoint["pid"] != checkpoint["sender_pid"]
            or type(endpoint["process_inode"]) is not int
            or not isinstance(endpoint["receiver"],list) or len(endpoint["receiver"]) != 2
            or any(type(n) is not int for n in endpoint["receiver"])
            or endpoint["receiver"][0]<0 or endpoint["receiver"][1]<=0
            or set(row) != expected
            or any(type(row[field]) is not int for field in expected-{"sendto","receiver"})
            or row["process_inode"] != endpoint["process_inode"]
            or row["process_inode"] != checkpoint["enrolled_inode"]
            or row["process_inode"] != checkpoint["sender_inode"]
            or row["thread_inode"] <= 0 or row["thread_inode"] == row["process_inode"]
            or row["dispatcher_tid"] != dispatch["dispatcher_tid"]
            or row["dispatcher_tid"] != census["sole_candidate_tid"]
            or row["sendto"] != [dispatch["public_fd"],1,0x4040,0,0]
            or row["receiver"] != endpoint["receiver"]
            or any(type(x) is not int for x in row["receiver"]+row["sendto"])
            or not 0 < row["queue_member_offset"] < 2**32
            or row["returned"] != 1 or row["queued_bytes"] != 1):
        raise ValueError("dispatcher did not enqueue one byte to the enrolled notification socket")
    return dict(dispatcher_tid=row["dispatcher_tid"],receiver=row["receiver"],queued_bytes=1)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("host_pid",type=int)
    cli.add_argument("host_tid",type=int)
    cli.add_argument("session",type=Path)
    args = cli.parse_args()
    endpoint = enrollment(args.session)
    dispatcher = json.loads((args.session/"dispatcher-entry.json").read_bytes())
    print(json.dumps(observe(args.host_pid,args.host_tid,endpoint["process_inode"],
                             dispatcher["client_pid"]),indent=2))
