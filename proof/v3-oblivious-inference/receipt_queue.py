"""Audit a single notification receive on the enrolled Unix datagram queue."""
import argparse
from contextlib import ExitStack
import ctypes as ct
import json
import os
from pathlib import Path
import re
import select
import socket
import uuid

from dispatch_enqueue import enrollment, queue_offset
from ticket_vfs import TRACE, command


def task(cleanup, pid, tid, local_tid, key):
    leader = os.pidfd_open(pid)
    cleanup.callback(os.close,leader)
    thread = os.pidfd_open(tid,os.O_EXCL)
    cleanup.callback(os.close,thread)
    status = Path(f"/proc/{pid}/task/{tid}/status").read_text()
    ns = re.search(r"^NSpid:\s*([\d\t ]+)$",status,re.M)
    if os.fstat(leader).st_ino != key or not ns or int(ns[1].split()[-1]) != local_tid:
        raise ValueError("different enrolled task")
    return leader,thread


def read_trace(instance):
    trace = (instance/"trace").read_text()
    count = re.search(r"entries-in-buffer/entries-written:\s*(\d+)/(\d+)",trace)
    if not count or count[1] != count[2]:
        raise ValueError("incomplete receiver queue trace")
    return [line for line in trace.splitlines() if line and not line.startswith("#")]


def observe(pid,tid,rpid,rtid,endpoint,reader,local_tid):
    if os.uname().machine!="x86_64":
        raise ValueError("pidfd_getfd syscall number requires x86-64")
    name = "zdr_receipt_" + uuid.uuid4().hex
    instance = TRACE/"instances"/name
    with ExitStack() as clean:
        _,sender = task(clean,pid,tid,local_tid,endpoint["process_inode"])
        leader,receiver = task(clean,rpid,rtid,reader["tid"],reader["process_inode"])
        if os.fstat(receiver).st_ino != reader["thread_inode"]:
            raise ValueError("different enrolled receiver thread")
        libc = ct.CDLL(None,use_errno=True)
        fd = libc.syscall(438,leader,reader["fd"],0)
        if fd < 0:
            raise OSError(ct.get_errno(),"pidfd_getfd on enrolled receiver")
        sock = clean.enter_context(socket.socket(fileno=fd))
        st = os.fstat(fd)
        if ([st.st_dev,st.st_ino]!=endpoint["receiver"]
                or sock.getsockopt(socket.SOL_SOCKET,socket.SO_TYPE)!=socket.SOCK_DGRAM):
            raise ValueError("different retained notification socket")
        instance.mkdir()
        clean.callback(instance.rmdir)
        (instance/"trace_clock").write_text("global")

        def enable(group,label,condition,spec=None):
            if spec:
                label = name+"_"+label
                command(TRACE/"kprobe_events",f"p:{label} {spec}")
                clean.callback(command,TRACE/"kprobe_events",f"-:{label}")
            event = instance/"events"/group/label
            (event/"filter").write_text(condition)
            (event/"enable").write_text("1")
            clean.callback((event/"enable").write_text,"0")

        enable("kprobes","locate",f"common_pid == {os.getpid()}","unix_dgram_poll obj=sock->sk:x64")
        poll = select.poll()
        poll.register(fd,select.POLLIN)
        poll.poll(0)
        lines = read_trace(instance)
        location = re.search(rf"{name}_locate: .* obj=(0x[0-9a-f]+)$",lines[0]) if len(lines)==1 else None
        if not location:
            raise ValueError("could not locate retained receiver queue")
        address = int(location[1],16)+queue_offset()
        enable("kprobes","insert",f"queue == {address:#x}",
               "skb_queue_tail queue=$arg1:x64 packet=$arg2:x64 length=newsk->len")
        enable("kprobes","copy",f"common_pid == {rtid}",
               "skb_copy_datagram_iter packet=$arg1:x64 offset=offset len=len")
        enable("kprobes","socket",f"common_pid == {rtid}",
               "unix_dgram_recvmsg ino=sock->file->f_inode->i_ino dev=sock->file->f_inode->i_sb->s_dev")
        enable("sched","sched_process_exit",f"common_pid == {tid} || common_pid == {rtid}")
        for event in ("sys_enter_sendto","sys_exit_sendto"):
            enable("syscalls",event,f"common_pid == {tid}")
        for event in ("sys_enter_recvmsg","sys_exit_recvmsg"):
            enable("syscalls",event,f"common_pid == {rtid}")
        for fd_thread in (sender,receiver):
            poll = select.poll()
            poll.register(fd_thread,select.POLLIN)
            if poll.poll(0):
                raise ValueError("task already exited")
        (instance/"trace_marker").write_text("armed")
        poll = select.poll()
        poll.register(receiver,select.POLLIN)
        if not poll.poll(300000):
            raise ValueError("receiver did not exit")
        (instance/"tracing_on").write_text("0")
        lines = read_trace(instance)
        rows = packet_copy(lines,name,tid,rtid,reader["fd"],endpoint["receiver"])
        return dict(receiver=endpoint["receiver"],sender_thread=os.fstat(sender).st_ino,
                    reader_thread=os.fstat(receiver).st_ino,reader_process=reader["process_inode"],
                    reader_fd=reader["fd"],**rows)


def packet_copy(lines,name,tid,rtid,fd,receiver):
    def one(label):
        indices = [i for i,l in enumerate(lines) if label in l]
        if len(indices)!=1:
            raise ValueError("missing or repeated notification receive event")
        return indices[0]
    arm = one("tracing_mark_write: armed")
    entry = one("sys_recvmsg(")
    sock = one(f"{name}_socket:")
    copy = one(f"{name}_copy:")
    end = one("sys_recvmsg -> ")
    if not arm<entry<sock<copy<end:
        raise ValueError("different receiver event order")
    raw = re.search(r"sys_recvmsg\(fd: (\w+), msg: \w+, flags: (\w+)\)$",lines[entry])
    resolved = re.search(r" ino=(\d+) dev=(\d+)$",lines[sock])
    packet = re.search(r" packet=(0x[0-9a-f]+) offset=0 len=1$",lines[copy])
    if (not raw or int(raw[1],0)!=fd or int(raw[2],0)!=socket.MSG_CMSG_CLOEXEC
            or not packet or not resolved or not re.search(r"sys_recvmsg -> 0x1$",lines[end])):
        raise ValueError("different recvmsg descriptor, flags, copy or return")
    dev = int(resolved[2])
    if receiver != [os.makedev(dev>>20,dev & 0xfffff),int(resolved[1])]:
        raise ValueError("read resolved to a different receiver")
    inserts = []
    for i,line in enumerate(lines[arm+1:copy],arm+1):
        if f"{name}_insert:" in line:
            fields = re.search(r"-(\d+)\s+\[.* packet=(0x[0-9a-f]+) length=(\d+)$",line)
            if not fields:
                raise ValueError("unknown receiver queue insertion")
            inserts.append((i,int(fields[1]),fields[2],int(fields[3])))
    matches = [row for row in inserts if row[2]==packet[1]]
    if not matches or matches[-1][1]!=tid or matches[-1][3]!=1:
        raise ValueError("missing or reused dispatcher buffer on receiver queue")
    at = matches[-1][0]
    send = one("sys_sendto(")
    call = re.search(r"sys_sendto\(fd: (\w+), buff: \w+, len: (\w+), flags: (\w+), addr: (\w+), addr_len: (\w+)\)$",lines[send])
    if (not call or not arm<send<at or any("sys_sendto ->" in l for l in lines[send:at])
            or [int(x,0) for x in call.groups()[1:]] != [1,0x4040,0,0]):
        raise ValueError("matching insertion was outside the dispatcher send")
    for task,cut in ((tid,at),(rtid,end)):
        if any("sched_process_exit:" in l and re.search(rf"-{task}\s+\[",l) for l in lines[:cut]):
            raise ValueError("task exited before its observed operation")
    return dict(queue_insertions=len(inserts),matching_insertions=len(matches),send_fd=int(call[1],0),copied=1,returned=1)


def check(row,reader,endpoint,enqueue):
    if (set(reader)!={"pid","tid","fd","process_inode","thread_inode"}
            or any(type(v) is not int for v in reader.values())
            or min(reader["pid"],reader["tid"],reader["thread_inode"],reader["process_inode"])<=0
            or reader["pid"]==reader["tid"] or reader["fd"]<0
            or set(row)!={"receiver","sender_thread","reader_thread","reader_process","reader_fd",
                          "queue_insertions","matching_insertions","send_fd","copied","returned"}
            or any(type(v) is not int for k,v in row.items() if k!="receiver")
            or row["receiver"]!=endpoint["receiver"] or row["receiver"]!=enqueue["receiver"]
            or any(type(v) is not int for v in row["receiver"])
            or row["sender_thread"]!=enqueue["thread_inode"]
            or row["reader_process"]!=reader["process_inode"] or row["reader_fd"]!=reader["fd"]
            or row["reader_thread"]!=reader["thread_inode"]
            or len({row["reader_process"],row["reader_thread"],row["sender_thread"],endpoint["process_inode"]})!=4
            or not 1<=row["matching_insertions"]<=row["queue_insertions"] or row["send_fd"]!=enqueue["sendto"][0]
            or row["copied"]!=1 or row["returned"]!=1):
        raise ValueError("selected receiver copy or enrolled task differs")
    return dict(receiver=row["receiver"],queue_insertions=row["queue_insertions"],matching_insertions=row["matching_insertions"])


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for arg in ("host_pid","host_tid","reader_pid","reader_tid"):
        cli.add_argument(arg,type=int)
    cli.add_argument("session",type=Path)
    args=cli.parse_args()
    reader=json.loads((args.session/"notification-reader.json").read_bytes())
    local_tid=json.loads((args.session/"dispatcher-entry.json").read_bytes())["client_pid"]
    print(json.dumps(observe(args.host_pid,args.host_tid,args.reader_pid,args.reader_tid,
                             enrollment(args.session),reader,local_tid),indent=2))
