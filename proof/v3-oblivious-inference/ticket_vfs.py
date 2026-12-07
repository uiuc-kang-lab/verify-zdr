"""Observe one cover coordinator's write after Linux has resolved its file."""
import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import re
import select
import stat
import subprocess
import uuid

TRACE = Path("/sys/kernel/tracing")


def command(path, value):
    fd = os.open(path, os.O_WRONLY | os.O_APPEND)
    try:
        if os.write(fd, (value+"\n").encode()) != len(value)+1:
            raise OSError("short tracefs command")
    finally:
        os.close(fd)


def observe(pid, enrollment):
    name = "zdr_ticket_" + uuid.uuid4().hex
    instance = TRACE/"instances"/name
    with ExitStack() as cleanup:
        process = os.pidfd_open(pid)
        cleanup.callback(os.close,process)
        key = os.fstat(process).st_ino
        if key != enrollment["process_inode"]:
            raise ValueError("host pidfd differs from enrolled process")
        path = os.open(f"/proc/{pid}/fd/0",os.O_PATH)
        cleanup.callback(os.close,path)
        st = os.fstat(path)
        if not stat.S_ISSOCK(st.st_mode) or [st.st_dev,st.st_ino] != enrollment["child_stdin"]:
            raise ValueError("host path differs from enrolled ticket endpoint")
        # Check the peer while pinned. The capture holds that peer continuously
        # from enrollment through the final stream read. ss uses UNIX_DIAG_PEER.
        if not os.path.samefile(f"/proc/{pid}/ns/net", "/proc/self/ns/net"):
            raise ValueError("run the observer in the client network namespace")
        peer = enrollment["endpoints"][1][1]
        connections = subprocess.check_output(["ss", "-xHn"], text=True, timeout=10)
        pairs = []
        for line in connections.splitlines():
            fields = line.split()
            if len(fields) >= 8 and fields[:2] == ["u_str", "ESTAB"]:
                pairs.append((fields[5], fields[7]))
        for left,right in ((st.st_ino,peer),(peer,st.st_ino)):
            if pairs.count((str(left),str(right))) != 1:
                raise ValueError("pinned stream differs from the retained ticket peer")
        # Keep the inode pinned until all reads of the trace are finished.
        instance.mkdir()
        cleanup.callback(instance.rmdir)
        (instance/"trace_clock").write_text("global")
        command(TRACE/"kprobe_events",f"p:{name} vfs_write ino=file->f_inode->i_ino dev=file->f_inode->i_sb->s_dev count=count")
        cleanup.callback(command,TRACE/"kprobe_events",f"-:{name}")
        for group, event in (("kprobes",name),("syscalls","sys_enter_write"),("syscalls","sys_exit_write")):
            directory = instance/"events"/group/event
            (directory/"filter").write_text(f"common_pid == {pid}")
            (directory/"enable").write_text("1")
            cleanup.callback((directory/"enable").write_text,"0")
        poll = select.poll()
        poll.register(process,select.POLLIN)
        if poll.poll(0) or not poll.poll(300000):
            raise ValueError("child exited before arming or failed to exit")
        (instance/"tracing_on").write_text("0")
        trace = (instance/"trace").read_text()
        counts = re.search(r"entries-in-buffer/entries-written:\s*(\d+)/(\d+)",trace)
        if not counts or counts[1] != counts[2]:
            raise ValueError("incomplete trace buffer")
        lines = trace.splitlines()
        rows = []
        for line in lines:
            if not line.strip() or line.startswith("#"):
                continue
            if not re.search(rf"-{pid}\s+\[",line):
                raise ValueError("unexpected trace task")
            if f" {name}: " in line:
                fields = re.search(r" ino=(\d+) dev=(\d+) count=(\d+)$",line)
                if not fields:
                    raise ValueError("unrecognized VFS file fields")
                ino, dev, count = map(int,fields.groups())
                rows.append(["vfs_write",os.makedev(dev >> 20,dev & 0xfffff),ino,count])
            elif "sys_write(" in line:
                fields = re.search(r"sys_write\(fd: (0x[0-9a-f]+|[0-9]+), buf: (?:0x)?[0-9a-f]+, count: (0x[0-9a-f]+|[0-9]+)\)",line)
                if not fields:
                    raise ValueError("unrecognized write entry")
                rows.append(["enter",*[int(x,0) for x in fields.groups()]])
            elif "sys_write -> " in line:
                rows.append(["exit",int(line.split("sys_write -> ")[1],16)])
            else:
                raise ValueError("unclassified write event: "+line.split(": ",1)[-1][:30])
        return dict(process_inode=key,pinned_stdin=[st.st_dev,st.st_ino],peer_inode=peer,events=rows)


def check(row, endpoint, writes):
    device, inode = endpoint["child_stdin"]
    port = writes["ticket_fd"]
    expected = [["enter",port,1],["vfs_write",device,inode,1],["exit",1]]
    if (set(row) != {"process_inode","pinned_stdin","peer_inode","events"}
            or type(row["process_inode"]) is not int
            or row["process_inode"] != endpoint["process_inode"]
            or row["pinned_stdin"] != [device,inode]
            or any(type(n) is not int for n in row["pinned_stdin"])
            or type(row["peer_inode"]) is not int or row["peer_inode"] != endpoint["endpoints"][1][1]
            or row["events"] != expected
            or any(type(n) is not int for event in row["events"] for n in event[1:])):
        raise ValueError("coordinator write did not resolve to the pinned ticket socket")
    return dict(ticket_fd=port,device=device,inode=inode,accepted_bytes=1)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("host_pid",type=int)
    cli.add_argument("enrollment",type=Path)
    args = cli.parse_args()
    print(json.dumps(observe(args.host_pid,json.loads(args.enrollment.read_bytes())),indent=2))
