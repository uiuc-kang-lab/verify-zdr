"""Enroll the connected prepared caller's thread and future descendants before activation."""
from contextlib import ExitStack
import ctypes
import errno
import fcntl
from hashlib import sha256
import os
from pathlib import Path
import re
import select
import socket
import struct
import time

from host_task_lifecycle import LIBC,read_counter,require,start_ticks

PROFILE="linux-prepared-peer-inherited-user-instructions-v1"
# Linux x86-64 SOL_SOCKET peer pidfd, supported on the qualification host.
SO_PEERPIDFD=77
# attr v0, disabled, inherit, pinned, exclude kernel/hv/guest, inherit_stat.
FLAGS=1|(1<<1)|(1<<2)|(1<<5)|(1<<6)|(1<<11)|(1<<20)
ATTR=struct.pack("=IIQQQQQ",0,64,1,0,0,3,FLAGS)+bytes(16)


def _pidfd_pid(fd):
    fields=dict(line.split(":",1) for line in Path(f"/proc/self/fdinfo/{fd}").read_text().splitlines())
    return int(fields["Pid"])


def _identity(control,client,wrapper,args):
    require(os.uname().machine=="x86_64" and control.family==socket.AF_UNIX and
            control.getsockopt(socket.SOL_SOCKET,socket.SO_TYPE)==socket.SOCK_SEQPACKET,"wrong peer socket")
    pid,uid,gid=struct.unpack("=iII",control.getsockopt(socket.SOL_SOCKET,socket.SO_PEERCRED,12))
    expected_uid,expected_gid=(65534,65534) if os.geteuid()==0 else (os.geteuid(),os.getegid())
    require((uid,gid)==(expected_uid,expected_gid) and pid>1,"wrong ready caller credentials")
    proc=Path("/proc")/str(pid)
    command=(proc/"cmdline").read_bytes().split(b"\0")
    require(command==[os.fsencode(arg) for arg in ("python3","-I","-B","/prepare.py","/caller",*args)]+[b""],
            "peer is not the prepared caller wrapper")
    status=dict(line.split(":",1) for line in (proc/"status").read_text().splitlines())
    nspid=[int(v) for v in status["NSpid"].split()]
    namespace=(proc/"ns/pid").stat().st_ino
    hostns=Path("/proc/self/ns/pid").stat().st_ino
    require(nspid[0]==pid and nspid[-1]==1 and namespace!=hostns and
            [t.name for t in (proc/"task").iterdir()]==[str(pid)] and
            not (proc/"task"/str(pid)/"children").read_bytes().strip(),"peer not a childless container init")
    groups=(proc/"cgroup").read_text().splitlines()
    require(len(groups)==1 and groups[0].startswith("0::/"),"expected unified caller cgroup")
    path=groups[0][3:]
    container=re.fullmatch(r"/system\.slice/docker-([0-9a-f]{64})\.scope",path)
    require(container is not None,"unrecognized Docker cgroup")
    cgroup=Path("/sys/fs/cgroup")/path.lstrip("/")
    require([int(v) for v in (cgroup/"cgroup.procs").read_text().split()]==[pid],"other processes in ready caller cgroup")
    root=proc/"root"
    for source,dest in ((client,"caller"),(wrapper,"prepare.py")):
        require(source.samefile(root/dest),"peer executable or wrapper is not enrolled bind mount")
    caller_hash=sha256(client.read_bytes()).hexdigest()
    wrapper_hash=sha256(wrapper.read_bytes()).hexdigest()
    return dict(endpoint=args[0] if args else None,caller_sha256=caller_hash,wrapper_sha256=wrapper_hash,pid=pid,uid=uid,gid=gid,start_ticks=start_ticks(pid),host_pid_namespace=hostns,
                peer_pid_namespace=namespace,cgroup_inode=cgroup.stat().st_ino,container_id=container.group(1),
                boot_id=Path("/proc/sys/kernel/random/boot_id").read_text().strip(),
                argv_sha256=sha256((proc/"cmdline").read_bytes()).hexdigest())


class CallerCounter:
    def __init__(self,control,client,wrapper,args):
        self.control=control
        self.client=client
        self.wrapper=wrapper
        self.args=args

    def __enter__(self):
        with ExitStack() as setup:
            self.peer=self.control.getsockopt(socket.SOL_SOCKET,SO_PEERPIDFD)
            setup.callback(os.close,self.peer)
            peer=_identity(self.control,self.client,self.wrapper,self.args)
            require(_pidfd_pid(self.peer)==peer["pid"],"peer lifetime changed before enrollment")
            fd=LIBC.syscall(298,ATTR,peer["pid"],-1,-1,8)
            if fd<0:
                raise OSError(ctypes.get_errno(),"detached caller perf_event_open")
            self.counter=fd
            setup.callback(os.close,fd)
            require(_pidfd_pid(self.peer)==peer["pid"] and start_ticks(peer["pid"])==peer["start_ticks"],
                    "peer lifetime changed during enrollment")
            self.record=dict(profile=PROFILE,peer=peer,samples={})
            fcntl.ioctl(fd,0x2400,0)
            self.stack=setup.pop_all()
        return self

    def __exit__(self,*exc):
        self.stack.close()

    def sample(self,label):
        require(label not in self.record["samples"],"duplicate detached caller counter landmark")
        self.record["samples"][label]=read_counter(self.counter)

    def finish(self):
        poll=select.poll()
        poll.register(self.peer,select.POLLIN)
        ready=poll.poll(30000)
        require(len(ready)==1 and ready[0][0]==self.peer and ready[0][1]&select.POLLIN,
                "prepared wrapper still alive at terminal read")
        peer=self.record["peer"]
        cgroup=Path("/sys/fs/cgroup/system.slice")/f"docker-{peer['container_id']}.scope"
        until=time.monotonic()+3
        while True:
            try:
                require(cgroup.stat().st_ino==peer["cgroup_inode"],"caller cgroup changed")
                status=dict(line.split() for line in (cgroup/"cgroup.events").read_text().splitlines())
                if status["populated"]=="0":
                    break
            except FileNotFoundError:
                break
            except OSError as err:
                # During removal, cgroupfs can return ENODEV before the name is unlinked.
                if err.errno!=errno.ENODEV:
                    raise
            require(time.monotonic()<until,"caller cgroup did not become empty")
            time.sleep(.01)
        self.record["empty_at_peer_exit"]=True
        self.record["terminal"]=read_counter(self.counter,terminal=True)
        _readings(list(self.record["samples"].values())+[self.record["terminal"]])
        return self.record

def _readings(rows):
    prev=[0,0,0]
    for row in rows:
        require(isinstance(row,list) and len(row)==3 and
                all(type(x) is int and 0<=x<2**64 for x in row) and
                row[1]==row[2] and (row[1]>0 or row[0]==0) and
                all(x<=y for x,y in zip(prev,row)),"invalid or multiplexed caller PMU history")
        prev=row
    require(prev[1]>0 and prev[0]>0,"empty terminal caller count")


def evidence(host,lifecycle,action):
    from host_task_lifecycle import replay
    from private_completion_hardware import pins
    from private_completion_counts import marker_fields
    from late_input_control import PROFILE as LATE_INPUT
    record=host["detached_caller_counter"]
    require(record["profile"]==PROFILE and host.get("input_boundary") in ("service-proxy-birth-v1",LATE_INPUT) and
            host.get("caller_launch_profile")=="prepared-detached-v1","wrong caller PMU profile")
    peer=record["peer"]
    require(peer["boot_id"]==lifecycle["boot_id"] and peer["host_pid_namespace"]==lifecycle["pid_namespace"]
            and peer["peer_pid_namespace"]!=peer["host_pid_namespace"] and
            peer["caller_sha256"]==host["caller_sha256"] and
            peer["wrapper_sha256"]==host["caller_prepare_wrapper_sha256"] and
            record["challenge"]==host["public_challenge"]==action["completion"]["challenge"],
            "caller PMU does not match the launch or signed challenge")
    challenge=bytes.fromhex(record["challenge"])
    require(len(challenge)==32 and sha256(challenge).hexdigest()==lifecycle["challenge_sha256"],
            "caller counter and launcher trace use different challenges")
    endpoint=peer["endpoint"]
    addr=re.fullmatch(r"127\.0\.0\.1:([1-9][0-9]{0,4})",endpoint)
    require(addr and int(addr.group(1))<=65535 and record["empty_at_peer_exit"] is True,
            "wrong caller endpoint or live descendants")
    args=["python3","-I","-B","/prepare.py","/caller",endpoint,pins()["origin"],
          *[host["recipient"]["Measurements"][f"PCR{i}"] for i in range(3)],
          "--challenge",record["challenge"],"--export-public-evidence"]
    require(peer["argv_sha256"]==sha256(b"\0".join(os.fsencode(s) for s in args)+b"\0").hexdigest(),
            "connected caller arguments differ from signed launch")
    require(all(type(peer[k]) is int and peer[k]>0 for k in
                ("pid","uid","gid","start_ticks","cgroup_inode","peer_pid_namespace")) and
            re.fullmatch("[0-9a-f]{64}",peer["container_id"]) and
            re.fullmatch("[0-9a-f]{64}",peer["argv_sha256"]),"invalid detached peer identity")
    require(all((t["tid"],t["ticks"])!=(peer["pid"],peer["start_ticks"]) for t in replay(lifecycle).values()),
            "detached caller was already counted in the launcher tree")
    samples=record["samples"]
    marks=marker_fields(host) if "receipt_sweeps" in host else ()
    late=host["input_boundary"]==LATE_INPUT
    opening=("before_input_marker","after_input_marker") if late else ()
    names=("before_provision","before_submit",*opening,*marks)
    require(set(samples)==set(names),"wrong caller landmarks")
    _readings([samples[k] for k in names]+[record["terminal"]])
    before,after=[samples[k][0] for k in names[:2]]
    end=record["terminal"][0]
    result=dict(enrollment_to_exit=end,at_proxy_birth=[before,after],
                proxy_to_wrapper_exit=[end-after,end-before])
    if late:
        require("response_first_byte_tid" in marks,"missing late receipt landmarks")
        lo,hi=(samples[k][0] for k in opening)
        result.update(at_input_opening=[lo,hi],opening_to_wrapper_exit=[end-hi,end-lo],
                      opening_to_signed_receipt_bytes=[samples["before_last_request_byte_tid"][0]-hi,
                                                      samples["response_first_byte_tid"][0]-lo])
    if marks:
        # The request sample precedes the release, the response sample follows its arrival.
        def window(a,b):
            return [samples[a][0]-after,samples[b][0]-before]
        result["proxy_to_signed_receipt"]=window("before_request_tid","response_received_tid")
        if "response_first_byte_tid" in marks:
            result["proxy_to_signed_receipt_byte_bounds"]=window("before_last_request_byte_tid","response_first_byte_tid")
    return result
