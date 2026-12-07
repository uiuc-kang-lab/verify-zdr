"""Collect Linux task birth/exec/exit events from a fresh child. No attach or syscall tracing."""
import argparse
import ctypes
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import signal
import struct
import sys
import uuid

TRACEME, CONT = 0, 7
SETOPTIONS, GETEVENTMSG = 0x4200, 0x4201
FORK, VFORK, CLONE, EXEC, EXIT = 1, 2, 3, 4, 6
EVENTS = {FORK:"fork", VFORK:"vfork", CLONE:"clone"}
OPTIONS = sum(1 << n for n in (*EVENTS, EXEC, EXIT))
WALL = 0x40000000
VERSION = "linux-ptrace-descendants-v1"
COUNTED = "linux-ptrace-pinned-user-instructions-v1"
SWEPT = "linux-ptrace-pinned-user-instructions-birth-sweeps-v1"
COUNT_FORMATS = (COUNTED, SWEPT)
# perf_event_attr v0, enough for this non-sampling per-thread event.
PERF_ATTR = struct.pack("=IIQQQQQ",0,64,1,0,0,3,1 | (1<<2) | (1<<5) | (1<<6) | (1<<20)) + bytes(16)

LIBC = ctypes.CDLL(None,use_errno=True)
LIBC.ptrace.restype = ctypes.c_long


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ptrace(request, tid, data=0):
    if LIBC.ptrace(request, tid, ctypes.c_void_p(), ctypes.c_void_p(data)) < 0:
        raise OSError(ctypes.get_errno(), "lifecycle ptrace")


def event_message(tid):
    value = ctypes.c_ulong()
    ptrace(GETEVENTMSG, tid, ctypes.addressof(value))
    return value.value


def start_ticks(tid):
    # Drop pid/comm before examining the kernel tick counter (proc field 22).
    tail = Path(f"/proc/{tid}/stat").read_bytes().rsplit(b") ",1)[1]
    return int(tail.split()[19])


def positive(n):
    return type(n) is int and n > 0


def start_counter(tid):
    require(os.uname().machine=="x86_64","unqualified perf syscall ABI")
    # hardware instructions, task-specific, all CPUs, no group/inheritance,
    # disabled+pinned, exclude kernel/hypervisor/guest, close-on-exec.
    fd=LIBC.syscall(298,PERF_ATTR,tid,-1,-1,8)
    if fd<0:
        raise OSError(ctypes.get_errno(),"perf_event_open")
    try:
        fcntl.ioctl(fd,0x2400,0)
        return fd
    except BaseException:
        os.close(fd)
        raise


def read_counter(fd, *, terminal=False):
    data=os.read(fd,24)
    require(len(data)==24,"incomplete hardware instruction counter")
    value,enabled,running=struct.unpack("=QQQ",data)
    require(enabled==running and (running>0 or not terminal and value==0),
            "unavailable or multiplexed event")
    return [value,enabled,running]


def stop_counter(fd):
    try:
        fcntl.ioctl(fd,0x2401,0)
        return read_counter(fd,terminal=True)
    finally:
        os.close(fd)


def replay(record):
    return _replay(record, require_matching_exit=True)


def _replay(record, *, require_matching_exit):
    swept=record.get("format")==SWEPT
    keys={"format","boot_id","pid_namespace","challenge_sha256","events"}
    require(set(record)==(keys | {"birth_samples"} if swept else keys) and
            record["format"] in (VERSION,*COUNT_FORMATS) and str(uuid.UUID(record["boot_id"]))==record["boot_id"]
            and positive(record["pid_namespace"]) and re.fullmatch("[0-9a-f]{64}",record["challenge_sha256"]),
            "invalid host lifecycle domain")
    active = {}
    tasks = {}
    ending = {}
    root_exec = False
    counted=record["format"] in COUNT_FORMATS
    pending_exit=None
    history = record["events"]
    require(type(history) is list and bool(history),"empty lifecycle history")
    for row in history:
        require(type(row) is list and len(row)>=3,"invalid lifecycle record")
        kind, tid, birth, *fields = row
        require(positive(tid) and positive(birth),"invalid task identity")
        if pending_exit is not None:
            require(kind=="ending" and birth==pending_exit,"unmatched final counter sample")
            pending_exit=None
        if kind in ("root",*EVENTS.values()):
            require(len(fields)==2 and tid not in active and birth==len(tasks)+1 and
                    type(fields[0]) is int and positive(fields[1]),"ambiguous task birth")
            parent, ticks = fields
            if kind=="root":
                require(not tasks and parent==0,"different enrolled root")
            else:
                require(parent in tasks and parent not in ending and active.get(tasks[parent]["tid"])==parent,
                        "missing live historical creator")
                require(ticks>=tasks[parent]["ticks"],"child predates creator")
                if counted:
                    require(tasks[parent].get("enabled") and "instructions" not in tasks[parent],
                            "creator outside counter coverage")
            tasks[birth]={"tid":tid,"ticks":ticks,"parent":parent,"kind":kind}
            active[tid]=birth
        else:
            require(active.get(tid)==birth,"unknown or reused task identity")
            task=tasks[birth]
            if counted and kind!="counter_start":
                require(task.get("enabled"),"missing initial counter enable")
            if kind=="counter_start":
                require(counted and not fields and not task.get("enabled") and birth not in ending,
                        "invalid counter start")
                task["enabled"]=True
            elif kind=="counter_stop":
                require(counted and len(fields)==3 and "instructions" not in task and birth not in ending
                        and all(type(n) is int and 0<=n<2**64 for n in fields) and fields[1]==fields[2]>0,
                        "missing or multiplexed counter")
                task["instructions"],task["enabled_ns"],task["running_ns"]=fields
                pending_exit=birth
            elif kind=="exec":
                require(not fields and birth not in ending,"invalid exec lifetime")
                if birth==1:
                    root_exec=True
            elif kind=="ending":
                require(len(fields)==1 and type(fields[0]) is int and 0<=fields[0]<=65535
                        and birth not in ending,"invalid kernel exit notice")
                if counted:
                    require("instructions" in task,"terminal stop lacks PMU sample")
                ending[birth]=fields[0]
            else:
                require(kind=="exit" and len(fields)==1 and type(fields[0]) is int and
                        birth in ending and (not require_matching_exit or fields[0]==ending[birth]) and
                        (os.WIFEXITED(fields[0]) or os.WIFSIGNALED(fields[0])),"unmatched terminal exit")
                tasks[birth]["status"]=fields[0]
                del active[tid]
    require(not active and pending_exit is None and len(ending)==len(tasks) and root_exec,"incomplete task tree")
    if swept:
        from host_birth_sweeps import validate
        validate(record,tasks)
    return tasks


def capture(command, count_user=False, *, caller_challenge=None, birth_sweeps=False, group_observer=None):
    require(not birth_sweeps or count_user,"birth sweeps require --count-user")
    require(command and command[0],"missing host adapter command")
    require(caller_challenge is None or type(caller_challenge) is bytes and len(caller_challenge)==32,
            "invalid caller challenge")
    challenge=os.urandom(32) if caller_challenge is None else caller_challenge
    boot=Path("/proc/sys/kernel/random/boot_id").read_text().strip()
    ns=os.stat("/proc/self/ns/pid").st_ino
    root=os.fork()
    if root==0:
        try:
            ptrace(TRACEME,0)
            os.kill(os.getpid(),signal.SIGSTOP)
            env=os.environ.copy()
            env["V3_HOST_LIFECYCLE_CHALLENGE"]=challenge.hex()
            os.execvpe(command[0],command,env)
        finally:
            os._exit(127)
    _,status=os.waitpid(root,0)
    require(os.WIFSTOPPED(status) and os.WSTOPSIG(status)==signal.SIGSTOP,"missing initial stop")
    ptrace(SETOPTIONS,root,OPTIONS)
    rows=[["root",root,1,0,start_ticks(root)]]
    if group_observer is not None:
        group_observer("birth",root,1)
    active={root:1}
    pending=set()
    newborn=set()
    serial=1
    counters={}
    counter_failure=None
    def start(tid):
        nonlocal counter_failure
        if count_user:
            require(tid not in counters,"duplicate active counter")
            try:
                counters[tid]=start_counter(tid)
            except (OSError,ValueError) as error:
                counter_failure=error
            else:
                rows.append(["counter_start",tid,active[tid]])
    samples=[]
    def sweep(birth):
        nonlocal counter_failure
        if counter_failure is None:
            try:
                def read_all():
                    return [[active[t],*read_counter(fd)] for t,fd in counters.items()]
                before=read_all()
                # The cut is here, after every first read and before every second read.
                after=read_all()
                samples.append(dict(birth=birth,event=len(rows),before=before,after=after))
            except (OSError,ValueError) as error:
                counter_failure=error
    start(root)
    if birth_sweeps:
        sweep(1)
    ptrace(CONT,root)
    while active:
        tid,status=os.waitpid(-1,WALL)
        if tid not in active:
            # Child's initial SIGSTOP can precede delivery of its creator's
            # kernel event. Hold it until that event names this exact TID.
            require(tid not in pending and os.WIFSTOPPED(status) and status>>16==0
                    and os.WSTOPSIG(status)==signal.SIGSTOP,"unknown lifecycle observer event")
            pending.add(tid)
            continue
        birth=active[tid]
        if os.WIFEXITED(status) or os.WIFSIGNALED(status):
            rows.append(["exit",tid,birth,status])
            del active[tid]
            continue
        require(os.WIFSTOPPED(status),"non-stop lifecycle notification")
        delivered=os.WSTOPSIG(status)
        event=status>>16
        if event:
            require(delivered==signal.SIGTRAP,"invalid ptrace event")
            msg=event_message(tid)
            if event in EVENTS:
                require(msg>0 and msg not in active,"duplicate live TID")
                serial+=1
                rows.append([EVENTS[event],msg,serial,birth,start_ticks(msg)])
                if group_observer is not None:
                    group_observer("birth",msg,serial)
                active[msg]=serial
                if birth_sweeps:
                    if msg in pending:
                        pending.remove(msg)
                    else:
                        child,initial=os.waitpid(msg,WALL)
                        require(child==msg and os.WIFSTOPPED(initial) and initial>>16==0 and
                                os.WSTOPSIG(initial)==signal.SIGSTOP,"missing newborn initial stop")
                    start(msg)
                    sweep(serial)
                    ptrace(CONT,msg)
                elif msg in pending:
                    pending.remove(msg)
                    start(msg)
                    ptrace(CONT,msg)
                else:
                    newborn.add(msg)
            elif event==EXEC:
                # A nonleader exec can replace the numeric identity of an
                # existing leader. This profile refuses the ambiguous transfer.
                require(msg==tid,"exec changed thread identity")
                rows.append(["exec",tid,birth])
            else:
                require(event==EXIT,"unexpected kernel lifecycle event")
                if group_observer is not None:
                    group_observer("ending",tid,birth)
                if tid in counters:
                    try:
                        sample=stop_counter(counters.pop(tid))
                    except (OSError,ValueError) as error:
                        counter_failure=error
                    else:
                        rows.append(["counter_stop",tid,birth,*sample])
                rows.append(["ending",tid,birth,msg])
            delivered=0
        elif tid in newborn:
            require(delivered==signal.SIGSTOP,"unexpected newborn signal")
            newborn.remove(tid)
            start(tid)
            delivered=0
        elif delivered in (signal.SIGSTOP,signal.SIGTSTP,signal.SIGTTIN,signal.SIGTTOU):
            raise ValueError("unsupported group stop")
        try:
            ptrace(CONT,tid,delivered)
        except ProcessLookupError:
            if group_observer is None or event!=EXIT:
                raise
            # A group exit can overtake this terminal stop. Preserve ESRCH
            # and keep the task active until waitpid supplies its raw status.
            group_observer("terminal_cont_esrch",tid,birth)
    require(not counters and not pending and not newborn,"unresolved child birth")
    # Let the launched adapter complete its own cleanup if the host PMU
    # refuses a later task. Only a fully covered run can produce evidence.
    if group_observer is None and counter_failure is not None:
        raise RuntimeError("host PMU did not cover every task; child tree exited") from counter_failure
    result=dict(format=COUNTED if count_user else VERSION,boot_id=boot,pid_namespace=ns,challenge_sha256=sha256(challenge).hexdigest(),events=rows)
    if birth_sweeps:
        result.update(format=SWEPT,birth_samples=samples)
    if group_observer is not None:
        # Prospective recorder persists both raw statuses before independent replay.
        root_exit=next(r[3] for r in rows if r[:3]==["exit",root,1])
        return result,os.waitstatus_to_exitcode(root_exit)
    tree=replay(result)
    return result,os.waitstatus_to_exitcode(tree[1]["status"])


def summarize(record,host=None):
    tree=replay(record)
    if host is not None:
        challenge=bytes.fromhex(host["public_challenge"])
        require(len(challenge)==32 and sha256(challenge).hexdigest()==record["challenge_sha256"] and
                host["host_lifecycle_root_tid"]==tree[1]["tid"] and tree[1]["status"]==0,
                "different public challenge, root task or terminal status")
    result=dict(root_tid=tree[1]["tid"],tasks=len(tree),creator_edges=len(tree)-1,
                nonzero_exits=sum(t["status"]!=0 for t in tree.values()),
                reused_tids=len(tree)-len({t["tid"] for t in tree.values()}),
                unresolved_host_membership="unknown outside observed tree")
    if record["format"] in COUNT_FORMATS:
        result.update(host_tree_user_instructions=sum(task["instructions"] for task in tree.values()),
                      counted_lifetimes=len(tree),counter="pinned per-thread hardware instructions; user mode")
    return result


def member(tree, tid, birth):
    """Resolve only observed descendants. Absence carries no background classification."""
    task=tree.get(birth)
    return True if task is not None and task["tid"]==tid else None


def joined(record, run, identity, recipient_verifier, service_verifier, selector=None, *, stack_response_wire=False):
    from check_recipient_pair import check
    signed=check(run,identity,recipient_verifier,service_verifier,stack_response_wire=stack_response_wire)
    require(selector is None or signed["selector"]==selector,"different signed fixture")
    require(signed["service_epoch_association"]=="signed-service-challenge-and-offer",
            "service association must be signed")
    # Use the challenge from the authenticated completion for this join.
    host=json.loads((run/"host.json").read_bytes())
    result=summarize(record,dict(public_challenge=signed["public_challenge"],
                                 host_lifecycle_root_tid=host["host_lifecycle_root_tid"]))
    return dict(**result,boot_id=record["boot_id"],pid_namespace=record["pid_namespace"],
                challenge_sha256=record["challenge_sha256"],service_epoch=signed["service_epoch"],
                recipient_epoch=signed["recipient_epoch"],
                trace_authority="host kernel and operator")


def counted_pair(archive, identity, recipient_verifier, service_verifier):
    results=[]
    for selector,name in enumerate(("counted-admitted","counted-refused")):
        arm=archive/name
        record=json.loads((arm/"host-lifecycle.json").read_bytes())
        require(record["format"] in COUNT_FORMATS,"both arms need complete task counters")
        result=joined(record,arm,identity,recipient_verifier,service_verifier,selector)
        result["root_user_instructions"]=replay(record)[1]["instructions"]
        results.append(result)
    return compare_counted(*results)


def compare_counted(left,right):
    from check_recipient_pair import epoch
    require((left["boot_id"],left["pid_namespace"])==(right["boot_id"],right["pid_namespace"]) and
            left["challenge_sha256"]!=right["challenge_sha256"] and
            len({epoch(r[key])[0] for r in (left,right) for key in ("service_epoch","recipient_epoch")})==1 and
            len({epoch(r[key]) for r in (left,right) for key in ("service_epoch","recipient_epoch")})==4,
            "expected fresh distinct guest lifetimes and a shared host")
    total=right["host_tree_user_instructions"]-left["host_tree_user_instructions"]
    root=right["root_user_instructions"]-left["root_user_instructions"]
    return dict(admitted=left,refused=right,refused_minus_admitted_host_instructions=total,
                refused_minus_admitted_root_instructions=root,refused_minus_admitted_nonroot_instructions=total-root)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    modes=cli.add_subparsers(dest="action",required=True)
    cap=modes.add_parser("capture")
    cap.add_argument("--count-user",action="store_true")
    cap.add_argument("--birth-sweeps",action="store_true",help="bracket one cut per birth with two live PMU sweeps")
    from recipient_pair_host import public_nonce
    cap.add_argument("--challenge",type=public_nonce,help="fresh caller nonce to forward to the traced adapter")
    cap.add_argument("output",type=Path)
    cap.add_argument("command",nargs=argparse.REMAINDER)
    check=modes.add_parser("check")
    check.add_argument("output",type=Path)
    check.add_argument("--host",type=Path)
    epoch=modes.add_parser("check-epoch")
    for name in ("output","run","identity","recipient_verifier","service_verifier"):
        epoch.add_argument(name,type=Path)
    pair=modes.add_parser("check-counted-pair")
    for name in ("archive","identity","recipient_verifier","service_verifier"):
        pair.add_argument(name,type=Path)
    args=cli.parse_args()
    if args.action=="capture":
        require(not args.output.exists(),"capture already exists")
        command=args.command[1:] if args.command[:1]==["--"] else args.command
        record,code=capture(command,args.count_user,caller_challenge=args.challenge,birth_sweeps=args.birth_sweeps)
        with args.output.open("x") as out:
            json.dump(record,out,indent=2)
            out.write("\n")
        return code if code>=0 else 128-code
    if args.action=="check-counted-pair":
        print(json.dumps(counted_pair(args.archive,args.identity,args.recipient_verifier,args.service_verifier),indent=2))
        return 0
    if args.action=="check-epoch":
        print(json.dumps(joined(json.loads(args.output.read_bytes()),args.run,args.identity,
                                args.recipient_verifier,args.service_verifier),indent=2))
        return 0
    host=json.loads(args.host.read_bytes()) if args.host else None
    print(json.dumps(summarize(json.loads(args.output.read_bytes()),host),indent=2))
    return 0


if __name__=="__main__":
    sys.exit(main())
