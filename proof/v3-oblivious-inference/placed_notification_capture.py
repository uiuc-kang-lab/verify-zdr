"""Launch the enrolled CPU partition and sample its notification and private tasks."""
import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import select
import stat
import subprocess
import sys
import time

from addressed_reference import digest
from mailbox_placement import image_pins
from standby_worker import observe_topology, partition, verify_relay_domains
from trusted_mailbox_epoch import FIXED_INPUT_CLIENTS, PLACED_CLIENTS, PLACED_NOTIFICATION_CLIENT, WORKER

HERE = Path(__file__).resolve().parent


def tasks(pid):
    return (Path("/proc")/str(pid)/"task").iterdir()


def descendants(root):
    pending = [root]
    while pending:
        pid = pending.pop()
        yield pid
        for task in tasks(pid):
            pending.extend(map(int,(task/"children").read_text().split()))


def threads(pid):
    return [dict(tid=int(task.name),name=(task/"comm").read_text().strip(),
                 cpus=sorted(os.sched_getaffinity(int(task.name)))) for task in tasks(pid)]


def snapshot(root, relay):
    begin = time.monotonic_ns()
    records = {}
    for pid in [relay,*descendants(root)]:
        if pid == root:
            continue
        proc = Path("/proc")/str(pid)
        exe = (proc/"exe").readlink()
        if str(exe) == "/memfd:v3_mailbox_worker (deleted)":
            role = "worker"
            pin = digest(proc/"exe")
        elif exe.name in ("nitro-client","v3_mailbox_worker","nitro-relay"):
            role = {"nitro-client":"client","v3_mailbox_worker":"worker","nitro-relay":"relay"}[exe.name]
            pin = digest(proc/"exe")
        else:
            args = (proc/"cmdline").read_bytes().split(b"\0")
            role = next((name for name,file in (("reader","notification_receiver.py"),
                        ("collector","capture_mailbox_transport.py")) if os.fsencode(HERE/file) in args),None)
            if role is None:
                continue
            pin = None
        if role in records:
            raise ValueError(f"duplicate enrolled {role}")
        records[role] = dict(pid=pid,sha256=pin,threads=threads(pid))
        if role == "client":
            records[role]["stdio_types"] = [stat.S_IFMT((proc/"fd"/str(fd)).stat().st_mode)
                                              for fd in (0,1)]
    return dict(begin_ns=begin,end_ns=time.monotonic_ns(),tasks=records)


def check_sample(sample,cpu,private,pin=PLACED_NOTIFICATION_CLIENT):
    if pin not in PLACED_CLIENTS:
        raise ValueError("unenrolled placed client")
    rows = sample["tasks"]
    if set(rows) != {"reader","client","worker","relay","collector"}:
        raise ValueError("incomplete active notification cohort")
    for role,expected_pin in (("client",pin),("worker",WORKER),("relay",image_pins()["relay"])):
        if rows[role]["sha256"] != expected_pin:
            raise ValueError(f"different {role} executable")
    for role,r in rows.items():
        ts = r["threads"]
        ids = [t["tid"] for t in ts]
        if (type(r["pid"]) is not int or r["pid"]<=0 or r["pid"] not in ids or len(set(ids))!=len(ids)
                or any(type(tid) is not int or tid<=0 for tid in ids)):
            raise ValueError(f"inconsistent {role} task identities")
        public = [t for t in ts if role=="reader" or (role=="client" and t["name"]=="v3-notify")]
        if not ts or len(public) != int(role in ("reader","client")):
            raise ValueError(f"different {role} notification thread count")
        if role=="client" and (len(ts)<3 or public[0]["tid"]==r["pid"]):
            raise ValueError("missing separate client coordinator or request thread")
        for t in ts:
            if t["cpus"] != ([cpu] if t in public else private):
                raise ValueError(f"different {role} CPU affinity")


def check_client_stdio(placement):
    samples = placement["samples"]
    if len(samples) != 2 or any(sample["tasks"]["client"].get("stdio_types") != [stat.S_IFSOCK, stat.S_IFIFO]
                                for sample in samples):
        raise ValueError("client stdin and stdout must sample as a socket and a pipe")


def check_pair(cover, genuine, pin=PLACED_NOTIFICATION_CLIENT, *, require_disjoint=False):
    placements = []
    for folder,role in ((cover,"cover"),(genuine,"genuine")):
        def load(name):
            return json.loads((folder/name).read_bytes())
        record = load("placement.json")
        late = load("release-placement.json")
        report = load("summary.json" if role=="genuine" else "owner.json")
        worker = load("shadow.json") if role=="genuine" else report
        trace = load("transport.json")
        cpu,core,private = record["cpu"],record["core"],record["private"]
        topology = record["topology"]
        enclave = load("result.json")["launch"]["CPUIDs"]
        if (not private or not core or core!=sorted(set(core)) or private!=sorted(set(private))
                or any(type(c) is not int or c<0 for c in [cpu,*core,*private])
                or cpu!=topology["cpu"] or core!=topology["siblings"] or cpu not in core
                or set(core).intersection(private) or set(enclave).intersection(core+private)
                or not set(core)<=set(topology["last_cache_cpus"]) & set(topology["numa_cpus"])):
            raise ValueError("invalid notification core or private placement")
        one,two = record["samples"]
        if not (report["start_ns"] <= one["begin_ns"] <= one["end_ns"] < two["begin_ns"] <= two["end_ns"]
                and trace["request_forwarded_ns"] <= two["begin_ns"] <= two["end_ns"] <= trace["response_forwarded_ns"]):
            raise ValueError("placement outside the active request")
        domain_sample = record.get("private_domains")
        if domain_sample is not None:
            if not two["end_ns"] <= domain_sample["seen_ns"] <= late["begin_ns"]:
                raise ValueError("private CPU topology sampled outside the placement interval")
            verify_relay_domains(dict(topology,relay_domains=domain_sample["domains"]),set(private),require_disjoint)
        elif require_disjoint:
            raise ValueError("missing private CPU domain evidence for disjoint placement")
        for sample in (one,two):
            check_sample(sample,cpu,private,pin)
            if (sample["tasks"]["worker"]["pid"]!=worker["retirement_worker_pid"]
                    or sample["tasks"]["client"]["pid"]!=report["receiver"]["pid"]):
                raise ValueError("different client or reserved worker in active sample")
        if (late["worker_pid"]!=worker["retirement_worker_pid"] or late["worker_exit_ready"] is not True
                or late["target_ns"]!=one["end_ns"]+205_000_000_000
                or not worker["worker_exit_seen_ns"]<=late["begin_ns"]
                or not late["target_ns"]<=late["begin_ns"]<=late["end_ns"]<=report["deadline_ns"]
                or set(late["tasks"])!={"client","reader"}):
            raise ValueError("different late placement observation")
        # Confirm identities as well as masks of both retained endpoints.
        for name in ("client","reader"):
            sets = []
            for sample in (one,two,late):
                row=sample["tasks"][name]
                if row["pid"]!=one["tasks"][name]["pid"]:
                    raise ValueError("different endpoint across observations")
                refs=[t for t in row["threads"] if name=="reader" or t["name"]=="v3-notify"]
                if len(refs)!=1 or any(t["cpus"]!=([cpu] if t in refs else private) for t in row["threads"]):
                    raise ValueError("different endpoint placement")
                sets.append(refs[0]["tid"])
            if len(set(sets))!=1:
                raise ValueError("notification endpoint thread changed")
        if pin in FIXED_INPUT_CLIENTS:
            end = request_worker_exit_bound(record,late,trace,pin)
            if report.get("receiver") is not None:
                grant = load("relay-grant.json") if report["notification"]=="01" else None
                interval = observed_registration(report,record,trace,grant,pin,end,role=role)
                if interval is not None:
                    if role=="cover":
                        from check_trusted_mailbox_epoch import check_owner_cut
                        if report["ticket"]!=1 or report["bit"]!=1:
                            raise ValueError("positive notification contradicts the owner cutoff")
                        check_owner_cut(report)
                    print(f"{folder.name}: local registration in {interval} ns (inclusive)")
            if end is not None and end < report["deadline_ns"]:
                print(f"{folder.name}: request thread absent by {report['deadline_ns']-end} ns before cutoff")
        placements.append((cpu,core,private,topology,domain_sample["domains"] if domain_sample else None))
    if placements[0]!=placements[1]:
        raise ValueError("different CPU boundaries in genuine and cover epochs")
    cpu,core,private,topology,_=placements[0]
    print(f"Notification CPU {cpu}, physical siblings {core}, {len(private)} private CPUs, "
          f"{len(set(private).intersection(topology['last_cache_cpus']))} share its last cache, "
          f"{len(set(private).intersection(topology['numa_cpus']))} share its NUMA node")


def request_worker_exit_bound(placement, late, transport, pin):
    """Return the late sample's end if it witnesses the enrolled request TID disappearing."""
    if pin not in FIXED_INPUT_CLIENTS:
        raise ValueError("different request worker profile")
    first, active = placement["samples"]
    if not (first["begin_ns"] <= first["end_ns"] <= active["begin_ns"] <= active["end_ns"]
            <= transport["receipt_forwarded_ns"] <= late["begin_ns"] <= late["end_ns"]):
        return None
    # The two runs of the scoped client have one coordinator, one request
    # thread, and one dispatcher named v3-notify. The capture enumerates
    # all client TIDs and checks that the process pidfd is still live.
    identities = []
    for sample in (first, active, late):
        client = sample["tasks"]["client"]
        pid = client["pid"]
        threads = client["threads"]
        by_id = {t["tid"]: t["name"] for t in threads}
        notify = [tid for tid,name in by_id.items() if name=="v3-notify"]
        if (len(by_id)!=len(threads) or by_id.get(pid)!="nitro-client" or len(notify)!=1
                or any(name not in ("nitro-client","v3-notify") for name in by_id.values())):
            return None
        if sample is not late and client["sha256"]!=pin:
            raise ValueError("different executable in active request sample")
        identities.append((pid,notify[0],set(by_id)-{pid,notify[0]}))
    coordinator, dispatcher, workers = identities[0]
    if (len(workers)!=1 or identities[1]!=identities[0]
            or identities[2]!=(coordinator,dispatcher,set())):
        return None
    return late["end_ns"]


def observed_registration(report,placement,transport,grant,pin,end,*,role="genuine"):
    """Retrospective interval from an attributed positive byte in this epoch."""
    from notification_receiver import validate
    from public_grant import collector_response_floor

    if role not in ("genuine","cover") or pin not in FIXED_INPUT_CLIENTS or report["client_sha256"]!=pin or report["trusted_role"]!=role:
        raise ValueError("different fixed-input client role or executable")
    pid = placement["samples"][0]["tasks"]["client"]["pid"]
    event = report["receiver"]
    cut = report["deadline_ns"]
    validate(event,pid,cut)
    if (report["client_pid"]!=pid or report["notification"]!=event["byte"]
            or (role=="genuine" and report["observed_ns"]!=event["returned_ns"])):
        raise ValueError("different epoch or receiver observation")
    if event["byte"]=="00":
        return None
    floor = collector_response_floor(grant,transport["request_forwarded_ns"])
    upper = cut-1 if end is None else min(cut-1,end)
    if floor is None or floor>upper:
        raise ValueError("positive notification contradicts the registration interval")
    return floor,upper


def parent_pid(proc):
    parent, = [int(line.split()[1]) for line in (proc/"status").read_text().splitlines()
               if line.startswith("PPid:")]
    return parent


def receiver_argument(proc):
    argv = (proc/"cmdline").read_bytes().split(b"\0")
    return argv[argv.index(os.fsencode(HERE/"notification_receiver.py"))+1]


def receiver_descriptor(proc):
    argument = receiver_argument(proc)
    if not os.path.isabs(argument):
        return int(argument)
    rows = [line.split(maxsplit=7) for line in (proc/"net/unix").read_bytes().splitlines()[1:]]
    inode, = [int(row[6]) for row in rows if len(row)==8 and row[7]==argument and int(row[4],16)==2]
    fd, = [int(f.name) for f in (proc/"fd").iterdir() if os.readlink(f)==f"socket:[{inode}]"]
    return fd


def sample_blocking_reader(folder):
    """Record a pending x86-64 recvmsg without retaining its user pointers."""
    placed = json.loads((folder/"placement.json").read_bytes())
    pid = placed["samples"][0]["tasks"]["reader"]["pid"]
    proc = Path("/proc")/str(pid)
    begin = time.monotonic_ns()
    expected_fd = receiver_descriptor(proc)
    number, fd, *_ = (proc/"syscall").read_text().split()
    flags = next(line.split()[1] for line in (proc/"fdinfo"/str(expected_fd)).read_text().splitlines()
                 if line.startswith("flags:"))
    row = dict(machine=os.uname().machine, pid=pid, begin_ns=begin, end_ns=time.monotonic_ns(),
               syscall=int(number), fd=int(fd,0), receiver_fd=expected_fd, flags=int(flags,8))
    check_blocking_reader(row,placed)
    (folder/"blocking-receive.json").write_text(json.dumps(row,indent=2)+"\n")


def check_blocking_reader(row,placed):
    last = placed["samples"][-1]
    fields = ("pid","begin_ns","end_ns","syscall","fd","receiver_fd","flags")
    if (any(type(row[k]) is not int or row[k]<0 for k in fields)
            or row["machine"]!="x86_64" or row["syscall"]!=47 or row["fd"]!=row["receiver_fd"]
            or row["flags"] & os.O_NONBLOCK
            or row["pid"]!=last["tasks"]["reader"]["pid"]
            or not last["end_ns"] <= row["begin_ns"] <= row["end_ns"]):
        raise ValueError("reader was not sampled in blocking recvmsg on its enrolled descriptor")


def sample_public_clock(folder, *, sample_owners=False):
    """Match the trusted launcher's public settings to the live addressed receiver."""
    placed = json.loads((folder/"placement.json").read_bytes())
    tasks = placed["samples"][-1]["tasks"]
    reader = tasks["reader"]["pid"]
    client = tasks["client"]["pid"]
    proc = Path("/proc")/str(reader)
    begin = time.monotonic_ns()
    candidates = [path for path in (folder/"public-launch.json", folder/"session"/"public-launch.json")
                  if path.is_file()]
    if len(candidates)!=1:
        raise ValueError("expected one public launch record for the sampled epoch")
    launch = json.loads(candidates[0].read_bytes())
    if (set(launch)!={"client_pid","deadline_ns","address"} or type(launch["client_pid"]) is not int
            or launch["client_pid"]!=client or type(launch["deadline_ns"]) is not int or launch["deadline_ns"]<=0
            or not isinstance(launch["address"],str) or not os.path.isabs(launch["address"])):
        raise ValueError("public launch record differs from the enrolled client")
    fd = receiver_descriptor(proc)
    target = os.readlink(proc/"fd"/str(fd))
    rows = [line.split(maxsplit=7) for line in (proc/"net/unix").read_bytes().splitlines()[1:]]
    bound, = [row for row in rows if len(row)==8 and target==f"socket:[{int(row[6])}]"]
    address = launch["address"]
    observation = dict(client_pid=client, reader_pid=reader, receiver_fd=fd, begin_ns=begin,
                       end_ns=time.monotonic_ns(), client_deadline_ns=launch["deadline_ns"],
                       clock_source="public-launch",
                       client_address=address, bound_address=os.fsdecode(bound[7]),
                       socket_type=int(bound[4],16), inode=int(bound[6]))
    if observation["client_address"]!=observation["bound_address"] or observation["socket_type"]!=2:
        raise ValueError("public client destination differs from sampled datagram receiver")
    if sample_owners:
        parent = parent_pid(proc)
        if parent!=placed["launcher_pid"] or parent!=parent_pid(Path("/proc")/str(tasks["collector"]["pid"])):
            raise ValueError("different notification reader parent")
        pids = {"launcher":parent, **{role:tasks[role]["pid"] for role in ("reader","collector","relay")}}
        with ExitStack() as stack:
            handles = [stack.enter_context(os.fdopen(os.pidfd_open(pid),"rb",buffering=0)) for pid in pids.values()]
            owners = {}
            for role,pid in pids.items():
                directory = Path("/proc")/str(pid)/"fd"
                owners[role] = sorted(int(f.name) for f in directory.iterdir() if os.readlink(f)==target)
            if select.select(handles,[],[],0)[0]:
                raise ValueError("sampled notification process exited")
        argument = receiver_argument(proc)
        if os.path.isabs(argument) and os.fsdecode(argument)!=address:
            raise ValueError("reader bind and client destination differ")
        observation.update(launcher_pid=parent,receiver_inode_fds=owners,
                           receiver_setup="reader-bind" if os.path.isabs(argument) else "inherited-fd",
                           end_ns=time.monotonic_ns())
        check_reader_ownership(observation)
    (folder/"public-clock.json").write_text(json.dumps(observation,indent=2)+"\n")


def check_reader_ownership(sample):
    owners = sample["receiver_inode_fds"]
    if (type(sample["launcher_pid"]) is not int or sample["launcher_pid"]<=0
            or sample["launcher_pid"]==sample["reader_pid"]
            or sample["receiver_setup"] not in ("reader-bind","inherited-fd")
            or owners!={"launcher":[],"collector":[],"relay":[],"reader":[sample["receiver_fd"]]}):
        raise ValueError("notification receiver descriptor ownership differed")


def check_public_clock_sample(sample,placement,pending,report,launch=None):
    if "clock_source" in sample or launch is not None:
        expected = dict(client_pid=sample["client_pid"], deadline_ns=sample["client_deadline_ns"],
                        address=sample["client_address"])
        if (sample.get("clock_source")!="public-launch" or launch!=expected
                or type(launch["client_pid"]) is not int or type(launch["deadline_ns"]) is not int
                or report.get("client_pid")!=expected["client_pid"]
                or ("launcher_pid" in sample and sample["launcher_pid"]!=placement.get("launcher_pid"))):
            raise ValueError("public launch and client endpoint report differ")
    tasks = placement["samples"][-1]["tasks"]
    if "receiver_inode_fds" in sample:
        check_reader_ownership(sample)
    if (sample["client_pid"]!=tasks["client"]["pid"] or sample["reader_pid"]!=tasks["reader"]["pid"]
            or sample["reader_pid"]!=pending["pid"] or sample["receiver_fd"]!=pending["fd"]
            or sample["client_deadline_ns"]!=report["deadline_ns"] or sample["socket_type"]!=2
            or type(sample["inode"]) is not int or sample["inode"]<=0
            or not Path(sample["client_address"]).is_absolute() or sample["client_address"]!=sample["bound_address"]
            or not placement["samples"][-1]["end_ns"]<=sample["begin_ns"]<=sample["end_ns"]<=report["deadline_ns"]):
        raise ValueError("different live client deadline, socket address or observation interval")


def sample_release(report):
    """Observe client and receiver eligibility shortly before the public opportunity."""
    placed = json.loads(report.read_bytes())
    early = placed["samples"][0]
    known = early["tasks"]
    with ExitStack() as stack:
        handles = {role:stack.enter_context(os.fdopen(os.pidfd_open(known[role]["pid"]),"rb",buffering=0))
                   for role in ("client","reader","worker")}
        target = early["end_ns"] + 205_000_000_000
        time.sleep(max(0,(target-time.monotonic_ns())/1e9))
        begin = time.monotonic_ns()
        worker_exited = bool(select.select([handles["worker"]],[],[],0)[0])
        sample = {}
        for role in ("client","reader"):
            pid = known[role]["pid"]
            sample[role] = dict(pid=pid,threads=threads(pid))
        if select.select([handles["client"],handles["reader"]],[],[],0)[0]:
            raise ValueError("notification endpoint exited during the release placement sample")
        stamp = dict(target_ns=target,begin_ns=begin,end_ns=time.monotonic_ns(),
                     worker_pid=known["worker"]["pid"],worker_exit_ready=worker_exited,tasks=sample)
        (report.parent/"release-placement.json").write_text(json.dumps(stamp,indent=2)+"\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=("relay","capture"))
    parser.add_argument("--require-disjoint",action="store_true",
                        help="require private CPUs outside the notification LLC and NUMA node")
    parser.add_argument("--relay",type=int)
    parser.add_argument("--report",type=Path)
    if "--" not in sys.argv or sys.argv[-1] == "--":
        parser.error("expected -- COMMAND")
    split = sys.argv.index("--")
    args = parser.parse_args(sys.argv[1:split])
    command = sys.argv[split+1:]
    cpu,core,private = partition(require_disjoint=args.require_disjoint)
    if args.mode=="capture" and (not args.relay or not args.report):
        parser.error("capture requires --relay and --report")
    if args.require_disjoint:
        verify_relay_domains(observe_topology(cpu,private),set(private),True)
    os.sched_setaffinity(0,set(private))
    if args.mode=="relay":
        os.execvp(command[0],command)
    with subprocess.Popen(command,env=dict(os.environ,V3_NOTIFICATION_CPU=str(cpu))) as child:
        samples = []
        limit = time.monotonic()+100
        while len(samples)<2 and child.poll() is None and time.monotonic()<limit:
            try:
                sample = snapshot(child.pid,args.relay)
            except (FileNotFoundError, ProcessLookupError):
                time.sleep(.2)
                continue
            cohort = sample["tasks"]
            if "client" in cohort and any(t["name"]=="v3-notify" and t["cpus"]==[cpu]
                                          for t in cohort["client"]["threads"]):
                check_sample(sample,cpu,private,cohort["client"]["sha256"])
                samples.append(sample)
            time.sleep(10 if samples else .2)
        if len(samples)!=2:
            raise ValueError("missing live placement observations")
        topology = observe_topology(cpu,private)
        verify_relay_domains(topology,set(private),args.require_disjoint)
        domains = dict(seen_ns=topology.pop("seen_ns"),domains=topology.pop("relay_domains"))
        launcher_pid = parent_pid(Path("/proc")/str(samples[-1]["tasks"]["collector"]["pid"]))
        if launcher_pid not in descendants(child.pid):
            raise ValueError("collector launcher outside the capture tree")
        record = dict(cpu=cpu,core=core,private=private,topology=topology,samples=samples,private_domains=domains,
                      launcher_pid=launcher_pid)
        args.report.write_text(json.dumps(record,indent=2)+"\n")
        sample_release(args.report)
        return child.wait()


if __name__=="__main__":
    if len(sys.argv)==3 and sys.argv[1] in ("sample-public-clock","sample-reader-ownership"):
        sample_public_clock(Path(sys.argv[2]), sample_owners=sys.argv[1]=="sample-reader-ownership")
    elif len(sys.argv)==3 and sys.argv[1]=="sample-blocking-reader":
        sample_blocking_reader(Path(sys.argv[2]))
    elif len(sys.argv)==3 and sys.argv[1]=="sample-release":
        sample_release(Path(sys.argv[2])/"placement.json")
    else:
        raise SystemExit(main())
