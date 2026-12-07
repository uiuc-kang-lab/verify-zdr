"""Own a one-epoch Qwen worker outside the development relay's lifetime."""
from contextlib import contextmanager,nullcontext
from hmac import compare_digest
import json
import os
from pathlib import Path
import re
import select
import subprocess
import threading
import time
import uuid

from addressed_reference import WEIGHTS, digest

WORKER="96327fab7db3535a8d281ef1da6be66d33ca05a3ae49060e351dcc871829e999"
RETAINED_WORKER="42ffb67825e8322eb851082e3f3ded68ae1be11b878c20cfe0bc2752e7b38ce7"
PREARMED_WORKER="f2797d0c35db73fc5e0ef6c6c322e4aacc882fc27f76115e86cd1300978a6693"
FIXED_WORKER="50c7ad69292c2c23c41c1264d0031f7e0286b0a2c25bf3a26f6a18a80bbc17c3"
INTEGER_WORKER="9d58042bf3ed5755538ad7a34338f3ce937d7bb2c883e84453e63b28211b33ca"
DISPATCH_WORKER="2a6605c4c06f2ee6533ffc2ec5c06f29896278928b9b7d2da0e90543aaf1a182"
INTEGER_BUILDS=(INTEGER_WORKER,DISPATCH_WORKER)
FIXED_BUILDS=(FIXED_WORKER,*INTEGER_BUILDS)
PREARMED_BUILDS=(PREARMED_WORKER,*FIXED_BUILDS)
RETAINED_BUILDS=(RETAINED_WORKER,*PREARMED_BUILDS)
MEMORY_LIMIT=2*1024**3
# workspace_plan(PREFILL_SLOTS + 2) and one f32 per vocabulary entry.
WORKSPACE_BYTES=((69+3*64+2)*57344+151936)*4
DOCKER=["sudo","-n","docker"]


def cpu_set(value):
    result=set()
    for item in value.split(","):
        bounds=item.split("-")
        result.update(range(int(bounds[0]),int(bounds[-1])+1))
    return result


def topology_for_cpu(cpu):
    core=Path(f"/sys/devices/system/cpu/cpu{cpu}")
    caches=[c for c in (core/"cache").glob("index*") if (c/"type").read_text().strip() in ("Data","Unified")]
    last=max(caches,key=lambda c:int((c/"level").read_text()))
    node,=core.glob("node[0-9]*")
    return dict(cpu=cpu,siblings=sorted(cpu_set((core/"topology/thread_siblings_list").read_text())),
                  last_cache_level=int((last/"level").read_text()),
                  last_cache_cpus=sorted(cpu_set((last/"shared_cpu_list").read_text())),
                  numa_node=node.name,numa_cpus=sorted(cpu_set((node/"cpulist").read_text())))


def partition(available=None,topology=topology_for_cpu,require_disjoint=False):
    """Choose the best available relay placement relative to one full worker core."""
    if available is None:
        available=os.sched_getaffinity(0)
    best=None
    visited=set()
    for cpu in sorted(available):
        if cpu in visited:
            continue
        domains=topology(cpu)
        core=set(domains["siblings"])
        visited.update(core)
        if cpu not in core or not core<=available:
            continue
        other=available-core
        cache=set(domains["last_cache_cpus"])
        node=set(domains["numa_cpus"])
        for relay in (other-cache-node,other-cache,other-node,other):
            if not relay:
                continue
            cache_separate=relay.isdisjoint(cache)
            node_separate=relay.isdisjoint(node)
            if require_disjoint and not (cache_separate and node_separate):
                continue
            rank=(cache_separate and node_separate,cache_separate,node_separate,len(relay),-cpu)
            if best is None or rank>best[0]:
                best=(rank,cpu,sorted(core),sorted(relay))
    if best is None:
        raise ValueError("no disjoint cache and NUMA CPU placement" if require_disjoint else
                         "need disjoint physical cores for worker and relay")
    return best[1:]


def observe_topology(cpu,relay_cpus):
    evidence=topology_for_cpu(cpu)
    grouped={}
    for relay_cpu in relay_cpus:
        domain=topology_for_cpu(relay_cpu)
        key=(tuple(domain["last_cache_cpus"]),tuple(domain["numa_cpus"]))
        grouped.setdefault(key,[]).append(relay_cpu)
    evidence["relay_domains"]=[dict(cpus=members,last_cache_cpus=cache,numa_cpus=node)
                               for (cache,node),members in grouped.items()]
    evidence["seen_ns"]=time.monotonic_ns()
    return evidence


def observe_listening_relay(output,expected):
    """Called by the launcher after listen and before starting the collector."""
    launch=json.loads((output/"launch.json").read_bytes())
    cid=str(launch["EnclaveCID"]).encode()
    relays=[]
    for proc in Path("/proc").glob("[0-9]*"):
        try:
            if (proc/"comm").read_text().strip()=="nitro-relay" and (proc/"cmdline").read_bytes().split(b"\0")[-2]==cid:
                relays.append(int(proc.name))
        except (FileNotFoundError,PermissionError,ProcessLookupError):
            continue
    relay,=relays
    affinity=sorted(os.sched_getaffinity(relay))
    if affinity!=sorted(cpu_set(expected)):
        raise ValueError("listening relay CPU placement differs from allocation")
    sample=dict(cid=int(cid),relay_affinity=affinity,relay_seen_ns=time.monotonic_ns())
    (output/"listening-relay.json").write_text(json.dumps(sample,indent=2)+"\n")


def observe_collector(output):
    """Read the collector's own cgroup in its private cgroup namespace."""
    sample=json.loads((output/"listening-relay.json").read_bytes())
    group=Path("/proc/self/cgroup").read_text().strip().split("::",1)[1]
    mask=Path("/sys/fs/cgroup")/group.lstrip("/")/"cpuset.cpus.effective"
    sample["collector_cgroup_cpus"]=sorted(cpu_set(mask.read_text()))
    sample["seen_ns"]=time.monotonic_ns()
    if sample["collector_cgroup_cpus"]!=sample["relay_affinity"]:
        raise ValueError("collector CPU placement differs from listening relay")
    return sample


def forward_record(stream,fd,evidence,allow_retirement=False):
    # The one-epoch worker writes one genuine 16-byte record. Its later exit
    # status is checked by the supervisor after publication.
    frame = bytearray(16)
    count = stream.readinto(frame)
    prepared = (count == 16) & compare_digest(frame[:4], b"V3A1")
    retired = allow_retirement & (count == 0)
    if not (prepared | retired):
        # Wake the consumer with an invalid frame on a worker protocol error.
        os.write(fd, b"!" * 16)
        raise ValueError("standby worker produced an incomplete record")
    observed = time.monotonic_ns()
    if os.write(fd, frame) != 16:
        raise ValueError("incomplete standby frame transfer")
    if retired:
        evidence["record_absent_at_exit_ns"] = observed
    else:
        evidence["record_seen_ns"] = observed


def locked_bytes(pid):
    status=Path(f"/proc/{pid}/status").read_text().splitlines()
    return int(next(row for row in status if row.startswith("VmLck:")).split()[1])*1024


def memory_placement(cgroup):
    rows=[line.split()[1:] for line in (cgroup/"memory.numa_stat").read_text().splitlines()
          if line.startswith("anon ")]
    if len(rows)!=1 or not rows[0]:
        raise ValueError("missing or ambiguous worker NUMA accounting")
    resident={}
    for field in rows[0]:
        node,value=field.split("=")
        if node in resident:
            raise ValueError("invalid worker NUMA accounting")
        resident[node]=int(value)
    return dict(allowed_nodes=sorted(cpu_set((cgroup/"cpuset.mems.effective").read_text())),
                anonymous_bytes=resident)


def check_memory_placement(sample,node,minimum):
    counts=sample["anonymous_bytes"]
    allowed=sample["allowed_nodes"]
    if (allowed!=[node] or type(allowed[0]) is not int or any(type(v) is not int or v<0 for v in counts.values())
            or any(not re.fullmatch(r"N(0|[1-9][0-9]*)",name) for name in counts)
            or sum(counts.values())>MEMORY_LIMIT
            or counts.get(f"N{node}",0)<minimum
            or any(v for name,v in counts.items() if name!=f"N{node}")):
        raise ValueError("reserved anonymous memory outside selected NUMA node or below required size")


@contextmanager
def reserve(directory,binary,prompt,output,require_disjoint=False,eof_retirement=False,scheduled=False,shadow=False):
    weights=Path(__file__).resolve().parents[2]/".tools/qwen3/weights.bf16"
    cpu,siblings,relay=partition(require_disjoint=require_disjoint)
    worker_digest=digest(binary)
    if worker_digest not in (WORKER,*RETAINED_BUILDS) or digest(weights)!=WEIGHTS:
        raise ValueError("different standby worker or model")
    grant=directory/"grant"
    record=directory/"record"
    os.mkfifo(grant,0o600)
    os.mkfifo(record,0o600)
    name="v3-standby-"+uuid.uuid4().hex
    cpu_node=int(topology_for_cpu(cpu)["numa_node"].removeprefix("node"))
    allowed=cpu_set(next(line.split()[1] for line in Path("/proc/self/status").read_text().splitlines()
                         if line.startswith("Mems_allowed_list:")))
    if require_disjoint and cpu_node not in allowed:
        raise ValueError("worker CPU node unavailable for memory allocation")
    memory_node=cpu_node if cpu_node in allowed else min(allowed)
    if worker_digest in FIXED_BUILDS:
        from addressed_reference import private_input
        envelope=subprocess.check_output([binary.resolve(),"encode-input"],input=private_input(prompt))
        if len(envelope)!=1052:
            raise ValueError("fixed reservation requires a full encoded V3 request")
        prompt=directory.parent/"reserved-request"
        with prompt.open("xb") as target:
            target.write(envelope)
    command=[*DOCKER,"run","--rm","--name",name,"--read-only","--network","none",
             "--cap-drop","ALL","--security-opt","no-new-privileges","--user",f"{os.getuid()}:{os.getgid()}",
             "--cpuset-cpus",str(cpu),"--cpuset-mems",str(memory_node),"--memory",str(MEMORY_LIMIT),"--memory-swap",str(MEMORY_LIMIT),
             "--ulimit","memlock=-1:-1","-v",f"{binary.resolve()}:/worker:ro","-v",f"{weights}:/weights:ro",
             "-v",f"{prompt.resolve(strict=True)}:/input:ro","-v",f"{grant}:/grant"]
    retained=worker_digest in RETAINED_BUILDS
    if scheduled and worker_digest not in PREARMED_BUILDS:
        raise ValueError("scheduled retirement requires the prearmed reservation")
    if eof_retirement and not retained:
        raise ValueError("EOF retirement requires the retained worker build")
    if retained:
        retirement=directory/"eof-retire" if eof_retirement else directory.parent/"retire-worker"
        os.mkfifo(retirement,0o600)
        command.extend(["-v",f"{retirement}:/retire"])
    command.extend(["fv-zdr-v2-cose-proof:local","/worker","standby","/weights","/input","/grant"])
    if retained:
        command.append("/retire")
    with subprocess.Popen(command,stdout=subprocess.PIPE) as proc:
        thread=None
        fd=None
        try:
            if not select.select([proc.stdout],[],[],90)[0] or proc.stdout.read(1)!=b"R":
                raise ValueError("standby worker did not reserve memory")
            info=json.loads(subprocess.check_output([*DOCKER,"inspect",name]))[0]
            pid=info["State"]["Pid"]
            locked=locked_bytes(pid)
            if locked<weights.stat().st_size+WORKSPACE_BYTES or os.sched_getaffinity(pid)!={cpu}:
                raise ValueError("worker page lock or CPU affinity differs")
            group=Path(f"/proc/{pid}/cgroup").read_text().strip().split("::",1)[1]
            cgroup=Path("/sys/fs/cgroup")/group.lstrip("/")
            if int((cgroup/"memory.max").read_text())!=MEMORY_LIMIT or int((cgroup/"memory.swap.max").read_text())!=0:
                raise ValueError("unexpected worker memory cgroup")
            residency=memory_placement(cgroup)
            check_memory_placement(residency,memory_node,weights.stat().st_size+WORKSPACE_BYTES)
            evidence=dict(memory_node=memory_node,residency=residency,worker_sha256=worker_digest,weights_sha256=WEIGHTS,model_bytes=weights.stat().st_size,
                          locked_bytes=locked,worker_cpu=cpu,worker_core=siblings,relay_cpus=relay,
                          memory_limit=MEMORY_LIMIT,swap_limit=0,ready_ns=time.monotonic_ns())
            if worker_digest in PREARMED_BUILDS:
                sample=subprocess.check_output(["sudo","-n","python3","-B",str(Path(__file__).with_name("retirement_wait.py")),
                                                str(retirement),"--admission-pid",str(pid)])
                evidence["retirement_admission"]=json.loads(sample)
                if evidence["retirement_admission"]["reader_cpus"]!=[cpu]:
                    raise ValueError("protected retirement reader not on its reserved CPU")
            topology=observe_topology(cpu,relay)
            verify_relay_domains(topology,set(relay),require_disjoint)
            fd=os.open(record,os.O_RDWR|os.O_NONBLOCK)
            errors=[]
            def deliver():
                try:
                    forward_record(proc.stdout,fd,evidence,allow_retirement=scheduled)
                    if proc.stdout.read(1) or proc.wait()!=(137 if scheduled else 0):
                        raise ValueError("standby worker failed after its record")
                    if eof_retirement or scheduled:
                        evidence["worker_exit_seen_ns"]=time.monotonic_ns()
                except Exception as exc:
                    errors.append(exc)
            thread=threading.Thread(target=deliver)
            thread.start()
            if scheduled:
                from scheduled_retirement import supervise
                schedule=supervise(pid,directory,output)
                evidence["scheduled_role"]="shadow" if shadow else "addressed"
            else:
                schedule=nullcontext()
            with schedule:
                yield ",".join(map(str,relay))
            if eof_retirement or scheduled:
                proc.wait(timeout=15)
            elif retained:
                if Path(f"/proc/{pid}/cgroup").read_text().strip().split("::",1)[1]!=group:
                    raise ValueError("worker left its reserved cgroup before retirement")
                late_locked=locked_bytes(pid)
                if late_locked<locked:
                    raise ValueError("worker released locked memory before retirement")
                evidence["retirement_locked_bytes"]=late_locked
                with os.fdopen(os.open(retirement,os.O_WRONLY|os.O_NONBLOCK),"wb",buffering=0) as port:
                    evidence["retirement_signal_ns"]=time.monotonic_ns()
                    port.write(b"\x02")
                proc.wait(timeout=15)
        finally:
            if proc.poll() is None:
                subprocess.run([*DOCKER,"rm","-f",name],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
            if thread is not None:
                thread.join()
            if fd is not None:
                os.close(fd)
        if errors:
            raise errors[0]
        if "record_seen_ns" not in evidence and not (scheduled and "record_absent_at_exit_ns" in evidence):
            raise ValueError("isolated worker did not deliver its padded record")
        evidence["supervisor_finished_ns"]=time.monotonic_ns()
        (output/"session/worker-topology.json").write_text(json.dumps(topology,indent=2)+"\n")
        (output/"session/isolated-worker.json").write_text(json.dumps(evidence,indent=2)+"\n")


def replay(session,events,report,trace,idle=False,shadow=False):
    from checkpoint_observer import request_brackets
    reserve=json.loads((session/"isolated-worker.json").read_bytes())
    placement=json.loads((session/"relay-placement.json").read_bytes())
    topology=json.loads((session/"worker-topology.json").read_bytes())
    launched=json.loads((session/"result.json").read_bytes())
    sent,read,eof=request_brackets(report,trace)
    memory=reserve["locked_bytes"]
    core=set(reserve["worker_core"])
    relay=set(reserve["relay_cpus"])
    grant=events.get("standby_signal_ns")
    ready=reserve["ready_ns"]
    recorded=reserve.get("record_seen_ns")
    public_eof=report["public_eof_ns" if idle or shadow else "public_eof_before_private_join_ns"]
    work={}
    if idle:
        if reserve.get("scheduled_role")!="idle" or recorded is not None or grant is not None:
            raise ValueError("unexpected private work in the genuine idle reservation")
    else:
        if not sent<=events["request_forwarded_ns"]<=grant<=read:
            raise ValueError("worker grant outside forwarding interval")
        work.update(grant_after_request_ns=grant-sent,relay_read_after_grant_ns=read-grant)
        if "standby_return_ns" in events:
            returned=events["standby_return_ns"]
            if type(returned) is not int or not grant<=returned<=min(read,events["startup_wake_ns"]):
                raise ValueError("grant return outside write interval or after startup wake")
            work["grant_return_after_request_ns"]=returned-sent
        if (session/"public-grant.json").is_file():
            from public_grant import check
            public=json.loads((session/"public-grant.json").read_bytes())
            if public.get("request_ns")!=events["request_forwarded_ns"]:
                raise ValueError("different public request anchor for grant")
            work["public_grant"]=check(public,events["request_forwarded_ns"],events)
        if shadow:
            if reserve.get("scheduled_role")!="shadow":
                raise ValueError("genuine work grant requires a shadow reservation")
            absent=reserve.get("record_absent_at_exit_ns")
            if ((recorded is None)==(absent is None)
                    or recorded is not None and not grant<=recorded<=reserve["worker_exit_seen_ns"]):
                raise ValueError("inconsistent shadow record outcome")
            if recorded is not None:
                work["record_after_grant_ns"]=recorded-grant
        elif recorded is None:
            if reserve.get("scheduled_role")!="addressed" or "record_absent_at_exit_ns" not in reserve:
                raise ValueError("missing ordinary worker record")
        elif not grant<=recorded<=events["prepared_ns"] or "record_absent_at_exit_ns" in reserve:
            raise ValueError("worker record chronology differs")
        else:
            work["record_after_grant_ns"]=recorded-grant
    last_start,last_end=trace["observer_monotonic_brackets_ns"][-1]
    eof_return=eof+last_end-last_start
    if (reserve["worker_sha256"] not in (WORKER,*RETAINED_BUILDS) or reserve["weights_sha256"]!=WEIGHTS
            or reserve["model_bytes"]!=(Path(__file__).resolve().parents[2]/".tools/qwen3/weights.bf16").stat().st_size
            or not reserve["model_bytes"]+WORKSPACE_BYTES<=memory<=MEMORY_LIMIT or reserve["memory_limit"]!=MEMORY_LIMIT
            or reserve["swap_limit"]!=0 or reserve["worker_cpu"] not in core or not relay or core & relay
            or set(placement["relay_affinity"])!=relay or set(placement["collector_cgroup_cpus"])!=relay
            or topology["cpu"]!=reserve["worker_cpu"] or set(topology["siblings"])!=core
            or not core<=set(topology["last_cache_cpus"]) or not core<=set(topology["numa_cpus"])
            or not ready<=topology["seen_ns"]<=reserve["supervisor_finished_ns"]
            or placement["cid"]!=launched["launch"]["EnclaveCID"]
            or not ready<report["readiness"]["start_ns"]<=sent
            or not eof_return<=public_eof<=reserve["supervisor_finished_ns"]):
        raise ValueError("standby allocation, CPU placement or work grant chronology differs")
    retirement_fields={}
    if reserve.get("scheduled_role") in ("idle","addressed","shadow"):
        from scheduled_retirement import check
        retirement_fields["scheduled_retirement"]=check(session,public_eof)
        command=json.loads((session/"scheduled-retirement.json").read_bytes())
        if (reserve["worker_sha256"] not in PREARMED_BUILDS or reserve["scheduled_role"]!=("idle" if idle else "shadow" if shadow else "addressed")
                or not command["command_begin_ns"]<=reserve["worker_exit_seen_ns"]
                or not command["pidfd_exit_seen_ns"]<=reserve["supervisor_finished_ns"]):
            raise ValueError("scheduled reservation or exit differs from enrolled process")
        if "resource_sample_begin_ns" in command:
            if (not command["target_ns"]<=command["resource_sample_begin_ns"]<=command["command_begin_ns"]
                    or not memory<=command.get("locked_at_target_bytes",0)<=MEMORY_LIMIT):
                raise ValueError("reserved pages not witnessed at the public cleanup opportunity")
            retirement_fields["locked_at_cleanup_opportunity_bytes"]=command["locked_at_target_bytes"]
        if shadow and recorded is None:
            if not command["command_begin_ns"]<=absent<=reserve["worker_exit_seen_ns"]:
                raise ValueError("unbound missing shadow record")
            work["retired_without_shadow_record"]=True
        if not idle and not shadow and recorded is None:
            if (report["readiness"]["bit"] or not
                    command["command_begin_ns"]<=reserve["record_absent_at_exit_ns"]<=events["retired_without_record_ns"]):
                raise ValueError("unbound or delivered incomplete worker result")
            work["retired_without_record"]=True
        held_file=session/"held-worker.json"
        if held_file.is_file():
            held=json.loads(held_file.read_bytes())
            if (idle or recorded is not None or held["command"]!="SIGSTOP" or held["state"]!="T"
                    or command.get("state_at_target")!="T" or not memory<=held["locked_bytes"]<=MEMORY_LIMIT
                    or not grant<=held["begin_ns"]<=held["seen_ns"]<report["readiness"]["deadline_ns"]):
                raise ValueError("held worker did not span grant, cutoff and cleanup opportunity")
            work["stopped_before_cutoff_ns"]=report["readiness"]["deadline_ns"]-held["seen_ns"]
        if not public_eof<=reserve["worker_exit_seen_ns"]<=reserve["supervisor_finished_ns"]:
            raise ValueError("scheduled worker exit chronology differs")
    elif "eof_retirement" in report or "worker_exit_seen_ns" in reserve:
        event=report["eof_retirement"]
        begin,end=event["begin_ns"],event["end_ns"]
        if (reserve["worker_sha256"] not in RETAINED_BUILDS or event["bytes"]!=1
                or not public_eof<=begin<=end<=report["private_join_entry_ns"]<=reserve["supervisor_finished_ns"]
                or not max(recorded,begin)<=reserve["worker_exit_seen_ns"]<=reserve["supervisor_finished_ns"]):
            raise ValueError("invalid public EOF retirement before private joins")
        retirement_fields=dict(eof_to_retirement_write_ns=begin-public_eof,
                               retirement_write_duration_ns=end-begin,
                               worker_exit_seen_after_eof_ns=reserve["worker_exit_seen_ns"]-public_eof)
    elif reserve["worker_sha256"] in RETAINED_BUILDS:
        signal=reserve["retirement_signal_ns"]
        late=reserve["retirement_locked_bytes"]
        if not (public_eof<=signal<=reserve["supervisor_finished_ns"] and recorded<=signal
                and memory<=late<=MEMORY_LIMIT):
            raise ValueError("worker retirement preceded public EOF or lost reserved memory")
        retirement_fields=dict(retirement_after_public_eof_ns=signal-public_eof,retirement_locked_bytes=late)
    if reserve["worker_sha256"] in PREARMED_BUILDS:
        armed=reserve["retirement_admission"]
        if (armed["worker_sha256"]!=reserve["worker_sha256"] or armed["read_bytes"]!=1
                or type(armed["reader_tid"]) is not int or armed["reader_tid"]<=0
                or armed["reader_cpus"]!=[reserve["worker_cpu"]] or not memory<=armed["locked_bytes"]<=MEMORY_LIMIT
                or not ready<=armed["begin_ns"]<=armed["end_ns"]<=topology["seen_ns"]<report["readiness"]["start_ns"]):
            raise ValueError("invalid pre-admission protected retirement read")
        retirement_fields["retirement_armed_before_clock_ns"]=report["readiness"]["start_ns"]-armed["end_ns"]
    wait_file=session/"retirement-wait.json"
    if wait_file.is_file():
        wait=json.loads(wait_file.read_bytes())
        if (reserve["worker_sha256"] not in RETAINED_BUILDS or wait["worker_sha256"]!=reserve["worker_sha256"]
                or (reserve["worker_sha256"] in PREARMED_BUILDS
                    and (wait["reader_tid"]!=armed["reader_tid"] or wait["reader_cpus"]!=armed["reader_cpus"]))
                or wait["read_bytes"]!=1 or not memory<=wait["locked_bytes"]<=MEMORY_LIMIT
                or (idle and wait.get("main_waiting_for_grant") is not True)
                or not (ready if idle else recorded)<=wait["begin_ns"]<=wait["end_ns"]<eof):
            raise ValueError("invalid pre-EOF worker retirement wait")
        if idle:
            retirement_fields["waiting_for_first_grant_before_eof_ns"]=eof-wait["end_ns"]
        if "main_futex_op" in wait:
            if (reserve["worker_sha256"] not in PREARMED_BUILDS or wait["main_futex_op"] & ~(128|256) not in (0,9)
                    or not 0<wait["main_expected_tid"]==wait["reader_namespace_tid"]):
                raise ValueError("main worker wait differs from retirement reader TID")
            retirement_fields["main_reader_tid_wait_before_eof_ns"]=public_eof-wait["end_ns"]
        retirement_fields["retirement_wait_before_public_eof_ns"]=public_eof-wait["end_ns"]
    placement_fields={}
    if "relay_seen_ns" in placement:
        start=report["readiness"]["start_ns"]
        if not ready<=topology["seen_ns"]<=placement["relay_seen_ns"]<=placement["seen_ns"]<start:
            raise ValueError("standby topology or CPU placement sampled outside admission")
        placement_fields["placement_before_public_clock_ns"]=start-placement["seen_ns"]
    elif not grant<=placement["seen_ns"]<=reserve["supervisor_finished_ns"]:
        raise ValueError("legacy runtime placement outside epoch")
    mem_fields={}
    if "residency" in reserve or "memory_node" in reserve:
        node=reserve["memory_node"]
        if type(node) is not int or node<0:
            raise ValueError("invalid worker memory node")
        check_memory_placement(reserve["residency"],node,reserve["model_bytes"]+WORKSPACE_BYTES)
        mem_fields=dict(worker_memory_node=node,worker_memory_on_cpu_node=topology["numa_node"]==f"node{node}",
                        resident_anonymous_bytes=reserve["residency"]["anonymous_bytes"][f"N{node}"])
    relay_domains=topology.get("relay_domains")
    if relay_domains is not None:
        verify_relay_domains(topology,relay)
    if reserve["worker_sha256"] in FIXED_BUILDS:
        work["scheduled_decoder_rounds"]=262
    if reserve["worker_sha256"] in INTEGER_BUILDS:
        work["integer_division"]=True
    if reserve["worker_sha256"]==DISPATCH_WORKER:
        work["dispatch_service_kernels"]=True
    return dict(**retirement_fields,**placement_fields,**mem_fields,**({"relay_domains_sampled":True} if relay_domains is not None else {}),locked_bytes=memory,worker_cpu=reserve["worker_cpu"],worker_core=sorted(core),
                relay_cpus_sharing_last_level_cache=sorted(relay & set(topology["last_cache_cpus"])),
                relay_cpus_sharing_numa_node=sorted(relay & set(topology["numa_cpus"])),
                ready_before_public_clock_ns=report["readiness"]["start_ns"]-ready,
                **work,cleanup_after_public_eof_ns=reserve["supervisor_finished_ns"]-public_eof)

def verify_relay_domains(worker,relay,require_disjoint=False):
    domains=worker["relay_domains"]
    members=[cpu for d in domains for cpu in d["cpus"]]
    if len(members)!=len(relay) or set(members)!=relay:
        raise ValueError("incomplete relay CPU topology")
    for d in domains:
        for field in ("last_cache_cpus","numa_cpus"):
            worker_set=set(worker[field])
            relay_set=set(d[field])
            if not d["cpus"] or not set(d["cpus"])<=relay_set or (relay_set & worker_set and relay_set!=worker_set):
                raise ValueError("inconsistent worker and relay CPU topology")
            if require_disjoint and relay_set & worker_set:
                raise ValueError("observed relay and worker resource domains overlap")
