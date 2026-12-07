"""Compare launcher-tree retirement at corresponding birth cuts in signed private exchanges."""
import argparse
import json
from pathlib import Path

from late_input_control import PROFILE as LATE_INPUT, MARKER as INPUT_MARKER
from host_birth_sweeps import cut,interval
from host_task_lifecycle import SWEPT,replay,require,summarize


def role_counts(tasks,anchors,first,last):
    """Assign each lifetime to its closest identified ancestor at this exchange."""
    roles={}
    bounds={role:[0,0] for role in anchors.values()}
    for birth,counts in interval(first,last)["per_task"].items():
        role=anchors.get(birth)
        if role is None:
            parent=tasks[birth]["parent"]
            require(parent in roles,"unresolved retirement attribution")
            role=roles[parent]
        roles[birth]=role
        for side in range(2):
            bounds[role][side]+=counts[side]
    return bounds


def finished_preparation(tasks,cli,stop,proxy_start):
    # Children can continue to run after their creating task exits.
    family={cli}
    for birth,task in tasks.items():
        if task["parent"] in family:
            family.add(birth)
    require(all(stop[birth]<proxy_start for birth in family),"preparation CLI descendant overlaps exchange")


def marker_fields(host):
    profiles={"outer-request-response-v1":("before_request_tid","response_received_tid"),
              "outer-request-response-bytes-v2":("before_request_tid","before_last_request_byte_tid",
                                                "response_first_byte_tid","response_received_tid")}
    selected=host.get("receipt_sweeps")
    require(selected in profiles,"unrecognized receipt sweeps")
    return profiles[selected]


def exchange(record,host,signed_challenge):
    require(record["format"]==SWEPT,"missing double birth sweeps")
    require(host["public_challenge"]==signed_challenge,"completion belongs to a different host challenge")
    summary=summarize(record,host)
    tasks=replay(record)
    direct=[k for k,t in tasks.items() if t["parent"]==1]
    proxies=[k for k in direct if tasks[k]["kind"]=="clone"]
    marked="receipt_sweeps" in host
    late=host.get("input_boundary")==LATE_INPUT
    receipt_fields=marker_fields(host) if marked else ()
    require(not late or len(receipt_fields)==4,"missing late input receipt landmarks")
    fields=((INPUT_MARKER,) if late else ())+receipt_fields
    require(len(proxies)==1+len(fields),"ambiguous service proxy or receipt cuts")
    proxy=proxies[0]
    milestones={}
    if marked:
        require(host.get("input_boundary") in ("service-proxy-birth-v1",LATE_INPUT),"unrecognized receipt sweeps")
        milestones=dict(zip(proxies[1:],fields))
        require(all(tasks[b]["tid"]==host.get(name) for b,name in milestones.items()),
                "receipt cut process identities differ")
    def lifetime(pid,members):
        hits=[k for k in members if tasks[k]["tid"]==pid]
        require(len(hits)==1,"missing or ambiguous process lifetime")
        return hits[0]
    launch=host.get("caller_launch_profile","attached")
    require(launch in ("attached","prepared-detached-v1"),"unrecognized caller launch profile")
    detached=launch=="prepared-detached-v1"
    if "input_boundary" in host:
        require(detached and host["input_boundary"] in ("service-proxy-birth-v1",LATE_INPUT) and
                host.get("input_proxy_tid")==tasks[proxy]["tid"],"input boundary differs from measured proxy")
    later=[k for k in direct if k>proxy and k not in milestones]
    if detached:
        require("caller_cli_pid" not in host,"unexpected attached caller")
        cli=lifetime(host["caller_prepare_cli_pid"],direct)
        close=lifetime(host["recipient_teardown_cli_pid"],direct)
        require(cli<proxy and later and later[0]==close,"unexpected process launch in prepared exchange")
    else:
        cli=lifetime(host["caller_cli_pid"],direct)
        require(len(later)>=2 and later[0]==cli,"missing attached caller before teardown")
        close=later[1]
    require(all(tasks[k]["kind"] in ("fork","vfork") for k in (cli,close)),"wrong CLI or teardown task kind")
    start={e[2]:i for i,e in enumerate(record["events"]) if e[0]=="counter_start"}
    stop={e[2]:i for i,e in enumerate(record["events"]) if e[0]=="counter_stop"}
    if detached:
        finished_preparation(tasks,cli,stop,start[proxy])
    managers=[lifetime(host[role]["ProcessID"],tasks) for role in ("service","recipient")]
    require(managers[0]<managers[1]<proxy and all(start[m]<start[proxy]<stop[m] for m in managers),
            "guest managers absent at proxy birth")
    if marked:
        receipts=proxies[-len(receipt_fields):]
        request,response=receipts[0],receipts[-1]
        # The observations are taken at birth. Python join can complete before
        # the kernel reports the marker's final exit stop to the tracer.
        require(all(start[a]<start[b] for a,b in zip(proxies,proxies[1:]+[close])),
                "invalid receipt marker birth order")
    spanning={k for k,t in tasks.items() if t["kind"] in ("fork","vfork") and
              start[k]<start[proxy]<stop[k]}
    require(spanning==set(managers),"different manager lifetimes at proxy birth")
    relays=[k for k,t in tasks.items() if t["parent"]==proxy]
    if "service_relay_profile" in host:
        from serial_service_proxy import PROFILE,NATIVE_PROFILE
        require(host["service_relay_profile"] in (PROFILE,NATIVE_PROFILE) and not relays,
                "unexpected threads or profile for serial service forwarding")
    else:
        require(len(relays)==2 and all(tasks[k]["kind"]=="clone" for k in relays),
                "missing service relay threads")
    if stop[proxy]>=start[close]:
        terminal=tasks[proxy]["instructions"]
        require(detached and "service_relay_profile" in host and tasks[proxy]["status"]==0
                and cut(record,tasks,close)[proxy]==(terminal,terminal),
                "serial proxy retirement unfinished at teardown")
    require(all(stop[k]<start[close] for k in [cli,*relays]) and tasks[cli]["status"]==0,
            "exchange participants still running or caller CLI failed")
    require(any(e[0]=="exec" and e[2]==cli for e in record["events"]),"caller CLI did not exec")
    # Interior births are comparable while their ordered creation trees agree.
    # Separate anchors remain meaningful if the CLI creates different workers.
    labels={}
    for birth,t in tasks.items():
        if birth==proxy:
            labels[birth]=("proxy",)
        elif birth in milestones:
            labels[birth]=(milestones[birth],)
        elif birth==cli:
            labels[birth]=("caller-cli",)
        elif birth==close:
            labels[birth]=("teardown",)
        elif proxy<birth<close:
            parent=t["parent"]
            if parent not in labels:
                # A spanning manager may create a thread during the exchange.
                require(parent in managers,"unresolved interior task creator")
                prefix=("service-manager" if parent==managers[0] else "recipient-manager",)
            else:
                prefix=labels[parent]
            ordinal=sum(tasks[k]["parent"]==parent and tasks[k]["kind"]==t["kind"] for k in range(1,birth))
            labels[birth]=(*prefix,t["kind"],ordinal)
    samples=[(labels[b],cut(record,tasks,b)) for b in range(proxy,close+1)]
    anchors={1:"launcher",proxy:"service_proxy",cli:"caller_cli",
             managers[0]:"service_manager",managers[1]:"recipient_manager"}
    by_role=role_counts(tasks,anchors,samples[0][1],samples[-1][1])
    if marked:
        opening=samples[0][1]
        left=interval(opening,cut(record,tasks,request))["bounds"]
        right=interval(opening,cut(record,tasks,response))["bounds"]
        summary["host_at_signed_receipt_from_proxy"]={
            "before_request":left,"after_response":right,"bounds":[left[0],right[1]]}
        if len(receipt_fields)==4:
            lower=interval(opening,cut(record,tasks,receipts[1]))["bounds"]
            upper=interval(opening,cut(record,tasks,receipts[2]))["bounds"]
            summary["host_at_signed_receipt_from_proxy"].update(before_last_request_byte=lower,
                after_first_response_byte=upper,byte_bounds=[lower[0],upper[1]])
    if detached:
        require(by_role["caller_cli"]==[0,0],"prepared caller CLI charged inside exchange")
    summary["exchange_host_by_role"]=by_role
    return summary,samples


def necessary_work(cuts):
    # Each path partitions the same measured window. Maximize the sum of the
    # interval lower bounds independently for the two arms.
    best=[[0,0] for _ in cuts]
    previous=[[0,0] for _ in cuts]
    for end in range(1,len(cuts)):
        for start in range(end):
            a=interval(cuts[start][1],cuts[end][1])["bounds"]
            b=interval(cuts[start][2],cuts[end][2])["bounds"]
            for arm,extra in enumerate((b[0]-a[1],a[0]-b[1])):
                candidate=best[start][arm]+max(0,extra)
                if candidate>best[end][arm]:
                    best[end][arm]=candidate
                    previous[end][arm]=start
    result={}
    for arm,name in enumerate(("admitted","refused")):
        end=len(cuts)-1
        path=[end]
        while end:
            end=previous[end][arm]
            path.append(end)
        result[name]=dict(instructions=best[-1][arm],cuts=[cuts[k][0] for k in reversed(path)])
    return result


def compare(left,right):
    a,b=left[1],right[1]
    common=[]
    for i in range(min(len(a),len(b))-1):
        if a[i][0]!=b[i][0]:
            break
        common.append((a[i][0],a[i][1],b[i][1]))
    common.append((("teardown",),a[-1][1],b[-1][1]))
    require(common[0][0]==("proxy",),"different opening cuts")
    rows=[]
    for label,x,y in common[1:]:
        lo_a,hi_a=interval(common[0][1],x)["bounds"]
        lo_b,hi_b=interval(common[0][2],y)["bounds"]
        rows.append(dict(cut=label,admitted_host=[lo_a,hi_a],refused_host=[lo_b,hi_b],
                         required_guest_difference=[lo_a-hi_b,hi_a-lo_b]))
    return dict(admitted_lifetimes=left[0]["tasks"],refused_lifetimes=right[0]["tasks"],
                admitted_interior_births=len(a)-2,refused_interior_births=len(b)-2,
                comparable_interior_prefix=len(common)-2,from_proxy_birth=rows,
                necessary_guest_work_for_equal_increments=necessary_work(common))


def profile(host):
    return (host.get("ingress_relay","ordinary"),host.get("caller_launch_profile","attached"),
            host.get("input_boundary"),host.get("receipt_sweeps"),host.get("service_relay_profile"))


def certified(root,offer,service,completion):
    from private_completion_hardware import both
    actions=both(root,offer,service,completion)
    reports=[]
    domains=[]
    profiles=[]
    for arm,action in zip(("admitted","refused"),actions):
        path=root/arm
        host=json.loads((path/"host.json").read_bytes())
        record=json.loads((path/"host-lifecycle.json").read_bytes())
        profiles.append(profile(host))
        reports.append(exchange(record,host,action["completion"]["challenge"]))
        domains.append((record["boot_id"],record["pid_namespace"]))
    require(domains[0]==domains[1],"different host counter domain")
    require(profiles[0]==profiles[1],"different relay, caller launch or input boundary")
    marked={name:r[0]["host_at_signed_receipt_from_proxy"]
            for name,r in zip(("admitted","refused"),reports) if "host_at_signed_receipt_from_proxy" in r[0]}
    return dict(host_at_signed_receipt_from_proxy=marked,ingress_relay=profiles[0][0],caller_launch_profile=profiles[0][1],input_boundary=profiles[0][2],exchange_host_by_role={
        name:report[0]["exchange_host_by_role"] for name,report in zip(("admitted","refused"),reports)},
        **compare(*reports))


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for arg in ("root","offer","service","completion"):
        cli.add_argument(arg,type=Path)
    print(json.dumps(certified(**vars(cli.parse_args())),indent=2))
